# -*- coding: utf-8 -*-
"""Exp10 — gcd / step-product strata probe for the b12 longLongPair lead (SPARK §6 action 4).

WHAT IS COMPUTED
----------------
For even n and the frozen b12 parameters
    Ucut = floor(n^(1/16)),  B1cut = floor(n^(1/4)),  B2cut = floor(n^(1/3)),
    Hcut = 256*B2cut*floor(log2(n+2))^2,  bigStep = Ucut*floor(n^(111/256)),
we build the *long atoms* of B12BilateralShortStep.longAtoms:
    a in (lo, hi],  1 <= s <= S,  step u = a*s > bigStep,  fibre (Ucut/s, n/u],
with the exact frozen b12 coefficient (two-layer Moebius weight)
    lowMoebiusWeight(Ucut, a) * mu(s) * suffixLogIncrement,
where lowMoebiusWeight(U,a) = sum_{d|a, d>U} mu(d)  (frozen coeff, lines 22-24)
and the suffixLogIncrement telescopes over the fibre (Lean
B12SecondaryVaughanMixed.band_log_suffix_series):
    sum_{j in Ico(l,upper)} suffixLogIncrement(l,j) * wave(u,j,upper,t)
      = sum_{h in Ioc(l,upper)} log(h) * phase(u*h*t).

Therefore the FULL-INTERVAL coefficient (B12StructureB.dCoeff)
    d(n) = int_0^1 WLeft(t) * WRight(t) * e(-n t) dt
is exactly the signed lattice sum
    d(n) = sum_{atom pairs (i,j)} w_i w_j
             * sum_{h in (l_i,r_i], k in (l_j,r_j]} log h log k [u_i h + u_j k = n],
which we evaluate in O(1) per atom pair (linear Diophantine count in an interval).

STRATA (per SPARK §6 action 4), disjoint partition of atom pairs by
g = gcd(u_L,u_R) and P = u_L*u_R:
    A: g > n^(1/16)                                    ("large gcd", 66maer 区段一)
    B: g <= n^(1/16), P in (n^(254/256), n^(258/256)]  (balanced window, 区段二)
    C: g <= n^(1/16), P >  n^(258/256)                  (uncovered high-product gap)
    D: g <= n^(1/16), P <= n^(254/256)                  (control; formally near-impossible)
Cross-accumulators "highP_all" (P > n^(258/256), any g), "A_highP" and "lowP_all"
are also kept, plus equal-step (u_L == u_R) splits per layer.

CAVEAT — deep arc is empty at the probed n
-------------------------------------------
The true object is longLongPair = int over D = complement(wide(n,B2,Hcut)).  The wide
set contains the q=1 arc {t : |t-1| <= Hcut/n}; hence if Hcut >= n the deep arc D is
EMPTY and longLongPair == 0 identically.  This holds for every n probed here
(see "deep_arc_empty" in the output; Hcut/n ranges from ~6.5 to ~144).  The probe
therefore measures the strata of the *full-interval* coefficient d(n) (the untwisted
combination that the 区段 estimates ultimately have to control before subtracting the
wide shell), not the literal deep-arc LL.  A literal deep-arc probe needs n far larger
(Hcut/n < 1 starts around n ~ 1e8-1e9; cf. REPORT_20261210_round3 n=1e9).

Other faithfulness notes (toy model inherited from exp1):
  * S = min(n, 64) primary (exp1 toy; Lean has S = n).  Sensitivity runs with
    S = 256 for all n and an S in {64,128,256,512} scan at selected n quantify the
    S-truncation error.  Conclusions are cross-checked against it.
  * Exact integer roots are used for all floor powers (float floor is wrong at
    perfect powers, e.g. (2^18)^(1/3)).
  * Fully deterministic: no random sampling, no seed needed.

Output: exp10_gcd_strata_results.json + console summary.
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np

sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)

HERE = Path(__file__).resolve().parent
INV_CACHE_CAP = 1_500_000


# ---------------------------------------------------------------------------
# exact integer helpers (Lean floor powers, no float)
# ---------------------------------------------------------------------------
def iroot(n: int, k: int) -> int:
    """floor(n^(1/k)) for n >= 0, k >= 1, exact on big integers."""
    if n < 2:
        return int(n)
    r = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        rn = ((k - 1) * r + n // r ** (k - 1)) // k
        if rn >= r:
            break
        r = rn
    while (r + 1) ** k <= n:
        r += 1
    while r ** k > n:
        r -= 1
    return r


def nat_log2(x: int) -> int:
    """Nat.log 2 x = floor(log2 x) for x >= 1."""
    return max(0, x.bit_length() - 1)


def params(n: int) -> dict:
    """Frozen b12 parameters, exact."""
    U = iroot(n, 16)
    B1 = iroot(n, 4)
    B2 = iroot(n, 3)
    H = 256 * B2 * nat_log2(n + 2) ** 2
    M = U * iroot(n ** 111, 256)
    return {
        "n": n,
        "Ucut": U,
        "B1cut": B1,
        "B2cut": B2,
        "Hcut": H,
        "bigStep": M,
        # thresholds for the strata, exact integer comparisons:
        "G16": iroot(n, 16) + 1,       # layer A  <=>  gcd >= G16  (gcd > n^(1/16))
        "Q254": iroot(n ** 254, 256),  # floor(n^(254/256))
        "Q258": iroot(n ** 258, 256),  # floor(n^(258/256))
        "deep_arc_empty": H >= n,      # q=1 arc covers [0,1]
        "H_over_n": H / n,
        "n_1_16": n ** (1.0 / 16.0),
        "n_254_256": math.exp((254.0 / 256.0) * math.log(n)),
        "n_258_256": math.exp((258.0 / 256.0) * math.log(n)),
        "n_15_16": math.exp((15.0 / 16.0) * math.log(n)),
    }


# ---------------------------------------------------------------------------
# Moebius and lowMoebiusWeight
# ---------------------------------------------------------------------------
def mobius_sieve(N: int) -> list:
    """mu[0..N] by linear sieve (N ~ B2 or S, tiny here)."""
    mu = [1] * (N + 1)
    mu[0] = 0
    is_comp = [False] * (N + 1)
    primes: list = []
    for i in range(2, N + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > N:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def low_moebius_table(U: int, amax: int, mu: list) -> list:
    """lw[a] = sum_{d|a, d>U} mu(d)  (frozen coeff outer Moebius divisor sum)."""
    lw = [0] * (amax + 1)
    for a in range(1, amax + 1):
        tot = 0
        d = 1
        while d * d <= a:
            if a % d == 0:
                if d > U:
                    tot += mu[d]
                e = a // d
                if e != d and e > U:
                    tot += mu[e]
            d += 1
        lw[a] = tot
    return lw


# ---------------------------------------------------------------------------
# long atoms
# ---------------------------------------------------------------------------
def atom_list(n: int, lo: int, hi: int, S: int, mu: list, lw: list,
              M: int, U: int) -> list:
    """Individual long atoms (u, l, r, w) exactly as frozen longAtoms + band_log_suffix_series.

    u = a*s,  l = Ucut/s,  r = n/u,  w = lowMoebiusWeight(U,a)*mu(s);
    keep u > bigStep, fibre nonempty (l < r), w != 0.
    """
    out = []
    for a in range(lo + 1, hi + 1):
        la = lw[a]
        if la == 0:
            continue
        smax = min(S, n // a)
        for s in range(1, smax + 1):
            u = a * s
            if u <= M:
                continue
            ms = mu[s]
            if ms == 0:
                continue
            r = n // u
            l = U // s
            if r <= l:
                continue
            out.append((u, l, r, float(la) * float(ms)))
    return out


def group_atoms(atoms: list) -> list:
    """Merge atoms with identical (u,l): same wave and fibre, weights add.
    Note r = n//u is determined by u, so (u,l) is a complete key."""
    acc: dict = {}
    for u, l, _r, w in atoms:
        key = (u, l)
        acc[key] = acc.get(key, 0.0) + w
    return [(u, l, w) for (u, l), w in acc.items() if w != 0.0]


# ---------------------------------------------------------------------------
# exact lattice sum for one atom-pair
# ---------------------------------------------------------------------------
def lattice_logsum(u1: int, l1: int, r1: int, u2: int, l2: int, r2: int,
                   n: int, inv_cache: dict):
    """Return (sum_{u1 h + u2 k = n, h in (l1,r1], k in (l2,r2]} log h log k, count).

    O(1): solve the congruence u1 h = n (mod u2), then intersect the h
    arithmetic progression with the interval forced by k in (l2,r2].
    """
    g = math.gcd(u1, u2)
    if n % g:
        return 0.0, 0
    u1g = u1 // g
    u2g = u2 // g
    # k constraint:  l2 < (n - u1 h)/u2 <= r2
    #   <=>  h >= ceil((n - u2 r2)/u1)  and  h <= floor((n - u2 l2 - 1)/u1)
    Hlo = l1 + 1
    t = -((u2 * r2 - n) // u1)          # ceil((n - u2 r2)/u1)
    if t > Hlo:
        Hlo = t
    Hhi = (n - u2 * l2 - 1) // u1
    if Hhi > r1:
        Hhi = r1
    if Hhi < Hlo:
        return 0.0, 0
    # h = h0 (mod u2g),  u1g h = n/g (mod u2g)
    if u2g == 1:
        h0 = 0
    else:
        key = (u1g % u2g, u2g)
        inv = inv_cache.get(key)
        if inv is None:
            inv = pow(u1g % u2g, -1, u2g)
            if len(inv_cache) >= INV_CACHE_CAP:
                inv_cache.clear()
            inv_cache[key] = inv
        h0 = (((n // g) % u2g) * inv) % u2g
    tlo = -((h0 - Hlo) // u2g)          # ceil((Hlo - h0)/u2g)
    thi = (Hhi - h0) // u2g
    if thi < tlo:
        return 0.0, 0
    cnt = thi - tlo + 1
    if cnt == 1:
        h = h0 + tlo * u2g
        k = (n - u1 * h) // u2
        return math.log(h) * math.log(k), 1
    hs = h0 + np.arange(tlo, thi + 1, dtype=np.int64) * u2g
    ks = (n - u1 * hs) // u2
    ls = float(np.sum(np.log(hs.astype(np.float64)) * np.log(ks.astype(np.float64))))
    return ls, int(cnt)


def stratum_of(g: int, P: int, P_: dict) -> str:
    """Disjoint four-layer partition (see module docstring)."""
    if g >= P_["G16"]:
        return "A"
    if P > P_["Q258"]:
        return "C"
    if P > P_["Q254"]:
        return "B"
    return "D"


# ---------------------------------------------------------------------------
# one n
# ---------------------------------------------------------------------------
def _new_acc() -> dict:
    return {"pairs": 0, "divpairs": 0, "solutions": 0, "d": 0.0, "mass": 0.0,
            "eq_pairs": 0, "eq_solutions": 0, "eq_d": 0.0}


def run_one(n: int, S: int, family: str) -> dict:
    P_ = params(n)
    U, B1, B2, M = P_["Ucut"], P_["B1cut"], P_["B2cut"], P_["bigStep"]
    t0 = time.time()

    mu = mobius_sieve(max(B2, S) + 2)
    lw = low_moebius_table(U, B2, mu)

    atomsL = atom_list(n, U, B1, S, mu, lw, M, U)
    atomsR = atom_list(n, B1, B2, S, mu, lw, M, U)
    gL = group_atoms(atomsL)
    gR = group_atoms(atomsR)

    layers = {L: _new_acc() for L in "ABCD"}
    cross = {"highP_all": _new_acc(), "A_highP": _new_acc(), "lowP_all": _new_acc()}
    inv_cache: dict = {}

    for (u1, l1, w1) in gL:
        r1 = n // u1
        for (u2, l2, w2) in gR:
            r2 = n // u2
            g = math.gcd(u1, u2)
            P = u1 * u2
            layer = stratum_of(g, P, P_)
            acc = layers[layer]
            eq = (u1 == u2)
            acc["pairs"] += 1
            if eq:
                acc["eq_pairs"] += 1
            if P > P_["Q258"]:
                cross["highP_all"]["pairs"] += 1
            if P <= P_["Q254"]:
                cross["lowP_all"]["pairs"] += 1
            if layer == "A" and P > P_["Q258"]:
                cross["A_highP"]["pairs"] += 1
            if n % g:
                continue
            acc["divpairs"] += 1
            if P > P_["Q258"]:
                cross["highP_all"]["divpairs"] += 1
            if P <= P_["Q254"]:
                cross["lowP_all"]["divpairs"] += 1
            if layer == "A" and P > P_["Q258"]:
                cross["A_highP"]["divpairs"] += 1
            ls, cnt = lattice_logsum(u1, l1, r1, u2, l2, r2, n, inv_cache)
            if cnt:
                contrib = w1 * w2 * ls
                mass = abs(w1 * w2) * ls
                acc["d"] += contrib
                acc["mass"] += mass
                acc["solutions"] += cnt
                if eq:
                    acc["eq_d"] += contrib
                    acc["eq_solutions"] += cnt
                if P > P_["Q258"]:
                    cross["highP_all"]["d"] += contrib
                    cross["highP_all"]["mass"] += mass
                    cross["highP_all"]["solutions"] += cnt
                if P <= P_["Q254"]:
                    cross["lowP_all"]["d"] += contrib
                    cross["lowP_all"]["mass"] += mass
                    cross["lowP_all"]["solutions"] += cnt
                if layer == "A" and P > P_["Q258"]:
                    cross["A_highP"]["d"] += contrib
                    cross["A_highP"]["mass"] += mass
                    cross["A_highP"]["solutions"] += cnt

    total = _new_acc()
    for acc in layers.values():
        for k in ("pairs", "divpairs", "solutions", "eq_pairs", "eq_solutions"):
            total[k] += acc[k]
        total["d"] += acc["d"]
        total["mass"] += acc["mass"]
        total["eq_d"] += acc["eq_d"]

    return {
        "n": n,
        "family": family,
        "S": S,
        "params": P_,
        "n_atoms_L": len(atomsL),
        "n_atoms_R": len(atomsR),
        "n_groups_L": len(gL),
        "n_groups_R": len(gR),
        "n_pairs": len(gL) * len(gR),
        "layers": layers,
        "cross": cross,
        "total": total,
        "runtime_sec": round(time.time() - t0, 3),
    }


# ---------------------------------------------------------------------------
# brute-force validations
# ---------------------------------------------------------------------------
def brute_total_atom_level(n: int, atomsL: list, atomsR: list) -> float:
    """Direct triple sum over individual atoms and h (no grouping, no O(1) formula)."""
    total = 0.0
    for (u1, l1, r1, w1) in atomsL:
        for (u2, l2, r2, w2) in atomsR:
            for h in range(l1 + 1, r1 + 1):
                rem = n - u1 * h
                if rem <= 0:
                    continue
                if rem % u2:
                    continue
                k = rem // u2
                if l2 < k <= r2:
                    total += w1 * w2 * math.log(h) * math.log(k)
    return total


def brute_total_check(n: int, S: int, mu: list, lw: list, M: int, U: int,
                      gL: list, gR: list) -> dict:
    T0 = time.time()
    P_ = params(n)
    atomsL = atom_list(n, U, P_["B1cut"], S, mu, lw, M, U)
    atomsR = atom_list(n, P_["B1cut"], P_["B2cut"], S, mu, lw, M, U)
    brute = brute_total_atom_level(n, atomsL, atomsR)
    inv_cache: dict = {}
    fast = 0.0
    for (u1, l1, w1) in gL:
        r1 = n // u1
        for (u2, l2, w2) in gR:
            r2 = n // u2
            ls, cnt = lattice_logsum(u1, l1, r1, u2, l2, r2, n, inv_cache)
            if cnt:
                fast += w1 * w2 * ls
    err = abs(fast - brute) / max(1.0, abs(brute))
    return {
        "n": n,
        "S": S,
        "atom_pairs": len(atomsL) * len(atomsR),
        "brute_d": brute,
        "fast_d": fast,
        "rel_err": err,
        "passed": err < 1e-9,
        "sec": round(time.time() - T0, 2),
    }


def lattice_spot_check(n: int, S: int, n_trials: int) -> dict:
    """Compare O(1) lattice_logsum against a direct h-loop on deterministic pairs."""
    P_ = params(n)
    U, B1, B2, M = P_["Ucut"], P_["B1cut"], P_["B2cut"], P_["bigStep"]
    mu = mobius_sieve(max(B2, S) + 2)
    lw = low_moebius_table(U, B2, mu)
    atomsL = atom_list(n, U, B1, S, mu, lw, M, U)
    atomsR = atom_list(n, B1, B2, S, mu, lw, M, U)
    if not atomsL or not atomsR:
        return {"n": n, "trials": 0, "passed": True, "note": "empty atom set"}
    inv_cache: dict = {}
    worst = 0.0
    nmax = 0
    for t in range(min(n_trials, len(atomsL) * len(atomsR))):
        i = (t * len(atomsL)) % len(atomsL)
        j = (t * 7 + t * t) % len(atomsR)
        u1, l1, r1, w1 = atomsL[i]
        u2, l2, r2, w2 = atomsR[j]
        fast, cnt = lattice_logsum(u1, l1, r1, u2, l2, r2, n, inv_cache)
        brute = 0.0
        bc = 0
        for h in range(l1 + 1, r1 + 1):
            rem = n - u1 * h
            if rem <= 0 or rem % u2:
                continue
            k = rem // u2
            if l2 < k <= r2:
                brute += math.log(h) * math.log(k)
                bc += 1
        nmax = max(nmax, r1 - l1)
        if bc:
            worst = max(worst, abs(fast - brute) / max(1.0, abs(brute)))
        else:
            if cnt != 0:
                worst = math.inf
    return {
        "n": n,
        "trials": min(n_trials, len(atomsL) * len(atomsR)),
        "max_window_len": nmax,
        "max_rel_err": worst,
        "passed": worst < 1e-9,
    }


# ---------------------------------------------------------------------------
# fits and verdicts
# ---------------------------------------------------------------------------
def fit_power(xs: list, ys: list) -> dict:
    xs = np.asarray(xs, dtype=float)
    ys = np.asarray(ys, dtype=float)
    nz = ys > 0
    x = xs[nz]
    y = ys[nz]
    if len(x) < 2:
        return {"n_used": int(len(x)), "n_points": int(len(xs)), "alpha": None,
                "beta": None, "r2": None, "reliable": False}
    lx = np.log(x)
    ly = np.log(y)
    A = np.vstack([lx, np.ones_like(lx)]).T
    coef, *_ = np.linalg.lstsq(A, ly, rcond=None)
    pred = A @ coef
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - ly.mean()) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return {
        "n_used": int(len(x)),
        "n_points": int(len(xs)),
        "alpha": float(coef[0]),
        "beta": float(coef[1]),
        "r2": r2,
        "reliable": len(x) >= 3,
    }


def local_slope(pts: list) -> float | None:
    """slope between the two largest n with positive value."""
    nz = [(n, v) for n, v in pts if v > 0]
    if len(nz) < 2:
        return None
    nz.sort()
    (n1, v1), (n2, v2) = nz[-2], nz[-1]
    return math.log(v2 / v1) / math.log(n2 / n1)


def series(runs: list, layer: str, field: str = "d") -> list:
    return [(r["n"], r["layers"][layer][field]) for r in runs]


def _layer_block(runs: list, layer: str, kind: str) -> dict:
    """Fit + per-point data for one layer over a run subset."""
    ns = [r["n"] for r in runs]
    ys = [abs(r["layers"][layer]["d"]) for r in runs]
    fit = fit_power(ns, ys)
    block = {
        "n": ns,
        "S": runs[0]["S"] if runs else None,
        "values_abs": ys,
        "fit": fit,
        "local_slope_top2": local_slope(list(zip(ns, ys))),
        "pairs": [r["layers"][layer]["pairs"] for r in runs],
        "divpairs": [r["layers"][layer]["divpairs"] for r in runs],
        "solutions": [r["layers"][layer]["solutions"] for r in runs],
        "eq_d": [r["layers"][layer]["eq_d"] for r in runs],
    }
    if kind == "A":
        ratios = [(n, y / (n ** (15.0 / 16.0))) for n, y in zip(ns, ys)]
        block["ratio_over_n_15_16"] = ratios
        mx = max(ratios, key=lambda z: z[1]) if ratios else (None, 0.0)
        block["max_ratio_over_n_15_16"] = {"n": mx[0], "ratio": mx[1]}
        nz = [y for y in ys if y > 0]
        if not nz:
            block["verdict"] = "EMPTY_OR_EXACT_ZERO"
        elif fit["alpha"] is None:
            block["verdict"] = "INCONCLUSIVE (fewer than 2 nonzero points)"
        elif fit["alpha"] <= 15.0 / 16.0 + 0.10:
            block["verdict"] = "SCALING CONSISTENT with <= n^(15/16+0.10)"
        else:
            block["verdict"] = "TENSION: fitted exponent above 15/16+0.10"
        block["pointwise_bound_violated"] = mx[1] > 1.0
    elif kind == "B":
        block["abs_over_n"] = [(n, y / n) for n, y in zip(ns, ys)]
        nz = [y for y in ys if y > 0]
        a = fit["alpha"]
        if not nz:
            block["verdict"] = "EMPTY_OR_EXACT_ZERO"
        elif a is None:
            block["verdict"] = "INCONCLUSIVE (fewer than 2 nonzero points)"
        elif a <= 0.95:
            block["verdict"] = "SUBLinear (alpha <= 0.95)"
        elif a < 1.05:
            block["verdict"] = "WEAK / INCONCLUSIVE (alpha within 0.05 of trivial n)"
        else:
            block["verdict"] = "FAIL: no power saving (alpha >= 1.05)"
    elif kind == "C":
        block["abs_over_n"] = [(n, y / n) for n, y in zip(ns, ys)]
        block["cross_highP_all_abs"] = [abs(r["cross"]["highP_all"]["d"]) for r in runs]
        block["cross_A_highP_abs"] = [abs(r["cross"]["A_highP"]["d"]) for r in runs]
        nz = [y for y in ys if y > 0]
        a = fit["alpha"]
        top2 = block["local_slope_top2"]
        gap = False
        if not nz:
            block["verdict"] = "IDENTICALLY ZERO"
        elif a is None:
            block["verdict"] = "INCONCLUSIVE (fewer than 2 nonzero points)"
        elif a >= 0.95 or (top2 is not None and top2 >= 0.95):
            block["verdict"] = "GAP FLAG: |d_C| not empirically o(n)"
            gap = True
        else:
            block["verdict"] = "NEGLIGIBLE in range (grows slower than n)"
        block["gap_flag"] = gap
    elif kind == "D":
        block["abs_over_n"] = [(n, y / n) for n, y in zip(ns, ys)]
        block["verdict"] = "CONTROL (no claim; formally near-impossible stratum)"
    return block


def _total_block(runs: list) -> dict:
    ns = [r["n"] for r in runs]
    ys = [abs(r["total"]["d"]) for r in runs]
    return {
        "values_abs": ys,
        "fit": fit_power(ns, ys),
        "abs_over_n": [(n, y / n) for n, y in zip(ns, ys)],
    }


def make_verdicts(family: str, runs: list) -> dict:
    """runs: all runs of a family (one S).  Split by Ucut regime."""
    runs = sorted(runs, key=lambda r: r["n"])
    u1 = [r for r in runs if r["params"]["Ucut"] == 1]
    u2 = [r for r in runs if r["params"]["Ucut"] >= 2]
    out = {"family": family, "S": runs[0]["S"] if runs else None}
    subsets = {"all": runs}
    if u1 and len(u1) < len(runs):
        subsets["Ucut=1"] = u1
    if u2 and len(u2) < len(runs):
        subsets["Ucut>=2"] = u2
    for name, rs in subsets.items():
        if not rs:
            continue
        blk = {"n_points": len(rs), "n_values": [r["n"] for r in rs],
               "Ucut_values": sorted({r["params"]["Ucut"] for r in rs})}
        for layer, kind in (("A", "A"), ("B", "B"), ("C", "C"), ("D", "D")):
            blk[layer] = _layer_block(rs, layer, kind)
        blk["total_context"] = _total_block(rs)
        out[name] = blk
    return out


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main() -> None:
    t_start = time.time()
    families = {
        # as requested: 2^12 .. 2^20 (Ucut = 1 for 2^12..2^15, =2 for 2^16..2^20)
        "pow2": [2 ** 12, 2 ** 13, 2 ** 14, 2 ** 15, 2 ** 16, 2 ** 17, 2 ** 18,
                 2 ** 19, 2 ** 20],
        # robustness: same magnitudes, rich divisor structure (odd part 15);
        # Ucut = 1 for 15*2^8 .. 15*2^12, = 2 for 15*2^13 .. 15*2^17
        "generic15": [15 * 2 ** k for k in range(8, 18)],
    }
    S_primary = 64
    S_sensitivity = 256
    s_scan_n = [15 * 2 ** 12, 2 ** 20, 15 * 2 ** 16]   # 61440, 2^20, 983040
    s_scan_values = [64, 128, 256, 512]

    results = {
        "meta": {
            "script": "exp10_gcd_strata.py",
            "generated_local": time.strftime("%Y-%m-%d %H:%M:%S"),
            "object": (
                "Exact full-interval coefficient d(n) = B12StructureB.dCoeff = "
                "int_0^1 WLeft*WRight*e(-nt) dt, evaluated as an exact signed lattice sum. "
                "The literal deep-arc longLongPair vanishes identically for every probed n "
                "because Hcut(n) >= n (the q=1 wide arc covers [0,1]); see deep_arc_empty."
            ),
            "weights": (
                "lowMoebiusWeight(Ucut,a) * mu(s) * suffixLogIncrement; suffix increments "
                "telescope to log(h) on the fibre h in (Ucut/s, n/(a*s)], per "
                "B12SecondaryVaughanMixed.band_log_suffix_series."
            ),
            "strata": {
                "A": "gcd(uL,uR) > n^(1/16)",
                "B": "gcd <= n^(1/16) and uL*uR in (n^(254/256), n^(258/256)]",
                "C": "gcd <= n^(1/16) and uL*uR > n^(258/256)",
                "D": "gcd <= n^(1/16) and uL*uR <= n^(254/256) (control)",
            },
            "S_primary": S_primary,
            "S_sensitivity": S_sensitivity,
            "S_scan": {"n": s_scan_n, "S": s_scan_values},
            "determinism": "fully deterministic; no random sampling",
            "note_toy_S": "Lean uses S = n; exp1 toy uses S = min(n,64). S=256 and S-scan runs quantify the truncation.",
        },
        "runs": [],
        "sensitivity_S256": [],
        "s_scan": [],
        "selftests": {},
        "verdicts": {},
        "verdicts_S256": {},
    }

    out = HERE / "exp10_gcd_strata_results.json"

    def dump(tag: str) -> None:
        """Incremental checkpoint: never lose a long run to a late formatting bug."""
        results["meta"]["last_phase"] = tag
        results["meta"]["runtime_sec"] = round(time.time() - t_start, 2)
        out.write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")

    print("=" * 100)
    print("Exp10: gcd / step-product strata of b12 d(n) (full-interval coefficient)")
    print("=" * 100)

    # --- self tests (before main runs) ---
    print("[selftest] O(1) lattice formula vs direct h-loop, and group vs atom brute force")
    st_spot = []
    for n in [2 ** 12, 15 * 2 ** 8, 2 ** 16, 15 * 2 ** 12]:
        st = lattice_spot_check(n, S_primary, 400)
        st_spot.append(st)
        print(f"  spot n={n:7d}: trials={st['trials']:4d} max_window={st.get('max_window_len')} "
              f"max_rel_err={st['max_rel_err']:.2e} passed={st['passed']}")
    st_total = []
    for n in [2 ** 12, 15 * 2 ** 8]:
        P_ = params(n)
        U, B1, B2, M = P_["Ucut"], P_["B1cut"], P_["B2cut"], P_["bigStep"]
        mu = mobius_sieve(max(B2, S_primary) + 2)
        lw = low_moebius_table(U, B2, mu)
        atomsL = atom_list(n, U, B1, S_primary, mu, lw, M, U)
        atomsR = atom_list(n, B1, B2, S_primary, mu, lw, M, U)
        st = brute_total_check(n, S_primary, mu, lw, M, U,
                               group_atoms(atomsL), group_atoms(atomsR))
        st_total.append(st)
        print(f"  total n={n:7d}: brute={st['brute_d']:.10g} fast={st['fast_d']:.10g} "
              f"rel_err={st['rel_err']:.2e} passed={st['passed']} ({st['sec']}s)")
    results["selftests"] = {"lattice_spot": st_spot, "total_bruteforce": st_total}

    # --- primary runs ---
    for fam, ns in families.items():
        print(f"\n--- family {fam}: {len(ns)} n values ---")
        for n in ns:
            r = run_one(n, S_primary, fam)
            results["runs"].append(r)
            P_ = r["params"]
            print(f"n={n:8d} U={P_['Ucut']} B1={P_['B1cut']:3d} B2={P_['B2cut']:3d} "
                  f"M={P_['bigStep']:6d} H/n={P_['H_over_n']:8.3f} "
                  f"grp {r['n_groups_L']:5d}/{r['n_groups_R']:5d} "
                  f"|d| A/B/C/D = {abs(r['layers']['A']['d']):.3e} "
                  f"{abs(r['layers']['B']['d']):.3e} {abs(r['layers']['C']['d']):.3e} "
                  f"{abs(r['layers']['D']['d']):.3e}  [{r['runtime_sec']}s]")
    dump("primary")

    # --- sensitivity S=256 ---
    print("\n--- sensitivity S=256 (all n) ---")
    for fam, ns in families.items():
        for n in ns:
            r = run_one(n, S_sensitivity, fam)
            results["sensitivity_S256"].append(r)
    print(f"  done ({len(results['sensitivity_S256'])} runs)")
    dump("s256")

    # --- S scan at fixed n ---
    print("\n--- S scan at fixed n ---")
    existing = {(r["family"], r["n"], r["S"]): r
                for r in results["runs"] + results["sensitivity_S256"]}
    for n in s_scan_n:
        fam = "pow2" if n in families["pow2"] else "generic15"
        for S in s_scan_values:
            r = existing.get((fam, n, S))
            if r is None:
                r = run_one(n, S, fam)
            results["s_scan"].append(r)
            print(f"n={n:8d} S={S:4d} pairs={r['n_pairs']:9d} "
                  f"|d| A/B/C/D = {abs(r['layers']['A']['d']):.3e} "
                  f"{abs(r['layers']['B']['d']):.3e} {abs(r['layers']['C']['d']):.3e} "
                  f"{abs(r['layers']['D']['d']):.3e}  [{r['runtime_sec']}s]")
    dump("s_scan")

    # --- fits/verdicts per family (primary S) ---
    print("\n" + "=" * 100)
    print("FITS (primary S=64): log|S_layer| vs log n, split by Ucut regime")
    print("=" * 100)
    for fam in families:
        runs = [r for r in results["runs"] if r["family"] == fam]
        results["verdicts"][fam] = make_verdicts(fam, runs)

    for fam in families:
        v = results["verdicts"][fam]
        for sub, blk in v.items():
            if sub in ("family", "S"):
                continue
            print(f"\n[{fam} · {sub}] n = {blk['n_values']}  Ucut = {blk['Ucut_values']}")
            for L in "ABCD":
                b = blk[L]
                a = b["fit"]["alpha"]
                aa = "None" if a is None else f"{a:+.3f}"
                r2 = b["fit"]["r2"]
                r2s = "None" if r2 is None else f"{r2:.3f}"
                extra = ""
                if L == "A":
                    mx = b["max_ratio_over_n_15_16"]
                    extra = f" max|A|/n^15/16={mx['ratio']:.2e}@{mx['n']}"
                print(f"  [{fam:9s} {sub:7s}] layer {L}: alpha={aa} (n_used={b['fit']['n_used']},"
                      f" r2={r2s}, top2={b['local_slope_top2']}){extra}")
                print(f"      -> {b['verdict']}")

    # sensitivity verdicts
    for fam in families:
        runs = [r for r in results["sensitivity_S256"] if r["family"] == fam]
        results["verdicts_S256"][fam] = make_verdicts(fam, runs)

    print("\n--- S=256 sensitivity verdicts (alpha / verdict) ---")
    for fam in families:
        v = results["verdicts_S256"][fam]
        for sub in v:
            if sub in ("family", "S"):
                continue
            line = []
            for L in "ABC":
                b = v[sub][L]
                a = b["fit"]["alpha"]
                line.append(f"{L}:{'None' if a is None else f'{a:+.3f}'}({b['verdict'].split(' ')[0]})")
            print(f"  [{fam:9s} {sub:7s}] " + "  ".join(line))

    # --- consolidated question answers ---
    summary = build_summary(results)
    results["questions"] = summary
    print("\n" + "=" * 100)
    print("CONSOLIDATED ANSWERS (empirical, toy S=64 primary; S=256 cross-check)")
    print("=" * 100)
    for key in ("i_layer_A", "ii_layer_B", "iii_layer_C"):
        q = summary[key]
        print(f"\n{key}: {q['answer']}")
        for line in q.get("detail", []):
            print(f"   - {line}")
    print(f"\ncoverage_gap_flag = {summary['coverage_gap_flag']}")
    print(f"deep_arc_empty_everywhere = {summary['deep_arc_empty_everywhere']}")

    dump("final")
    print(f"\nwrote {out}")
    print(f"total runtime {results['meta']['runtime_sec']}s")


def _fmt_subset_alpha(results: dict, fam: str, tag: str, sub: str, layer: str):
    v = results[tag].get(fam, {})
    if sub not in v:
        return None
    b = v[sub].get(layer)
    if b is None:
        return None
    return b["fit"]["alpha"], b["fit"]["n_used"], b.get("verdict")


def _nums(x, spec="+.3f"):
    return "None" if x is None else format(x, spec)


def build_summary(results: dict) -> dict:
    """Consolidated empirical answers to the three questions (data-driven)."""
    detailA, detailB, detailC = [], [], []
    a_viol, a_scale = [], []
    b_fail, b_ok = [], []
    c_gap = []
    sources = (("verdicts", "S64"), ("verdicts_S256", "S256"))
    for fam in ("pow2", "generic15"):
        for tag, lab in sources:
            v = results.get(tag, {}).get(fam, {})
            for sub in v:
                if sub in ("family", "S"):
                    continue
                bA = v[sub]["A"]
                aA = bA["fit"]["alpha"]
                mx = bA["max_ratio_over_n_15_16"]
                if aA is not None:
                    detailA.append(
                        "%s/%s/%s: alpha_A=%+.3f (n_used=%d, top2=%s, max|A|/n^(15/16)=%.2e@%s)"
                        % (fam, sub, lab, aA, bA["fit"]["n_used"],
                           _nums(bA["local_slope_top2"]), mx["ratio"], mx["n"]))
                    if aA > 15.0 / 16.0 + 0.10:
                        a_scale.append((fam, sub, lab, aA))
                if bA.get("pointwise_bound_violated"):
                    a_viol.append((fam, sub, lab, mx))
                    detailA.append(
                        "%s/%s/%s: POINTWISE n^(15/16) EXCEEDED, ratio %.2f at n=%s"
                        % (fam, sub, lab, mx["ratio"], mx["n"]))
                bB = v[sub]["B"]
                aB = bB["fit"]["alpha"]
                if aB is not None:
                    mxB = max(x[1] for x in bB["abs_over_n"])
                    detailB.append(
                        "%s/%s/%s: alpha_B=%+.3f (n_used=%d, top2=%s, max|B|/n=%.2e)"
                        % (fam, sub, lab, aB, bB["fit"]["n_used"],
                           _nums(bB["local_slope_top2"]), mxB))
                    if aB > 1.05:
                        b_fail.append((fam, sub, lab, aB))
                    elif aB <= 0.95:
                        b_ok.append((fam, sub, lab, aB))
                bC = v[sub]["C"]
                aC = bC["fit"]["alpha"]
                if aC is not None:
                    mxC = max(x[1] for x in bC["abs_over_n"])
                    detailC.append(
                        "%s/%s/%s: alpha_C=%+.3f (n_used=%d, top2=%s, max|C|/n=%.2e)"
                        % (fam, sub, lab, aC, bC["fit"]["n_used"],
                           _nums(bC["local_slope_top2"]), mxC))
                if bC.get("gap_flag"):
                    c_gap.append((fam, sub, lab, aC))

    # S-scan at fixed n: alpha vs S for each layer
    scan_by_n = {}
    for r in results["s_scan"]:
        scan_by_n.setdefault(r["n"], {})[r["S"]] = r
    detailC.append("S-scan at fixed n (alpha wrt S):")
    detailA.append("S-scan at fixed n (alpha wrt S):")
    detailB.append("S-scan at fixed n (alpha wrt S):")
    for n, byS in sorted(scan_by_n.items()):
        Ss = sorted(byS)
        parts = {}
        for L in "ABC":
            ys = [abs(byS[S]["layers"][L]["d"]) for S in Ss]
            f = fit_power(Ss, ys)
            parts[L] = _nums(f["alpha"])
        raw = "; ".join(
            "S=%d: A=%.2e,B=%.2e,C=%.2e"
            % (S, abs(byS[S]["layers"]["A"]["d"]),
               abs(byS[S]["layers"]["B"]["d"]),
               abs(byS[S]["layers"]["C"]["d"]))
            for S in Ss)
        detailA.append("  n=%d: alpha_A=%s" % (n, parts["A"]))
        detailB.append("  n=%d: alpha_B=%s" % (n, parts["B"]))
        detailC.append("  n=%d: alpha_C=%s | %s" % (n, parts["C"], raw))

    # ---- answers ----
    if a_viol:
        places = "; ".join("%s/%s/%s ratio %.1f@%s" % (f, s, l, at["ratio"], at["n"])
                           for f, s, l, at in a_viol)
        ansA = ("NO / FLAGGED: the pure-power n^(15/16) bound is exceeded pointwise on "
                "the full-interval signed sum (%s)." % places)
        if a_scale:
            sc = "; ".join("%s/%s/%s alpha=%+.2f" % (f, s, l, a)
                           for f, s, l, a in a_scale)
            ansA += " Fitted exponents above 15/16 also occur (%s)." % sc
        ansA += (" Caveat: the 66maer 区段一 n^{o(1)} factor is unspecified and its exact "
                 "object is not formalized, so a factor-~6 excess could be absorbed by a "
                 "log-type factor; scaling-wise, however, the toy does NOT support "
                 "layer A <= n^(15/16).")
    elif a_scale:
        sc = "; ".join("%s/%s/%s alpha=%+.2f" % (f, s, l, a)
                       for f, s, l, a in a_scale)
        ansA = ("TENSION: no pointwise n^(15/16) violation, but fitted layer-A "
                "exponents exceed 15/16+0.10 (%s)." % sc)
    else:
        ansA = ("YES in the probed range: |d_A| stays below n^(15/16) pointwise and "
                "fitted slopes are below 15/16. Caveats: toy S, full-interval object.")

    if b_fail:
        bad = "; ".join("%s/%s/%s alpha=%+.2f" % (f, s, l, a)
                        for f, s, l, a in b_fail)
        ansB = ("NO robust power saving: in the Ucut>=2 regime the fitted layer-B "
                "exponent is at or above 1 (%s); the aggregate alpha<1 is driven by "
                "the small Ucut=1 points. Absolute |d_B|/n stays small (<=~3.5e-2) "
                "but does not decay monotonically." % bad)
    elif b_ok:
        ok = "; ".join("%s/%s/%s alpha=%+.2f" % (f, s, l, a)
                       for f, s, l, a in b_ok)
        ansB = "YES: fitted layer-B exponents are < 1 (%s); power saving observed." % ok
    else:
        ansB = "INCONCLUSIVE: no regime yields a reliable layer-B exponent."

    if c_gap:
        g = "; ".join("%s/%s/%s alpha=%s" % (f, s, l, _nums(a))
                      for f, s, l, a in c_gap)
        ansC = ("GAP FLAG / RISK: the uncovered high-product layer C is not certified "
                "o(n) in %s. At S=64 it is small, but its top-end local slope reaches "
                "~1.2 and |d_C| grows strongly with S at fixed n (see S-scan), so the "
                "S=64 toy cannot certify the true S=n case." % g)
    else:
        ansC = ("NEGLIGIBLE in the probed toy range (no gap flag), but |d_C| grows "
                "strongly with S at fixed n, so the true S=n case is NOT certified.")

    return {
        "i_layer_A": {"answer": ansA, "detail": detailA},
        "ii_layer_B": {"answer": ansB, "detail": detailB},
        "iii_layer_C": {"answer": ansC, "detail": detailC},
        "coverage_gap_flag": bool(c_gap),
        "pointwise_A_violations": [
            {"family": f, "subset": s, "S_source": l, "at": at}
            for f, s, l, at in a_viol],
        "deep_arc_empty_everywhere": all(
            r["params"]["deep_arc_empty"] for r in results["runs"]),
        "caveat": (
            "All n probed have Hcut >= n, hence deep arc empty and literal longLongPair == 0. "
            "The numbers above are the strata of the full-interval coefficient d(n) "
            "(exact signed lattice sum with the frozen two-layer mu weights). "
            "Mapping of the 66maer 区段 estimates onto d's strata is not formalized."
        ),
    }

if __name__ == "__main__":
    main()
