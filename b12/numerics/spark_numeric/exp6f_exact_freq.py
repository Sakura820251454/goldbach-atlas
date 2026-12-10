# -*- coding: utf-8 -*-
"""Exp6f — exact frequency-domain true-P integrals (no naive Simpson).

R(n) = ∫_0^1 P = c_0 = Σ_{ω+ν=n} α β     (A1 orthogonal)
∫_C P = Σ_{m≠0} c_m · E_m(C) + c_0·|C|   for each component C=[L,R]
E_m(L,R) = (e(mR)−e(mL))/(2πi m)

c_m enumerated by atom-pair Diophantine: ω=u·h, ν=v·k, m=u h+v k−n,
h∈(l1,r1], k∈(l2,r2], |m|≤m_cap.

D-nonempty n=1e9/2e9/5e9 + D-empty control.
Ramanujan endpoint: at t=a/q, |W| grouped vs ungrouped coherence (true wave).
"""
from __future__ import annotations

import json
import math
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import b1cut, b2cut, big_step, fit_power_law, hcut, mobius_sieve, ucut  # noqa: E402


def make_long(n, lo, hi, S, mu, cap=400):
    M, U = big_step(n), ucut(n)
    items = []
    for a in range(lo + 1, hi + 1):
        if a >= len(mu):
            break
        s_min = M // a + 1
        s_max = min(S, n, len(mu) - 1)
        for s in range(max(1, s_min), s_max + 1):
            step = a * s
            if step <= M:
                continue
            r = n // step
            l = U // s
            if r <= l:
                continue
            w = float(mu[a]) * float(mu[s])
            if w == 0.0:
                continue
            items.append((step, l, r, w))
    if len(items) > cap:
        rng = np.random.default_rng(191 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def solve_pairs(u, v, target, l1, r1, l2, r2):
    """Yield (h,k) with u h + v k = target, h∈(l1,r1], k∈(l2,r2]."""
    # u h ≡ target (mod v) → h ≡ target * u^{-1} (mod v/g)
    g = math.gcd(u, v)
    if target % g != 0:
        return
    u1, v1, t1 = u // g, v // g, target // g
    # u1 h ≡ t1 (mod v1)
    try:
        inv = pow(u1, -1, v1)
    except ValueError:
        return
    h0 = (t1 * inv) % v1
    # h = h0 + t·v1, k = (target − u h)/v
    # h ∈ (l1, r1]
    if v1 == 0:
        return
    # smallest t with h > l1
    # h0 + t v1 > l1 ⇒ t ≥ floor((l1 − h0)/v1) + 1 if exact etc.
    t_min = math.floor((l1 - h0) / v1) + 1
    t_max = math.floor((r1 - h0) / v1)
    for t in range(t_min, t_max + 1):
        h = h0 + t * v1
        if h <= l1 or h > r1:
            continue
        num = target - u * h
        if num % v != 0:
            continue
        k = num // v
        if l2 < k <= r2:
            yield h, k


def build_cmap(left, right, n, m_cap=2000, max_pairs=400_000):
    """c_m = Σ α β over u h + v k = n+m, |m|≤m_cap.

    Fast path: for each atom pair, vectorize over h — since long-atom steps
    v > bigStep ≫ 2·m_cap, at most one residue m≡ uh−n (mod v) falls in
    [−m_cap, m_cap] per h.
    """
    c = defaultdict(complex)
    pairs = 0
    for u, l1, r1, w1 in left:
        for v, l2, r2, w2 in right:
            pairs += 1
            if pairs > max_pairs:
                break
            if r1 <= l1 or r2 <= l2:
                continue
            # h ∈ (l1, r1]
            hs = np.arange(l1 + 1, r1 + 1, dtype=np.int64)
            if hs.size == 0:
                continue
            diff = u * hs - n  # ≡ −m (mod v)?  m = uh+vk−n ⇒ uh−n = m−vk ≡ m (mod v)
            # m ≡ diff (mod v); center to (−v/2, v/2]
            rmod = np.mod(diff, v)
            m = np.where(rmod > (v // 2), rmod - v, rmod)
            # also consider m = rmod − v already done; if v small, more residues
            # when v ≤ 2·m_cap, check second neighbor too
            if v <= 2 * m_cap:
                m2 = m + np.where(diff >= 0, -v, v)  # alternate — rebuild properly below
                # fall back to explicit k loop for small v
                for h in range(l1 + 1, r1 + 1):
                    base = u * h
                    lo, hi = n - m_cap - base, n + m_cap - base
                    k_lo = max(math.ceil(lo / v), l2 + 1)
                    k_hi = min(math.floor(hi / v), r2)
                    for k in range(k_lo, k_hi + 1):
                        mm = base + v * k - n
                        if abs(mm) <= m_cap:
                            c[mm] += w1 * w2
                continue
            valid = np.abs(m) <= m_cap
            if not np.any(valid):
                continue
            hs_v = hs[valid]
            m_v = m[valid]
            # k = (n + m − u h) / v
            num = n + m_v - u * hs_v
            ok = num % v == 0
            if not np.any(ok):
                continue
            k = num[ok] // v
            m_ok = m_v[ok]
            in_k = (k > l2) & (k <= r2)
            if not np.any(in_k):
                continue
            m_final = m_ok[in_k]
            # accumulate
            for mm in m_final:
                c[int(mm)] += w1 * w2
        if pairs > max_pairs:
            break
    return dict(c)


def E_m(m: int, L: float, R: float) -> complex:
    if R <= L:
        return 0j
    if m == 0:
        return complex(R - L, 0.0)
    return (np.exp(2j * np.pi * m * R) - np.exp(2j * np.pi * m * L)) / (2j * np.pi * m)


def raw_arcs(n, max_q):
    B, H = b2cut(n), hcut(n)
    arcs = []
    for q in range(1, min(B, max_q) + 1):
        eta = H / (q * n)
        for a in range(1, q + 1):
            if math.gcd(a, q) != 1:
                continue
            c0 = a / q
            al = max(0.0, c0 - eta)
            be = min(1.0, c0 + eta)
            if be > al:
                arcs.append((al, be))
    return arcs


def merge_intervals(arcs, eps=1e-15):
    if not arcs:
        return []
    ivs = sorted(arcs)
    comps = [list(ivs[0])]
    for al, be in ivs[1:]:
        if al <= comps[-1][1] + eps:
            comps[-1][1] = max(comps[-1][1], be)
        else:
            comps.append([al, be])
    return [(a, b) for a, b in comps]


def wave_closed(u, l, r, t):
    if r <= l:
        return 0j
    length = r - l
    x = (u * t) % 1.0
    if min(x, 1.0 - x) < 1e-14:
        return complex(length, 0.0)
    e1 = np.exp(2j * np.pi * u * (l + 1) * t)
    e_len = np.exp(2j * np.pi * u * length * t)
    e_u = np.exp(2j * np.pi * u * t)
    return e1 * (1 - e_len) / (1 - e_u)


def ramanujan_coherence(left, q=16, a=1):
    t = a / q
    from collections import defaultdict

    amps = [(step % q, w * wave_closed(step, l, r, t)) for step, l, r, w in left]
    if not amps:
        return None
    total = sum(z for _, z in amps)
    l1 = sum(abs(z) for _, z in amps)
    g = defaultdict(complex)
    for m, z in amps:
        g[m] += z
    grp_l1 = sum(abs(z) for z in g.values())
    grp_tot = sum(g.values())
    return {
        "coh_ungrp": abs(total) / l1 if l1 else 0.0,
        "coh_grp": abs(grp_tot) / grp_l1 if grp_l1 else 0.0,
        "n_res": len(g),
        # Ramanujan-scale: |Σ amp| vs gcd-size heuristic
        "abs_total": abs(total),
        "l1": l1,
    }


def run_n(n, max_q=64, m_cap=1500):
    U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
    M = big_step(n)
    S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
    S = min(S, 6000)
    need = min(max(B2, S) + 10, 1_200_000)
    mu = mobius_sieve(need)
    left = make_long(n, U, B1, S, mu, cap=300)
    right = make_long(n, B1, B2, S, mu, cap=300)

    cmap = build_cmap(left, right, n, m_cap=m_cap)
    c0 = cmap.pop(0, 0j)

    arcs = raw_arcs(n, max_q=max_q)
    comps = merge_intervals(arcs)

    sum_abs = 0.0
    signed = 0j
    for L, Rb in comps:
        piece = c0 * (Rb - L)  # m=0 part
        for m, cm in cmap.items():
            piece += cm * E_m(m, L, Rb)
        sum_abs += abs(piece)
        signed += piece

    R = c0  # ∫_0^1 P = c0 exactly
    ram = ramanujan_coherence(left, q=min(16, B2), a=1)

    # signed excess = ∫_wide − R = −∫_D = −longLongPair (狂想 identity)
    excess_signed = signed - R

    return {
        "n": n,
        "regime": "D-empty" if hcut(n) / n >= 0.5 else "D-nonempty",
        "bigStep": M,
        "H_over_n": hcut(n) / n,
        "n_iv": len(arcs),
        "n_comp": len(comps),
        "wide_measure": float(sum(b - a for a, b in comps)),
        "n_ck": len(cmap) + (1 if c0 else 0),
        "abs_c0": abs(c0),
        "abs_c0_over_n": abs(c0) / n,
        "sum_abs_wide": sum_abs,
        "sum_abs_wide_over_n": sum_abs / n,
        "abs_signed_wide": abs(signed),
        "abs_signed_wide_over_n": abs(signed) / n,
        "signed_wide_re": float(signed.real),
        "signed_wide_im": float(signed.imag),
        "R_re": float(R.real),
        "R_im": float(R.imag),
        "abs_R_over_n": abs(R) / n,
        "excess_wide_minus_R_over_n": abs(signed - R) / n,
        # SIGNED excess/n = −longLongPair/n  (狂想: 主序列)
        "excess_signed_re_over_n": float(excess_signed.real) / n,
        "excess_signed_im_over_n": float(excess_signed.imag) / n,
        "excess_signed_abs_over_n": abs(excess_signed) / n,
        "n_left": len(left),
        "n_right": len(right),
        "m_cap": m_cap,
        "ramanujan": ram,
    }


def main():
    pts = [10**6, 10**9, 2 * 10**9, 5 * 10**9]
    rows = []
    print("=== Exp6f exact-frequency true-P B1′ ===", flush=True)
    for n in pts:
        r = run_n(n, max_q=64, m_cap=1200)
        rows.append(r)
        print(
            f"[{r['regime']}] n={n:.0e} #iv={r['n_iv']:4d} #comp={r['n_comp']:3d} "
            f"|wide|={r['wide_measure']:.4f} ck={r['n_ck']} "
            f"|R|/n={r['abs_R_over_n']:.4e} "
            f"Σ|wide|/n={r['sum_abs_wide_over_n']:.4e} "
            f"|Σwide|/n={r['abs_signed_wide_over_n']:.4e} "
            f"excess_signed/n=({r['excess_signed_re_over_n']:.4e}"
            f"{r['excess_signed_im_over_n']:+.4e}i) "
            f"|excess|/n={r['excess_signed_abs_over_n']:.4e}",
            flush=True,
        )
        if r["ramanujan"]:
            ram = r["ramanujan"]
            print(
                f"    Ram coh_ungrp={ram['coh_ungrp']:.4f} coh_grp={ram['coh_grp']:.4f} "
                f"n_res={ram['n_res']}",
                flush=True,
            )

    dn = [r for r in rows if r["regime"] == "D-nonempty"]
    fits = {}
    if len(dn) >= 3:
        xs = np.array([r["n"] for r in dn], float)
        for key in ("sum_abs_wide", "abs_signed_wide", "abs_c0"):
            ys = np.array([r[key] for r in dn], float)
            if np.all(ys > 0):
                fits[f"{key}_alpha"], _ = fit_power_law(xs, ys)
    print(f"FITS D-nonempty: {fits}", flush=True)

    print("\n=== verdict ===", flush=True)
    for r in rows:
        print(
            f"n={r['n']:.0e} [{r['regime']}]: "
            f"Σ|W|/n={r['sum_abs_wide_over_n']:.4e} "
            f"{'OK' if r['sum_abs_wide_over_n'] < 1 else 'BAD'}  "
            f"|ΣW|/n={r['abs_signed_wide_over_n']:.4e} "
            f"{'OK' if r['abs_signed_wide_over_n'] < 1 else 'BAD'}  "
            f"|R|/n={r['abs_R_over_n']:.4e}  #comp={r['n_comp']}",
            flush=True,
        )

    out = Path(__file__).resolve().parent / "exp6f_exact_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
