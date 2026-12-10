# -*- coding: utf-8 -*-
"""Exp6b — B1′ (ii′) connected-component endpoint Φ scaling.

Per 物理几何派: do NOT sum raw arcs (overlap double-counts). Merge wide arcs
into connected components of the wide set on [0,1], then for each component
C=[L,R]:

  Φ(t) = Σ_{k≠0} c_k · phase(k t) / (2πi k)     (non-resonance antiderivative proxy)

Report:
  #comp(n)
  Σ_comp (|Φ(L)| + |Φ(R)|)          — endpoint magnitude sum
  Σ_comp |Φ(R) − Φ(L)|              — FTC integral sum (equals Σ‖∫_C P‖ if Φ is
                                      the true antiderivative of P restricted to
                                      nonzero freqs)

Verdicts:
  #comp → O(1) and Σ|Φ(end)| ≫ n  ⇒ B1′ dies on endpoint size (→ Ramanujan)
  Σ|Φ(end)| = o(n)                 ⇒ B1′ lives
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


def make_long(n, lo, hi, S, mu, cap=800):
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
            items.append((a, s, step, l, r, w))
    if len(items) > cap:
        rng = np.random.default_rng(51 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def freq_map(items, h_cap=16):
    m = defaultdict(complex)
    for _a, _s, step, l, r, w in items:
        for h in range(l + 1, min(r, l + h_cap) + 1):
            m[step * h] += w
    return dict(m)


def conv_c(FL, FR, n, k_cap=3000):
    c = defaultdict(complex)
    for w, al in FL.items():
        for v, be in FR.items():
            k = w + v - n
            if -k_cap <= k <= k_cap and k != 0:
                c[k] += al * be
    # keep k=0 separately for diagnostics only
    c0 = 0j
    for w, al in FL.items():
        be = FR.get(n - w)
        if be is not None:
            c0 += al * be
    return dict(c), c0


def raw_arcs(n, max_q):
    B, H = b2cut(n), hcut(n)
    arcs = []
    for q in range(1, min(B, max_q) + 1):
        eta = H / (q * n)
        for a in range(1, q + 1):
            if math.gcd(a, q) != 1:
                continue
            c = a / q
            al = max(0.0, c - eta)
            be = min(1.0, c + eta)
            if be > al:
                arcs.append((al, be))
    return arcs


def merge_intervals(arcs, eps=1e-15):
    """Union of overlapping/touching intervals → connected components."""
    if not arcs:
        return []
    arcs = sorted(arcs)
    comps = [list(arcs[0])]
    for al, be in arcs[1:]:
        if al <= comps[-1][1] + eps:
            comps[-1][1] = max(comps[-1][1], be)
        else:
            comps.append([al, be])
    return [(a, b) for a, b in comps]


def Phi(t, c_map, proxy_map=None):
    """Σ_{k≠0} c_k phase(k t)/(2πi k).

    If c_map empty (no ω+ν≈n pairs in subsampled kernel), fall back to
    non-resonance proxy on raw wave freqs (physics: any freqs≠0 proxy OK
    for scaling — avoids false Φ=0 / fake o(n)).
    """
    src = c_map if c_map else (proxy_map or {})
    acc = 0j
    for k, ck in src.items():
        if k == 0:
            continue
        acc += ck * np.exp(2j * np.pi * k * t) / (2j * np.pi * k)
    return acc


def proxy_freqs(FL, FR):
    """Separable non-resonance amps: use FL and FR directly as Φ freqs."""
    m = defaultdict(complex)
    for w, al in FL.items():
        if w != 0:
            m[w] += al
    for v, be in FR.items():
        if v != 0:
            m[v] += be
    return dict(m)


def run_n(n, max_q=32, h_cap=16, k_cap=3000):
    U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
    M = big_step(n)
    S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
    S = min(S, 10000)
    need = min(max(B2, S) + 10, 1_500_000)
    mu = mobius_sieve(need)
    left = make_long(n, U, B1, S, mu)
    right = make_long(n, B1, B2, S, mu)

    FL, FR = freq_map(left, h_cap), freq_map(right, h_cap)
    c_map, c0 = conv_c(FL, FR, n, k_cap=k_cap)
    use_proxy = len(c_map) == 0
    pmap = proxy_freqs(FL, FR) if use_proxy else None

    arcs = raw_arcs(n, max_q)
    comps = merge_intervals(arcs)

    sum_end = 0.0  # Σ (|Φ(L)|+|Φ(R)|)
    sum_ftc = 0.0  # Σ |Φ(R)-Φ(L)|
    sum_abs_ftc_signed = 0.0
    Phi_vals = []
    for L, R in comps:
        pL, pR = Phi(L, c_map, pmap), Phi(R, c_map, pmap)
        sum_end += abs(pL) + abs(pR)
        d = pR - pL
        sum_ftc += abs(d)
        sum_abs_ftc_signed += d  # signed sum of FTC pieces
        Phi_vals.append((L, R, abs(pL), abs(pR), abs(d)))

    H = hcut(n)
    return {
        "n": n,
        "bigStep": M,
        "H_over_n": H / n,
        "n_raw_arcs": len(arcs),
        "n_comp": len(comps),
        "comp_len_mean": float(np.mean([b - a for a, b in comps])) if comps else 0.0,
        "n_ck": len(c_map),
        "use_proxy": use_proxy,
        "n_proxy": len(pmap) if pmap else 0,
        "abs_c0": abs(c0),
        "sum_abs_Phi_end": sum_end,
        "sum_abs_Phi_end_over_n": sum_end / n,
        "sum_abs_ftc": sum_ftc,
        "sum_abs_ftc_over_n": sum_ftc / n,
        "abs_sum_ftc": abs(sum_abs_ftc_signed),
        "abs_sum_ftc_over_n": abs(sum_abs_ftc_signed) / n,
        "max_end": max((max(p[2], p[3]) for p in Phi_vals), default=0.0),
        "max_ftc": max((p[4] for p in Phi_vals), default=0.0),
        # cover measure of wide
        "wide_measure": float(sum(b - a for a, b in comps)),
    }


def main():
    # wide measure → 0 as n grows; comps may split. Include small→large n.
    ns = [2000, 8000, 32000, 128000, 512000, 2_000_000, 10**7, 10**8, 10**9]
    max_q = 32

    rows = []
    print("=== Exp6b B1′ (ii′) connected-component endpoints ===", flush=True)
    for n in ns:
        r = run_n(n, max_q=max_q)
        rows.append(r)
        print(
            f"n={n:10d}  #comp={r['n_comp']:4d}  raw={r['n_raw_arcs']:4d}  "
            f"|wide|={r['wide_measure']:.4f}  "
            f"Σ|Φ_end|/n={r['sum_abs_Phi_end_over_n']:.4e}  "
            f"Σ|FTC|/n={r['sum_abs_ftc_over_n']:.4e}  "
            f"|ΣFTC|/n={r['abs_sum_ftc_over_n']:.4e}  "
            f"ck={r['n_ck']}",
            flush=True,
        )

    fits = {}
    xs = np.array([r["n"] for r in rows], float)
    for key in ("sum_abs_Phi_end", "sum_abs_ftc", "n_comp"):
        ys = np.array([r[key] for r in rows], float)
        pos = ys > 0
        if pos.sum() >= 3:
            fits[f"{key}_alpha"], _ = fit_power_law(xs[pos], ys[pos])
    print(f"FITS: {fits}", flush=True)

    print("\n=== verdict (ii′) ===", flush=True)
    for r in rows:
        end_ok = r["sum_abs_Phi_end_over_n"] < 1.0
        ftc_ok = r["sum_abs_ftc_over_n"] < 1.0
        print(
            f"  n={r['n']:10d}: Σ|Φ_end|/n={r['sum_abs_Phi_end_over_n']:.4e} "
            f"{'o(n)-OK' if end_ok else '≫n BAD'}  |  "
            f"Σ|FTC|/n={r['sum_abs_ftc_over_n']:.4e} "
            f"{'o(n)-OK' if ftc_ok else '≫n BAD'}  |  #comp={r['n_comp']}",
            flush=True,
        )

    # special: last few points for #comp collapse check
    if rows:
        last = rows[-1]
        if last["n_comp"] <= 4 and last["sum_abs_Phi_end_over_n"] >= 1:
            print(
                "INTERPRET: #comp O(1) but Σ|Φ_end|≳n → B1′ dies on endpoint size → Ramanujan",
                flush=True,
            )
        elif last["sum_abs_Phi_end_over_n"] < 1:
            print("INTERPRET: Σ|Φ_end|=o(n) → B1′ lives (endpoint sum)", flush=True)

    out = Path(__file__).resolve().parent / "exp6b_comp_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
