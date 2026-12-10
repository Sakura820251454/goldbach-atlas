# -*- coding: utf-8 -*-
"""Exp6d — exp6/6b re-run ONLY in D-nonempty regime (n ≳ 2.51e8).

Physics: D empty ⇒ #comp=1 ⇒ FTC boundary = full ∫_0^1 P = R(n) — regime
contamination. Must measure at n=1e9/2e9/5e9 (exp5 deep points).

Three columns per n:
  1. #comp          (wide connected components; also raw #iv uncapped)
  2. Σ_comp |Φ(end)| / n   (absolute endpoint budget)
  3. |Σ_comp Φ(end)| / n   (signed — B1′ true target)

Kernel: TRUE P = W_L·W_R·e(−nt) via c_k = Σ_{ω+ν=n+k} αβ (h_cap subsampled),
Φ = closed-form antiderivative of that P on k≠0 (c_0 piece reported separately).
Not a decorative proxy when c_map nonempty; fallback proxy flagged.

Baseline: |full coeff at n|/n when available (A1 orthogonal R(n) proxy).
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
        rng = np.random.default_rng(91 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def freq_map(items, max_terms=2_000_000):
    """Full-fibre frequency map (ω=step·h → amp), global term budget.

    h_cap was why ck=0 at large n (first-h samples miss ω+ν≈n).
    """
    m = defaultdict(complex)
    terms = 0
    for _a, _s, step, l, r, w in items:
        for h in range(l + 1, r + 1):
            m[step * h] += w
            terms += 1
            if terms >= max_terms:
                return dict(m)
    return dict(m)


def conv_c(FL, FR, n, k_cap=2000):
    """c_k for |k|≤k_cap via lookup (not O(|FL|·|FR|))."""
    c = defaultdict(complex)
    c0 = 0j
    # index FR once
    for w, al in FL.items():
        # k = w+v-n ⇒ v = n+k-w
        for k in range(-k_cap, k_cap + 1):
            v = n + k - w
            be = FR.get(v)
            if be is None:
                continue
            if k == 0:
                c0 += al * be
            else:
                c[k] += al * be
    return dict(c), c0


def raw_arcs_uncapped(n, max_q=None):
    """All reduced a/q with q≤B2 (or max_q), NO sample cap — #iv true count."""
    B, H = b2cut(n), hcut(n)
    if max_q is None:
        max_q = B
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
                arcs.append((al, be, q, a))
    return arcs


def merge_intervals(arcs, eps=1e-15):
    if not arcs:
        return []
    ivs = sorted((al, be) for al, be, *_ in arcs)
    comps = [list(ivs[0])]
    for al, be in ivs[1:]:
        if al <= comps[-1][1] + eps:
            comps[-1][1] = max(comps[-1][1], be)
        else:
            comps.append([al, be])
    return [(a, b) for a, b in comps]


def Phi(t, c_map, c0, proxy=None):
    """Antiderivative of P on k≠0; c0*t skipped (non-resonance requirement)."""
    src = c_map if c_map else (proxy or {})
    acc = 0j
    for k, ck in src.items():
        if k == 0:
            continue
        acc += ck * np.exp(2j * np.pi * k * t) / (2j * np.pi * k)
    return acc


def run_n(n, max_q=None, h_cap=20, k_cap=5000):
    U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
    M = big_step(n)
    S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
    S = min(S, 12000)
    need = min(max(B2, S) + 10, 1_500_000)
    mu = mobius_sieve(need)
    left = make_long(n, U, B1, S, mu)
    right = make_long(n, B1, B2, S, mu)

    FL, FR = freq_map(left), freq_map(right)
    c_map, c0 = conv_c(FL, FR, n, k_cap=k_cap)
    use_proxy = len(c_map) == 0 and c0 == 0
    proxy = None
    if use_proxy:
        proxy = defaultdict(complex)
        for w, al in FL.items():
            if w:
                proxy[w] += al
        for v, be in FR.items():
            if v:
                proxy[v] += be
        proxy = dict(proxy)

    arcs = raw_arcs_uncapped(n, max_q=max_q)
    comps = merge_intervals(arcs)

    sum_abs_end = 0.0
    signed_end = 0 + 0j
    sum_abs_ftc = 0.0
    signed_ftc = 0 + 0j
    for L, R in comps:
        pL, pR = Phi(L, c_map, c0, proxy), Phi(R, c_map, c0, proxy)
        sum_abs_end += abs(pL) + abs(pR)
        signed_end += pL + pR
        d = pR - pL
        sum_abs_ftc += abs(d)
        signed_ftc += d

    # baseline: full-period coeff at n = c0 (k=0 of convolution)
    return {
        "n": n,
        "bigStep": M,
        "H_over_n": hcut(n) / n,
        "n_iv_raw": len(arcs),
        "n_comp": len(comps),
        "wide_measure": float(sum(b - a for a, b in comps)),
        "n_ck": len(c_map),
        "use_proxy": use_proxy,
        "abs_c0": abs(c0),
        "abs_c0_over_n": abs(c0) / n,
        "sum_abs_Phi_end": sum_abs_end,
        "sum_abs_Phi_end_over_n": sum_abs_end / n,
        "abs_signed_Phi_end": abs(signed_end),
        "abs_signed_Phi_end_over_n": abs(signed_end) / n,
        "sum_abs_ftc": sum_abs_ftc,
        "sum_abs_ftc_over_n": sum_abs_ftc / n,
        "abs_signed_ftc": abs(signed_ftc),
        "abs_signed_ftc_over_n": abs(signed_ftc) / n,
        "n_left": len(left),
        "n_right": len(right),
    }


def main():
    # D-nonempty only (physics order): exp5 deep points + a bit beyond
    ns = [10**9, 2 * 10**9, 5 * 10**9]
    # also one D-empty control for regime contrast
    ns_ctrl = [10**6]

    rows = []
    print("=== Exp6d D-nonempty B1′ three columns ===", flush=True)
    for n in ns_ctrl + ns:
        # uncapped #iv can be large at small n (B2~100 → few thousand arcs) OK
        # at n=1e9 B2=1000 → ~3e5 reduced fractions — too many; cap q for arc
        # geometry only if needed, but report both: full B2 may be heavy.
        # Use max_q=min(B2, 200) for merge feasibility; also report full B2 count estimate.
        B2 = b2cut(n)
        max_q = min(B2, 200)
        r = run_n(n, max_q=max_q, h_cap=20, k_cap=5000)
        r["max_q_used"] = max_q
        r["B2"] = B2
        rows.append(r)
        regime = "D-empty" if r["H_over_n"] >= 0.5 else "D-nonempty"
        print(
            f"[{regime}] n={n:.0e}  #iv(q≤{max_q})={r['n_iv_raw']:5d}  "
            f"#comp={r['n_comp']:4d}  |wide|={r['wide_measure']:.4f}  "
            f"Σ|Φ|/n={r['sum_abs_Phi_end_over_n']:.4e}  "
            f"|ΣΦ|/n={r['abs_signed_Phi_end_over_n']:.4e}  "
            f"|c0|/n={r['abs_c0_over_n']:.4e}  "
            f"ck={r['n_ck']}{' PROXY' if r['use_proxy'] else ''}",
            flush=True,
        )

    fits = {}
    dn = [r for r in rows if r["H_over_n"] < 0.5]
    if len(dn) >= 3:
        xs = np.array([r["n"] for r in dn], float)
        for key in ("sum_abs_Phi_end", "abs_signed_Phi_end", "n_comp"):
            ys = np.array([r[key] for r in dn], float)
            if np.all(ys > 0):
                fits[f"{key}_alpha"], _ = fit_power_law(xs, ys)
    print(f"FITS D-nonempty only: {fits}", flush=True)

    print("\n=== verdict (physics columns) ===", flush=True)
    for r in rows:
        if r["H_over_n"] >= 0.5:
            print(f"n={r['n']:.0e}: D-EMPTY control (regime contaminated for B1′)", flush=True)
            continue
        a_ok = r["sum_abs_Phi_end_over_n"] < 1
        s_ok = r["abs_signed_Phi_end_over_n"] < 1
        # compare to baseline |c0|/n
        print(
            f"n={r['n']:.0e}: #comp={r['n_comp']}  "
            f"Σ|Φ|/n={r['sum_abs_Phi_end_over_n']:.3e} {'OK' if a_ok else 'BAD'}  "
            f"|ΣΦ|/n={r['abs_signed_Phi_end_over_n']:.3e} {'OK' if s_ok else 'BAD'}  "
            f"baseline|c0|/n={r['abs_c0_over_n']:.3e}  "
            f"ratio_signed_over_base={r['abs_signed_Phi_end_over_n']/r['abs_c0_over_n'] if r['abs_c0_over_n']>0 else float('nan'):.3f}",
            flush=True,
        )

    out = Path(__file__).resolve().parent / "exp6d_deeparcs_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
