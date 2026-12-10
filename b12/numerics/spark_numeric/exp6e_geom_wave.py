# -*- coding: utf-8 -*-
"""Exp6e — true-P B1′ at D-nonempty n via geometric wave closed form.

wave(u,l,r,t) = Σ_{h=l+1}^r e^{2πi u h t}
  = e^{2πi u (l+1) t} · (1 − e^{2πi u (r−l) t}) / (1 − e^{2πi u t})   if e^{2πi u t}≠1
  = (r−l)                                                             if u t ∈ ℤ

P(t) = W_L(t)·W_R(t)·e^{−2πi n t}   (true product, no freq convolution needed)

For each wide connected component C=[L,R]:
  ∫_C P  by Simpson (true B1′ FTC piece)
Report: #iv, #comp, Σ|∫_C|/n, |Σ∫_C|/n, and baseline ∫_0^1 P /n (=R(n) when D empty).

Also Ramanujan endpoint probe: at t=a/q, group wave freqs u mod q and compare
|Φ_ungrp| vs |Φ_grp| reduction factor (Φ = antiderivative proxy on closed-form
wave amplitudes at that t — light version).
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import b1cut, b2cut, big_step, fit_power_law, hcut, mobius_sieve, ucut  # noqa: E402


def make_long(n, lo, hi, S, mu, cap=600):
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
        rng = np.random.default_rng(131 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def wave_closed(u: int, l: int, r: int, t: float) -> complex:
    """Σ_{h=l+1..r} exp(2πi u h t) via geometric series."""
    if r <= l:
        return 0j
    length = r - l
    x = (u * t) % 1.0
    if min(x, 1.0 - x) < 1e-15:
        # u t integer → all phases 1
        return complex(length, 0.0)
    # e^{2πi u (l+1) t} * (1 - e^{2πi u length t}) / (1 - e^{2πi u t})
    e1 = np.exp(2j * np.pi * u * (l + 1) * t)
    e_len = np.exp(2j * np.pi * u * length * t)
    e_u = np.exp(2j * np.pi * u * t)
    return e1 * (1 - e_len) / (1 - e_u)


def W_band(items, t: float) -> complex:
    acc = 0j
    for step, l, r, w in items:
        acc += w * wave_closed(step, l, r, t)
    return acc


def P_true(left, right, n: int, t: float) -> complex:
    return W_band(left, t) * W_band(right, t) * np.exp(-2j * np.pi * n * t)


def simpson(f, a: float, b: float, n_odd: int = 33) -> complex:
    """Composite Simpson, n_odd must be odd."""
    if b <= a:
        return 0j
    if n_odd % 2 == 0:
        n_odd += 1
    h = (b - a) / (n_odd - 1)
    xs = a + h * np.arange(n_odd)
    ys = np.array([f(float(x)) for x in xs], dtype=np.complex128)
    w = np.ones(n_odd)
    w[1:-1:2] = 4
    w[2:-1:2] = 2
    return complex(h / 3 * np.sum(w * ys))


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


def ramanujan_endpoint_probe(left, right, n, q=16, a=1, n_freq=400):
    """At t=a/q: compute |W| and grouped-by-step-mod-q |W_group| reduction.

    Light: amplitude of each atom's wave at t, group by step % q, sum groups
    then total — reduction factor = |sum all| / |sum of group sums| is 1 by
    linearity; instead measure cancellation WITHIN: |Σ amp| vs Σ|amp| (coherence)
    and per-residue-class coherence.
    """
    t = a / q
    amps = []
    for step, l, r, w in left:
        amps.append((step % q, w * wave_closed(step, l, r, t)))
    if not amps:
        return None
    total = sum(z for _, z in amps)
    l1 = sum(abs(z) for _, z in amps)
    # per residue
    from collections import defaultdict

    g = defaultdict(complex)
    for m, z in amps:
        g[m] += z
    grp_l1 = sum(abs(z) for z in g.values())
    grp_total = sum(g.values())
    return {
        "q": q,
        "a": a,
        "coherence_ungrp": abs(total) / l1 if l1 else 0.0,
        "coherence_grp": abs(grp_total) / grp_l1 if grp_l1 else 0.0,
        "reduction_grp_vs_raw_l1": (abs(grp_total) / grp_l1) / (abs(total) / l1)
        if l1 and abs(total) > 0
        else float("nan"),
        "n_residues_used": len(g),
        "abs_total": abs(total),
        "l1": l1,
    }


def run_n(n, max_q=80, n_simp=33):
    U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
    M = big_step(n)
    S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
    S = min(S, 8000)
    need = min(max(B2, S) + 10, 1_500_000)
    mu = mobius_sieve(need)
    left = make_long(n, U, B1, S, mu)
    right = make_long(n, B1, B2, S, mu)

    def integrand(t):
        return P_true(left, right, n, t)

    # baseline full integral R(n)
    R = simpson(integrand, 0.0, 1.0, n_odd=129)

    arcs = raw_arcs(n, max_q=max_q)
    comps = merge_intervals(arcs)

    sum_abs = 0.0
    signed = 0 + 0j
    for L, Rbound in comps:
        piece = simpson(integrand, L, Rbound, n_odd=n_simp)
        sum_abs += abs(piece)
        signed += piece

    # Ramanujan probe at one reduced fraction
    q_p = min(16, b2cut(n))
    ram = ramanujan_endpoint_probe(left, right, n, q=q_p, a=1)

    return {
        "n": n,
        "bigStep": M,
        "H_over_n": hcut(n) / n,
        "n_iv": len(arcs),
        "n_comp": len(comps),
        "wide_measure": float(sum(b - a for a, b in comps)),
        "sum_abs_int": sum_abs,
        "sum_abs_int_over_n": sum_abs / n,
        "abs_signed_int": abs(signed),
        "abs_signed_int_over_n": abs(signed) / n,
        "abs_R": abs(R),
        "abs_R_over_n": abs(R) / n,
        # B1′ excess over full integral (when D nonempty, wide ≠ [0,1])
        "excess_over_R": abs(signed - R),
        "excess_over_R_over_n": abs(signed - R) / n,
        "n_left": len(left),
        "n_right": len(right),
        "ramanujan": ram,
    }


def main():
    # D-empty control + D-nonempty required points
    ns = [(10**6, "D-empty"), (10**9, "D-nonempty"), (2 * 10**9, "D-nonempty"), (5 * 10**9, "D-nonempty")]
    rows = []
    print("=== Exp6e true-P geometric wave · D-nonempty B1′ ===", flush=True)
    for n, regime in ns:
        r = run_n(n, max_q=80, n_simp=33)
        r["regime"] = regime
        rows.append(r)
        print(
            f"[{regime}] n={n:.0e} #iv={r['n_iv']:4d} #comp={r['n_comp']:3d} "
            f"|wide|={r['wide_measure']:.4f} "
            f"Σ|∫|/n={r['sum_abs_int_over_n']:.4e} "
            f"|Σ∫|/n={r['abs_signed_int_over_n']:.4e} "
            f"|R|/n={r['abs_R_over_n']:.4e} "
            f"excess/n={r['excess_over_R_over_n']:.4e}",
            flush=True,
        )
        if r["ramanujan"]:
            ram = r["ramanujan"]
            print(
                f"    Ramanujan q={ram['q']}: coh_ungrp={ram['coherence_ungrp']:.4f} "
                f"coh_grp={ram['coherence_grp']:.4f} "
                f"n_res={ram['n_residues_used']}",
                flush=True,
            )

    dn = [r for r in rows if r["regime"] == "D-nonempty"]
    fits = {}
    if len(dn) >= 3:
        xs = np.array([r["n"] for r in dn], float)
        for key in ("sum_abs_int", "abs_signed_int", "abs_R"):
            ys = np.array([r[key] for r in dn], float)
            if np.all(ys > 0):
                fits[f"{key}_alpha"], _ = fit_power_law(xs, ys)
    print(f"FITS D-nonempty: {fits}", flush=True)

    print("\n=== verdict ===", flush=True)
    for r in rows:
        ok_a = r["sum_abs_int_over_n"] < 1
        ok_s = r["abs_signed_int_over_n"] < 1
        print(
            f"n={r['n']:.0e} [{r['regime']}]: "
            f"Σ|∫|/n={'OK' if ok_a else 'BAD'}({r['sum_abs_int_over_n']:.3e})  "
            f"|Σ∫|/n={'OK' if ok_s else 'BAD'}({r['abs_signed_int_over_n']:.3e})  "
            f"#comp={r['n_comp']}",
            flush=True,
        )

    out = Path(__file__).resolve().parent / "exp6e_trueP_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
