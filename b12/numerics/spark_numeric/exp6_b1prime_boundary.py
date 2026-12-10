# -*- coding: utf-8 -*-
"""Exp6 — B1′ wide-boundary-sum preview (插队第一, per 狂想/物理几何派).

For each wide arc I = [a/q − η, a/q + η] ∩ [0,1], η = H/(q n),
compute closed-form arc integral of P(t)=W_L(t)·W_R(t)·e(−n t):

  P(t) = Σ_k c_k e(k t),  c_k = Σ_{ω+ν−n=k} α_ω β_ν
  ∫_I P = Σ_k c_k · E_k(I),  E_k(I)=(e(k β)−e(k α))/(2πi k)  (k≠0),  |I| (k=0)

(Convention: phase(x)=e^{2πi x}, so e(ω t) means phase(ω t) with ω integer →
  ∫_α^β phase(k t) dt = (phase(kβ)−phase(kα))/(2πi k).)

Outputs:
  - per-n: Σ_I ‖F_I‖ (unsigned), |Σ_I F_I| (signed), after Farey-endpoint pairing
  - scaling of Σ‖F_I‖ / n  → o(n)?  (B1′ lives)
  - G1: step-mod-q group count → effective geometric-type count (light)

Also reports G2 as requested: Σ_I ‖F_I‖ vs n.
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


def make_long(n, lo, hi, S, mu, cap=1200):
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
        rng = np.random.default_rng(31 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def freq_map(items, h_cap=20):
    """freq ω = step·h → amp (weight × 1 per h term of geometric wave)."""
    m = defaultdict(complex)
    for _a, _s, step, l, r, w in items:
        for h in range(l + 1, min(r, l + h_cap) + 1):
            m[step * h] += w
    return dict(m)


def conv_c_at_offset(FL, FR, n, k_cap=4000):
    """c_k for k in roughly [-k_cap, k_cap]: c_k = Σ_{ω+ν=n+k} α β."""
    # iterate left freqs, accumulate into dict keyed by k=ω+ν−n
    c = defaultdict(complex)
    # index right
    for w, al in FL.items():
        for v, be in FR.items():
            k = w + v - n
            if abs(k) <= k_cap:
                c[k] += al * be
            # early: FR can be large — break structure below
    return dict(c)


def conv_c_fast(FL, FR, n, k_cap=4000):
    """c_k = Σ_{ω+ν = n+k} — only sum pairs whose freq sum near n."""
    c = defaultdict(complex)
    # bucket right freqs
    for w, al in FL.items():
        # need ν = n+k−w for |k|≤k_cap ⇒ ν ∈ [n−k_cap−w, n+k_cap−w]
        lo = n - k_cap - w
        hi = n + k_cap - w
        # linear scan FR is O(|FL|·|FR|); FR is dict — iterate keys near range
        # For moderate sizes just scan all ν (cap FR size already)
        for v, be in FR.items():
            k = w + v - n
            if -k_cap <= k <= k_cap:
                c[k] += al * be
    return dict(c)


def arc_E(k: int, alpha: float, beta: float) -> complex:
    """∫_α^β phase(k t) dt with phase(x)=exp(2πi x)."""
    if k == 0:
        return complex(beta - alpha, 0.0)
    # (phase(kβ)−phase(kα)) / (2πi k)
    return (np.exp(2j * np.pi * k * beta) - np.exp(2j * np.pi * k * alpha)) / (
        2j * np.pi * k
    )


def wide_arcs(n: int, max_q: int | None = None):
    """List of (q, a, alpha, beta) clipped to [0,1]."""
    B, H = b2cut(n), hcut(n)
    if max_q is None:
        max_q = B
    arcs = []
    for q in range(1, min(B, max_q) + 1):
        eta = H / (q * n)
        for a in range(1, q + 1):
            if math.gcd(a, q) != 1:
                continue
            center = a / q
            alpha = max(0.0, center - eta)
            beta = min(1.0, center + eta)
            if beta > alpha:
                arcs.append((q, a, alpha, beta))
    return arcs


def farey_pairs(arcs):
    """Group arcs sharing an endpoint (within 1e-12) — for endpoint cancellation preview."""
    # map rounded endpoint → list of (idx, side)
    ep = defaultdict(list)
    for i, (q, a, al, be) in enumerate(arcs):
        ep[round(al, 12)].append((i, "L"))
        ep[round(be, 12)].append((i, "R"))
    pairs = []
    for e, lst in ep.items():
        if len(lst) >= 2:
            pairs.append((e, lst))
    return pairs


def g1_mod_groups(n, left, right, q_test=8):
    """Light G1: for a sample q, group long atoms by step mod q; report group sizes
    and whether group's steps share a single geometric ratio (they do by def —
    instead report #distinct steps per group as 'effective complexity')."""
    B = b2cut(n)
    q = min(q_test, B)
    out = {}
    for name, items in (("L", left), ("R", right)):
        g = defaultdict(list)
        for it in items:
            g[it[2] % q].append(it[2])
        sizes = sorted((len(v), len(set(v))) for v in g.values())
        out[name] = {
            "q": q,
            "n_groups": len(g),
            "group_size_max": max((len(v) for v in g.values()), default=0),
            "distinct_step_max": max((len(set(v)) for v in g.values()), default=0),
            # if closed form needs one geom per distinct step: complexity = distinct steps
            "mean_distinct_per_group": float(
                np.mean([len(set(v)) for v in g.values()]) if g else 0
            ),
        }
    return out


def run_n(n: int, max_q: int, h_cap: int, k_cap: int) -> dict:
    U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
    M = big_step(n)
    S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
    S = min(S, 12000)
    need = min(max(B2, S) + 10, 1_500_000)
    mu = mobius_sieve(need)
    left = make_long(n, U, B1, S, mu, cap=800)
    right = make_long(n, B1, B2, S, mu, cap=800)

    FL = freq_map(left, h_cap=h_cap)
    FR = freq_map(right, h_cap=h_cap)
    c = conv_c_fast(FL, FR, n, k_cap=k_cap)

    arcs = wide_arcs(n, max_q=max_q)
    abs_sum = 0.0
    signed = 0 + 0j
    per_arc = []
    for q, a, al, be in arcs:
        F = 0j
        for k, ck in c.items():
            F += ck * arc_E(k, al, be)
        abs_sum += abs(F)
        signed += F
        per_arc.append({"q": q, "a": a, "absF": abs(F), "argF": float(np.angle(F))})

    # Farey endpoint pairing preview: sum F over arcs, vs sum of |F|; also
    # pair arcs that share endpoints and opposite orientation heuristic
    pairs = farey_pairs(arcs)
    # crude paired cancel: for each shared endpoint with ≥2 arcs, subtract mean
    # (not exact — just diagnostic of endpoint multiplicity)
    ep_mult = [len(lst) for _, lst in pairs]
    g1 = g1_mod_groups(n, left, right, q_test=min(8, B2))

    return {
        "n": n,
        "bigStep": M,
        "H_over_n": hcut(n) / n,
        "n_arcs": len(arcs),
        "n_left": len(left),
        "n_right": len(right),
        "n_freq_L": len(FL),
        "n_freq_R": len(FR),
        "n_ck": len(c),
        "sum_abs_F": abs_sum,
        "abs_signed_F": abs(signed),
        "sum_abs_F_over_n": abs_sum / n,
        "abs_signed_F_over_n": abs(signed) / n,
        "max_abs_F": max((p["absF"] for p in per_arc), default=0.0),
        "endpoint_pairs": len(pairs),
        "endpoint_mult_mean": float(np.mean(ep_mult)) if ep_mult else 0.0,
        "endpoint_mult_max": max(ep_mult) if ep_mult else 0,
        "g1": g1,
        "top_arcs": sorted(per_arc, key=lambda p: -p["absF"])[:10],
    }


def main():
    # arcs exist even for small n (wide is huge); boundary sum is about wide side
    # Constructor wants scaling of arc integral half — use wide range of n
    ns = [2000, 8000, 32000, 128000, 512000, 2_000_000, 10**7]
    max_q = 24  # keep arcs manageable: q≤24 reduced residues
    h_cap = 12
    k_cap = 2000

    rows = []
    print("=== Exp6 B1′ wide boundary sum ===", flush=True)
    for n in ns:
        r = run_n(n, max_q=max_q, h_cap=h_cap, k_cap=k_cap)
        rows.append(r)
        print(
            f"n={n:8d}  arcs={r['n_arcs']:3d}  Σ‖F‖/n={r['sum_abs_F_over_n']:.4e}  "
            f"|ΣF|/n={r['abs_signed_F_over_n']:.4e}  "
            f"max‖F‖={r['max_abs_F']:.3e}  "
            f"ck={r['n_ck']}  endpairs={r['endpoint_pairs']}",
            flush=True,
        )
        print(
            f"         G1 L groups={r['g1']['L']['n_groups']} "
            f"mean_distinct={r['g1']['L']['mean_distinct_per_group']:.1f} | "
            f"R groups={r['g1']['R']['n_groups']} "
            f"mean_distinct={r['g1']['R']['mean_distinct_per_group']:.1f}",
            flush=True,
        )

    fits = {}
    xs = np.array([r["n"] for r in rows], float)
    ys = np.array([r["sum_abs_F"] for r in rows], float)
    if len(rows) >= 3 and np.all(ys > 0):
        fits["sum_abs_F_alpha"], _ = fit_power_law(xs, ys)
    ys2 = np.array([r["abs_signed_F"] for r in rows], float)
    if len(rows) >= 3 and np.all(ys2 > 0):
        fits["abs_signed_F_alpha"], _ = fit_power_law(xs, ys2)
    print(f"FITS Σ‖F‖~n^α: {fits}", flush=True)

    # verdict G2
    for r in rows:
        flag = "o(n)-OK" if r["sum_abs_F_over_n"] < 1 else "≳n BAD"
        print(
            f"  G2 n={r['n']}: Σ‖F‖/n={r['sum_abs_F_over_n']:.4f} → {flag}",
            flush=True,
        )

    out = Path(__file__).resolve().parent / "exp6_b1prime_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
