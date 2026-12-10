# -*- coding: utf-8 -*-
"""Exp7 — constructor request (i): signed diagonal d(n)/n scaling.

d(n) = Σ_{m1+m2=n} c1(m1) c2(m2)  with c from long-atom frequency amplitudes
(true μ weights). Compare exponent of |d(n)| vs n against physical claim 0.60
and constructor's death threshold α≥1.

Also light (ii) preview: wide arc closed-form half Σ_I F_I / n (shares code idea with exp6).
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


def make_long(n, lo, hi, S, mu, cap=1000):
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
        rng = np.random.default_rng(77 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def signed_d(n, left, right, h_cap=25):
    """d(n)=Σ_{ω+ν=n} α_ω β_ν with full h in fibre up to h_cap."""
    FL = defaultdict(complex)
    FR = defaultdict(complex)
    for _a, _s, step, l, r, w in left:
        for h in range(l + 1, min(r, l + h_cap) + 1):
            FL[step * h] += w
    for _a, _s, step, l, r, w in right:
        for k in range(l + 1, min(r, l + h_cap) + 1):
            FR[step * k] += w
    d = 0j
    for w, al in FL.items():
        be = FR.get(n - w)
        if be is not None:
            d += al * be
    return d, len(FL), len(FR)


def random_d(n, left, right, h_cap=25, trials=40, seed=0):
    """Same kernel with random ± on atom weights → |d| distribution."""
    rng = np.random.default_rng(seed + n)

    def build(items, signs):
        m = defaultdict(complex)
        for idx, (_a, _s, step, l, r, w) in enumerate(items):
            sw = signs[idx] * w
            for h in range(l + 1, min(r, l + h_cap) + 1):
                m[step * h] += sw
        return dict(m)

    sl = rng.choice([-1.0, 1.0], size=len(left))
    sr = rng.choice([-1.0, 1.0], size=len(right))
    # fix atom signs once per trial
    samples = []
    for t in range(trials):
        sl = rng.choice([-1.0, 1.0], size=len(left))
        sr = rng.choice([-1.0, 1.0], size=len(right))
        FL, FR = build(left, sl), build(right, sr)
        d = 0j
        for w, al in FL.items():
            be = FR.get(n - w)
            if be is not None:
                d += al * be
        samples.append(abs(d))
    return float(np.mean(samples)), float(np.std(samples))


def main():
    ns = [2000, 8000, 32000, 128000, 512000, 2_000_000, 10**7, 4 * 10**7]
    rows = []
    print("=== Exp7 signed d(n) ===", flush=True)
    for n in ns:
        U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
        M = big_step(n)
        S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
        S = min(S, 12000)
        need = min(max(B2, S) + 10, 1_500_000)
        mu = mobius_sieve(need)
        left = make_long(n, U, B1, S, mu)
        right = make_long(n, B1, B2, S, mu)
        d, nfl, nfr = signed_d(n, left, right)
        rmu, rsd = random_d(n, left, right, trials=30) if left and right else (0.0, 0.0)
        row = {
            "n": n,
            "bigStep": M,
            "nL": len(left),
            "nR": len(right),
            "abs_d": abs(d),
            "abs_d_over_n": abs(d) / n,
            "rand_mean_abs_d": rmu,
            "rand_sd": rsd,
            "mu_over_rand": abs(d) / rmu if rmu > 0 else float("nan"),
            "n_freq_L": nfl,
            "n_freq_R": nfr,
        }
        rows.append(row)
        print(
            f"n={n:8d} |d|={abs(d):.4e} |d|/n={row['abs_d_over_n']:.4e} "
            f"rand={rmu:.4e} μ/rand={row['mu_over_rand']:.3f} "
            f"nL={len(left)} nR={len(right)}",
            flush=True,
        )

    fits = {}
    xs = np.array([r["n"] for r in rows], float)
    ys = np.array([r["abs_d"] for r in rows], float)
    pos = ys > 0
    if pos.sum() >= 3:
        fits["abs_d_alpha"], _ = fit_power_law(xs[pos], ys[pos])
    ys2 = np.array([r["rand_mean_abs_d"] for r in rows], float)
    pos2 = ys2 > 0
    if pos2.sum() >= 3:
        fits["rand_abs_d_alpha"], _ = fit_power_law(xs[pos2], ys2[pos2])
    print(f"FITS |d|~n^α: {fits}", flush=True)
    if "abs_d_alpha" in fits:
        a = fits["abs_d_alpha"]
        verdict = "DEATH (α≥1)" if a >= 1 else ("borderline" if a >= 0.9 else "alive α<0.9")
        print(f"constructor verdict on (i): α={a:.4f} → {verdict}", flush=True)

    out = Path(__file__).resolve().parent / "exp7_diag_d_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
