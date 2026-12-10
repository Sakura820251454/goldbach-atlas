# -*- coding: utf-8 -*-
"""Exp5 (priority: 审计 > ⑧分层 > β_q): fast focused checks.

C. L² shape audit:
   - (Σw²)/(Σ|w|)² and √(Σw1² Σw2²)/n  (CS bound scale)
   - full-period Fourier coeff at n vs deep-arc |mean|
   - where is the "fraud" in cheap Parseval: deep-arc indicator? collisions?

⑧ Layered fit: RMS on wide-accepted t vs deep-accepted t separately,
   fit α for each layer over available n (large-n where both nonempty).

β_q: mass by covering denominator (light version).
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import (  # noqa: E402
    b1cut,
    b2cut,
    big_step,
    fit_power_law,
    hcut,
    is_wide,
    mobius_sieve,
    phase,
    ucut,
    wave_sum,
)


def make_long(n, lo, hi, S, mu, cap=2000):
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
        rng = np.random.default_rng(17 + n + lo)
        items = [items[i] for i in rng.choice(len(items), cap, replace=False)]
    return items


def wstats(items):
    ws = np.array([abs(it[5]) for it in items], float) if items else np.array([0.0])
    s1, s2 = float(ws.sum()), float((ws ** 2).sum())
    return {
        "N": len(items),
        "sum_abs": s1,
        "sum_sq": s2,
        "ratio_sq_abs2": s2 / s1**2 if s1 > 0 else float("nan"),
        "n_eff": s1**2 / s2 if s2 > 0 else float("nan"),
        "cs_one_side": math.sqrt(s2),
    }


def full_coeff(left, right, n, h_cap=15, max_right=3_000_000):
    from collections import defaultdict

    R = defaultdict(complex)
    terms = 0
    for _a, _s, step, l, r, w in right:
        for k in range(l + 1, min(r, l + h_cap) + 1):
            R[step * k] += w
            terms += 1
            if terms >= max_right:
                break
        if terms >= max_right:
            break
    acc = 0j
    for _a, _s, step, l, r, w in left:
        for h in range(l + 1, min(r, l + h_cap) + 1):
            need = n - step * h
            if need in R:
                acc += w * R[need]
    return acc


def sample_layer(n, left, right, n_t, rng, want_deep: bool, max_q=48):
    B, H = b2cut(n), hcut(n)
    ts = []
    tries = 0
    limit = n_t * (60 if want_deep else 5)
    while len(ts) < n_t and tries < limit:
        tries += 1
        t = float(rng.random())
        wide = is_wide(t, n, B, H, max_q=min(B, max_q))
        if want_deep and not wide:
            ts.append(t)
        if (not want_deep) and wide:
            ts.append(t)
    if not ts:
        return None
    vals = []
    for t in ts:
        wl = sum(w * wave_sum(step, l, r, t) for _a, _s, step, l, r, w in left)
        wr = sum(w * wave_sum(step, l, r, t) for _a, _s, step, l, r, w in right)
        vals.append(abs(wl * wr * phase(-n * t)))
    vals = np.asarray(vals, float)
    return {
        "n_t": len(ts),
        "tries": tries,
        "accept": len(ts) / tries,
        "rms": float(np.sqrt(np.mean(vals**2))),
        "mean_abs": float(np.mean(vals)),
        "mean_abs_over_n": float(np.mean(vals)) / n,
        "rms_over_n": float(np.sqrt(np.mean(vals**2))) / n,
    }


def main():
    rng = np.random.default_rng(20261210)
    # Prefer n with D nonempty (~≥3e8). Also a few mid n for empty-D control.
    ns = [10**9, 2 * 10**9, 5 * 10**9, 10**10]
    rows = []
    print("=== Exp5 audit | layer | beta ===", flush=True)
    for n in ns:
        U, B1, B2 = ucut(n), b1cut(n), b2cut(n)
        M = big_step(n)
        S = int(min(n, max(4096, 4 * (M // max(B1, 1) + 1))))
        S = min(S, 20000)
        need = min(max(B2, S) + 10, 2_000_000)
        mu = mobius_sieve(need)
        left = make_long(n, U, B1, S, mu)
        right = make_long(n, B1, B2, S, mu)

        wl, wr = wstats(left), wstats(right)
        cs = math.sqrt(max(wl["sum_sq"], 0) * max(wr["sum_sq"], 0))
        coeff = full_coeff(left, right, n)

        deep = sample_layer(n, left, right, 16, rng, want_deep=True)
        wide = sample_layer(n, left, right, 16, rng, want_deep=False)

        # β_q light: among 60 random t, label by first covering q, track |integrand|
        H = hcut(n)
        beta = {}
        deep_mass = deep_w = 0.0
        deep_n = wide_n = 0
        for _ in range(60):
            t = float(rng.random())
            hit = None
            for q in range(max(2, B2 // 3), B2 + 1):
                width = H / (q * n)
                a = int(round(t * q))
                for da in (-1, 0, 1):
                    aa = a + da
                    if 1 <= aa <= q and math.gcd(aa, q) == 1 and abs(t - aa / q) <= width:
                        hit = q
                        break
                if hit:
                    break
            # subsampled integrand (do not shadow wl/wr weight-stat dicts)
            wL = sum(
                w * wave_sum(step, l, r, t)
                for _a, _s, step, l, r, w in left[:: max(1, len(left) // 30)]
            )
            wR = sum(
                w * wave_sum(step, l, r, t)
                for _a, _s, step, l, r, w in right[:: max(1, len(right) // 30)]
            )
            val = abs(wL * wR)
            if hit is None:
                deep_n += 1
                deep_mass += val
            else:
                wide_n += 1
                beta.setdefault(hit, [0, 0.0])
                beta[hit][0] += 1
                beta[hit][1] += val

        row = {
            "n": n,
            "bigStep": M,
            "H_over_n": H / n,
            "nL": wl["N"],
            "nR": wr["N"],
            "ratio_sq_L": wl["ratio_sq_abs2"],
            "ratio_sq_R": wr["ratio_sq_abs2"],
            "n_eff_L": wl["n_eff"],
            "n_eff_R": wr["n_eff"],
            "cs_bound": cs,
            "cs_over_n": cs / n if n else float("nan"),
            "full_coeff_abs": abs(coeff),
            "full_coeff_over_n": abs(coeff) / n,
            "deep": deep,
            "wide": wide,
            "beta_top": sorted(
                ((q, c, m / c if c else 0, m / 60) for q, (c, m) in beta.items()),
                key=lambda x: -x[3],
            )[:8],
            "deep_light": {"count": deep_n, "mass": deep_mass, "mass_over_60": deep_mass / 60},
            "wide_light": {"count": wide_n},
        }
        rows.append(row)
        print(
            f"n={n:.0e} M={M} nL={wl['N']} nR={wr['N']} "
            f"ratio_sqL={wl['ratio_sq_abs2']:.4f} "
            f"CS/n={row['cs_over_n']:.3e} |coeff|/n={row['full_coeff_over_n']:.3e}",
            flush=True,
        )
        if deep:
            print(
                f"  deep rms/n={deep['rms_over_n']:.3e} mean/n={deep['mean_abs_over_n']:.3e} "
                f"acc={deep['accept']:.4f}",
                flush=True,
            )
        else:
            print("  deep: EMPTY", flush=True)
        if wide:
            print(
                f"  wide rms/n={wide['rms_over_n']:.3e} mean/n={wide['mean_abs_over_n']:.3e} "
                f"acc={wide['accept']:.4f}",
                flush=True,
            )
        else:
            print("  wide: EMPTY", flush=True)

    # fits where possible
    deep_pts = [r for r in rows if r["deep"] and r["deep"]["rms_over_n"] > 0]
    wide_pts = [r for r in rows if r["wide"] and r["wide"]["rms_over_n"] > 0]
    fits = {}
    if len(deep_pts) >= 3:
        xs = np.array([r["n"] for r in deep_pts], float)
        ys = np.array([r["deep"]["rms"] for r in deep_pts], float)
        fits["deep_rms_alpha"], _ = fit_power_law(xs, ys)
    if len(wide_pts) >= 3:
        xs = np.array([r["n"] for r in wide_pts], float)
        ys = np.array([r["wide"]["rms"] for r in wide_pts], float)
        fits["wide_rms_alpha"], _ = fit_power_law(xs, ys)
    print(f"FITS: {fits}", flush=True)

    out = Path(__file__).resolve().parent / "exp5_results.json"
    out.write_text(json.dumps({"rows": rows, "fits": fits}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
