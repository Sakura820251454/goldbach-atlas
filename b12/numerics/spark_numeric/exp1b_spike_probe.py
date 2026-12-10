# -*- coding: utf-8 -*-
"""Exp1b: anomaly-① recheck — wide acceptance rate & t-distribution near n=32000.

Hypothesis ①a (artifact): B2cut jumps across integers near 32k change wide
geometry; accepted t's skew → Riemann mean proxy spikes.
Hypothesis ①b (true resonance): spike stable across seeds, tracks some
frequency-lock statistic; acceptance rate smooth.

For each n in grid: measure
  - B2cut, Hcut, bigStep (for reference)
  - wide acceptance rate under uniform t (rejection sampling)
  - stats of accepted deep-arc t (mean, std, histogram coarse)
  - toy |mean| of integrand under FIXED seed & FIXED sample count
  - optional: same under several seeds (stability of |mean|/n)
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
    hcut,
    is_wide,
    mobius_sieve,
    phase,
    sample_deep_arcs,
    ucut,
    wave_sum,
    big_step,
)


def wide_accept_rate(n: int, n_try: int, rng: np.random.Generator, max_q: int) -> float:
    """Fraction of uniform t NOT in wide(n,B2,H) with q-probe cap."""
    B, H = b2cut(n), hcut(n)
    acc = 0
    for _ in range(n_try):
        t = float(rng.random())
        if not is_wide(t, n, B, H, max_q=max_q):
            acc += 1
    return acc / n_try


def long_atoms(n: int, lo: int, hi: int, S: int, mu: np.ndarray, cap: int = 4000):
    M = big_step(n)
    U = ucut(n)
    items = []
    for a in range(lo + 1, hi + 1):
        if a >= len(mu):
            break
        for s in range(1, S + 1):
            step = a * s
            if step <= M:
                continue
            if s >= len(mu):
                break
            r = n // step
            l = U // s
            if r <= l:
                continue
            w = float(mu[a]) * float(mu[s])
            if w == 0.0:
                continue
            items.append((a, s, step, l, r, w))
    if len(items) > cap:
        rng = np.random.default_rng(999 + n)
        idx = rng.choice(len(items), size=cap, replace=False)
        items = [items[i] for i in idx]
    return items


def band_wave(items, t: float) -> complex:
    acc = 0j
    for (_a, _s, step, l, r, w) in items:
        acc += w * wave_sum(step, l, r, t)
    return acc


def toy_absmean(n: int, n_t: int, seed: int, max_q: int) -> dict:
    rng = np.random.default_rng(seed + n)
    U, B1, B2, H = ucut(n), b1cut(n), b2cut(n), hcut(n)
    S = min(n, 64)
    mu = mobius_sieve(max(n, 4))
    left = long_atoms(n, U, B1, S, mu)
    right = long_atoms(n, B1, B2, S, mu)
    if not left or not right:
        return {"empty": True}
    ts = sample_deep_arcs(n, n_t, rng, B=B2, H=H, max_q_probe=max_q)
    # also track how many raw tries were needed — approximate via len ratio not available;
    # recompute accept rate with same rng state is messy; use separate measure
    vals = np.empty(len(ts), dtype=np.complex128)
    for i, t in enumerate(ts):
        vals[i] = band_wave(left, float(t)) * band_wave(right, float(t)) * phase(-n * t)
    mean_c = complex(np.mean(vals))
    return {
        "empty": False,
        "abs_mean": abs(mean_c),
        "abs_mean_over_n": abs(mean_c) / n,
        "rms": float(np.sqrt(np.mean(np.abs(vals) ** 2))),
        "t_mean": float(np.mean(ts)),
        "t_std": float(np.std(ts)),
        "t_min": float(np.min(ts)),
        "t_max": float(np.max(ts)),
        "n_left": len(left),
        "n_right": len(right),
        "B2": B2,
        "H": H,
        "bigStep": big_step(n),
    }


def main() -> None:
    # dense grid around 32k
    ns = list(range(24000, 40001, 1000))  # 17 points
    # also exact neighbors of 32000
    ns += [31500, 31900, 32000, 32100, 32500]
    ns = sorted(set(ns))

    n_try = 2000  # for accept rate
    n_t = 24
    max_q_probe = 48  # same as exp1 default (min(B2,48) at exp1 was min(B2,48); B2~31-34 so full)

    rows = []
    print("n | B2 | accept_rate | |mean|/n (seed7) | |mean|/n (seed99) | t_std | nL | nR", flush=True)
    for n in ns:
        rng = np.random.default_rng(4242 + n)
        B2 = b2cut(n)
        mq = min(B2, max_q_probe)
        acc = wide_accept_rate(n, n_try, rng, max_q=mq)
        r1 = toy_absmean(n, n_t, seed=7, max_q=mq)
        r2 = toy_absmean(n, n_t, seed=99, max_q=mq)
        if r1.get("empty"):
            print(f"{n}: empty", flush=True)
            continue
        row = {
            "n": n,
            "B2": B2,
            "H": hcut(n),
            "bigStep": big_step(n),
            "accept_rate": acc,
            "abs_mean_over_n_seed7": r1["abs_mean_over_n"],
            "abs_mean_over_n_seed99": r2["abs_mean_over_n"],
            "abs_mean_seed7": r1["abs_mean"],
            "t_std": r1["t_std"],
            "t_mean": r1["t_mean"],
            "n_left": r1["n_left"],
            "n_right": r1["n_right"],
            "max_q": mq,
        }
        # seed stability ratio
        a, b = r1["abs_mean_over_n"], r2["abs_mean_over_n"]
        row["seed_ratio"] = (max(a, b) / min(a, b)) if min(a, b) > 0 else float("inf")
        rows.append(row)
        print(
            f"{n:6d} | {B2:3d} | {acc:.4f} | {a:.4e} | {b:.4e} | "
            f"ratio={row['seed_ratio']:.2f} | {r1['t_std']:.3f} | "
            f"{r1['n_left']:4d} | {r1['n_right']:4d}",
            flush=True,
        )

    # B2 jump points: where B2(n) changes
    print("\nB2cut jumps in grid:", flush=True)
    prev_b2 = None
    for n in ns:
        b2 = b2cut(n)
        if prev_b2 is not None and b2 != prev_b2:
            print(f"  B2: {prev_b2} -> {b2} at n={n}", flush=True)
        prev_b2 = b2

    # accept-rate vs |mean| correlation
    if len(rows) >= 5:
        accs = np.array([r["accept_rate"] for r in rows])
        spikes = np.array([r["abs_mean_over_n_seed7"] for r in rows])
        # Pearson
        if accs.std() > 0 and spikes.std() > 0:
            corr = float(np.corrcoef(accs, spikes)[0, 1])
        else:
            corr = float("nan")
        print(f"\ncorr(accept_rate, |mean|/n) = {corr:.4f}", flush=True)

        # spike detection: |mean|/n > 3 * median
        med = float(np.median(spikes))
        print(f"median |mean|/n = {med:.4e}", flush=True)
        for r in rows:
            if r["abs_mean_over_n_seed7"] > 3 * med:
                print(
                    f"  SPIKE n={r['n']}: |mean|/n={r['abs_mean_over_n_seed7']:.4e} "
                    f"seed99={r['abs_mean_over_n_seed99']:.4e} "
                    f"acc={r['accept_rate']:.4f} B2={r['B2']}",
                    flush=True,
                )

    out = Path(__file__).resolve().parent / "exp1b_spike_results.json"
    out.write_text(json.dumps({"rows": rows}, indent=2), encoding="utf-8")
    print(f"wrote {out}", flush=True)

    # verdict heuristics
    print("\n=== verdict heuristic ===", flush=True)
    # if accept rate jumps at same n as spike → artifact candidate
    # if spike stable across seeds (ratio ~1) and accept smooth → resonance candidate
    for r in rows:
        if r["abs_mean_over_n_seed7"] > 3 * float(np.median([x["abs_mean_over_n_seed7"] for x in rows])):
            stable = r["seed_ratio"] < 2.0
            print(
                f"n={r['n']}: spike; seed_stable={stable} "
                f"(ratio={r['seed_ratio']:.2f}); "
                f"{'RESONANCE-like' if stable else 'ARTIFACT-like'}",
                flush=True,
            )


if __name__ == "__main__":
    main()
