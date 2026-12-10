# -*- coding: utf-8 -*-
"""Exp1: toy longLongPair scaling vs n.

Mirrors B12BilateralShortStep.longLongPair structure with:
  - true Möbius on (a,s)
  - long atoms: step = a*s > bigStep(n)
  - band waves: geometric phase sums (Lean wave), NOT smooth envelope
    (envelope-only variant reported side-by-side via amp_model='rms')
  - deep arcs: rejection sample outside wide(n,B2,H) with q-probe cap
  - integrand: W_L(t) * W_R(t) * e(-n t); report |mean| and RMS of integrand
    (proxy for |∫| via trapezoid/Riemann on deep-arc sample)

Questions: does |longLong| decay like n^{0.5} (√-type) or slower?
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import (  # noqa: E402
    big_step,
    b1cut,
    b2cut,
    fit_power_law,
    g_theory,
    hcut,
    mobius_sieve,
    phase,
    sample_deep_arcs,
    ucut,
    wave_sum,
)


def long_atoms(n: int, lo: int, hi: int, S: int, mu: np.ndarray, cap: int = 4000):
    """Approximate longAtoms: items (a,s) with lo<a≤hi, 1≤s≤S, step=a*s>bigStep,
    fibre lower=Ucut/s upper=n/(a*s); one representative wave per (a,s).

    Subsample if too many (spark budget).
    """
    M = big_step(n)
    U = ucut(n)
    items = []
    for a in range(lo + 1, hi + 1):
        if a > len(mu) - 1:
            break
        for s in range(1, S + 1):
            step = a * s
            if step <= M:
                continue
            if s > len(mu) - 1:
                break
            r = n // step
            l = U // s
            if r <= l:
                continue
            # logWeight proxy: mu(a)*mu(s) (drop suffix logs — structure only)
            w = float(mu[a]) * float(mu[s])
            if w == 0.0:
                continue
            items.append((a, s, step, l, r, w))
    if len(items) > cap:
        rng = np.random.default_rng(12345 + n)
        idx = rng.choice(len(items), size=cap, replace=False)
        items = [items[i] for i in idx]
    return items


def band_wave(items, t: float) -> complex:
    """Σ_i w_i * wave(step_i, l_i, r_i, t)."""
    acc = 0j
    for (_a, _s, step, l, r, w) in items:
        if w == 0.0:
            continue
        acc += w * wave_sum(step, l, r, t)
    return acc


def rms_envelope_band(items, t: float, rng: np.random.Generator) -> complex:
    """RMS random-phase model: each wave ~ amplitude with random phase.
    amplitude ≈ min(len, 1/‖step·t‖) heuristic — only for comparison.
    """
    acc = 0.0 + 0.0j
    for (_a, _s, step, l, r, w) in items:
        length = r - l
        x = (step * t) % 1.0
        dist = min(x, 1.0 - x)
        amp = min(float(length), 1.0 / max(dist, 1e-12)) if dist > 0 else float(length)
        # cap amp at length (triangle inequality)
        amp = min(amp, float(length))
        ph = rng.random() * 2 * np.pi
        acc += w * amp * np.exp(1j * ph)
    return acc


def run_one_n(n: int, n_t: int, seed: int, amp_model: str) -> dict:
    rng = np.random.default_rng(seed + n)
    U, B1, B2, H, M = ucut(n), b1cut(n), b2cut(n), hcut(n), big_step(n)
    # S = n in Lean; for toy keep S = min(n, 64) to bound fibre width
    S = min(n, 64)
    mu = mobius_sieve(max(n, 4))

    left = long_atoms(n, U, B1, S, mu)
    right = long_atoms(n, B1, B2, S, mu)
    if not left or not right:
        return {"n": n, "empty": True, "bigStep": M}

    ts = sample_deep_arcs(n, n_t, rng, B=B2, H=H, max_q_probe=min(B2, 48))
    vals = np.empty(len(ts), dtype=np.complex128)
    for i, t in enumerate(ts):
        if amp_model == "wave":
            wl = band_wave(left, float(t))
            wr = band_wave(right, float(t))
        else:
            wl = rms_envelope_band(left, float(t), rng)
            wr = rms_envelope_band(right, float(t), rng)
        vals[i] = wl * wr * phase(-n * t)

    # Riemann mean over deep-arc samples ≈ (measure of D) * average integrand
    # measure D ≈ 1 - measure(wide); approximate measure(wide) by rejection rate
    # We only stored accepted t's — use empirical mean of integrand as shape.
    mean_c = complex(np.mean(vals))
    rms = float(np.sqrt(np.mean(np.abs(vals) ** 2)))
    # crude integral proxy: mean * 1 (if D has Θ(1) measure for these params)
    abs_mean = abs(mean_c)
    return {
        "n": n,
        "empty": False,
        "bigStep": M,
        "n_left": len(left),
        "n_right": len(right),
        "n_t": len(ts),
        "amp_model": amp_model,
        "abs_mean": abs_mean,
        "rms": rms,
        "abs_mean_over_n": abs_mean / n,
        "rms_over_n": rms / n,
        # naive corner-cost style: max |w| * #left * #right * max_wave_cap
        # (for reference only)
        "theory": g_theory(n),
    }


def main() -> None:
    # keep small: full wave model is O(#atoms * length * #t)
    ns_wave = [2_000, 8_000, 32_000, 128_000]
    ns_rms = [2_000, 8_000, 32_000, 128_000, 512_000, 2_000_000]
    n_t_wave = 24
    n_t_rms = 64

    results = {"wave": [], "rms": [], "fits": {}}

    print("=== Exp1a: exact phase-sum waves (small n) ===", flush=True)
    for n in ns_wave:
        r = run_one_n(n, n_t_wave, seed=7, amp_model="wave")
        results["wave"].append(r)
        if not r.get("empty"):
            print(
                f"n={n:8d}  bigStep={r['bigStep']:6d}  "
                f"|mean|={r['abs_mean']:.6e}  rms={r['rms']:.6e}  "
                f"|mean|/n={r['abs_mean_over_n']:.3e}",
                flush=True,
            )
        else:
            print(f"n={n}: empty long atoms", flush=True)

    print("=== Exp1b: RMS random-phase envelope (larger n) ===", flush=True)
    for n in ns_rms:
        r = run_one_n(n, n_t_rms, seed=11, amp_model="rms")
        results["rms"].append(r)
        if not r.get("empty"):
            print(
                f"n={n:8d}  bigStep={r['bigStep']:6d}  "
                f"|mean|={r['abs_mean']:.6e}  rms={r['rms']:.6e}  "
                f"rms/n={r['rms_over_n']:.3e}",
                flush=True,
            )
        else:
            print(f"n={n}: empty long atoms", flush=True)

    # power-law fits on non-empty
    for key in ("wave", "rms"):
        pts = [r for r in results[key] if not r.get("empty") and r["rms"] > 0]
        if len(pts) >= 3:
            xs = np.array([r["n"] for r in pts], dtype=float)
            ys = np.array([r["rms"] for r in pts], dtype=float)
            alpha, beta = fit_power_law(xs, ys)
            results["fits"][f"rms_vs_n_{key}"] = {"alpha": alpha, "beta": beta}
            ys2 = np.array([r["abs_mean"] for r in pts], dtype=float)
            if np.all(ys2 > 0):
                a2, b2 = fit_power_law(xs, ys2)
                results["fits"][f"absmean_vs_n_{key}"] = {"alpha": a2, "beta": b2}
            print(f"FIT {key}: rms ~ n^{alpha:.4f}  |mean| ~ n^{a2 if 'a2' in dir() else '?'}", flush=True)

    out = Path(__file__).resolve().parent / "exp1_results.json"
    out.write_text(json.dumps(results, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)

    # summary lines for report
    print("\n--- summary ---")
    for key, fit in results["fits"].items():
        print(f"{key}: {fit}")


if __name__ == "__main__":
    main()
