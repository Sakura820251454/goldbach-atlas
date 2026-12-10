# -*- coding: utf-8 -*-
"""Exp2: Möbius exponential-sum cancellation on deep arcs.

Measure |S(G,θ)| = |Σ_{g≤G} μ(g) e(g θ)| for:
  - uniform random θ (full frequency)
  - deep-arc θ (away from a/q, q ≤ Q_probe)

Compare empirical scale vs:
  - √G            (Gaussian / square-root cancellation)
  - G^{3/4} (log G)^{3/4}   (Thm 1.6 Dirichlet-GRH full-frequency bound)

Thm 1.6 (from arsenal note): sup_α |Σ_{n≤x} μ(n)e(nα)| ≪ x^{3/4}(log x)^{3/4}.
Structure B needs per-factor ≲ √G · polylog with only n^{0.008} cost-level slack.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import big_step, fit_power_law, mobius_sieve  # noqa: E402


def deep_theta(rng: np.random.Generator, Q: int, n_probe_den: int = 200) -> float:
    """Sample θ with min_{q≤Q, a} |θ - a/q| > c/(q * n_scale-like).

    For 'deep arc' in circle method, deep means far from all short rationals.
    Use discrepancy: reject if within 1/(q * D) of a/q for q≤Q, D = Q (mild).
    """
    for _ in range(n_probe_den):
        th = float(rng.random())
        ok = True
        for q in range(1, Q + 1):
            width = 1.0 / (q * (Q + 1))  # mild deep condition
            a = int(round(th * q))
            for da in (-1, 0, 1):
                aa = a + da
                if aa < 0 or aa > q:
                    continue
                if abs(th - aa / q) <= width:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return th
    return float(rng.random())


def sample_S(mu: np.ndarray, G: int, thetas: np.ndarray) -> np.ndarray:
    """Vectorized: for each θ, |Σ_{g=1}^G μ(g) e(gθ)|."""
    g = np.arange(1, G + 1, dtype=np.float64)
    m = mu[1 : G + 1].astype(np.float64)
    # phase matrix: thetas[:,None] * g[None,:]
    # chunk to save memory
    out = np.empty(len(thetas), dtype=np.float64)
    chunk = max(1, int(2e6 // max(G, 1)))
    for i0 in range(0, len(thetas), chunk):
        th = thetas[i0 : i0 + chunk][:, None]
        z = np.exp(2j * np.pi * th * g[None, :])
        s = (m[None, :] * z).sum(axis=1)
        out[i0 : i0 + chunk] = np.abs(s)
    return out


def stats_block(vals: np.ndarray, G: int) -> dict:
    rootG = math.sqrt(G)
    lg = math.log(max(G, 3))
    g34 = (G ** 0.75) * (lg ** 0.75)
    return {
        "G": G,
        "n_theta": int(len(vals)),
        "median": float(np.median(vals)),
        "mean": float(np.mean(vals)),
        "p90": float(np.quantile(vals, 0.90)),
        "p99": float(np.quantile(vals, 0.99)),
        "max": float(np.max(vals)),
        "sqrtG": rootG,
        "G34_log34": g34,
        "median_over_sqrtG": float(np.median(vals) / rootG),
        "max_over_sqrtG": float(np.max(vals) / rootG),
        "max_over_G34": float(np.max(vals) / g34),
        "mean_over_sqrtG": float(np.mean(vals) / rootG),
        # fraction of samples above √G and above G^{3/4}log^{3/4}
        "frac_gt_sqrtG": float(np.mean(vals > rootG)),
        "frac_gt_G34": float(np.mean(vals > g34)),
    }


def main() -> None:
    rng = np.random.default_rng(20261209)
    # G values: include bigStep scales for representative n
    # bigStep(n)=Ucut*n^{111/256}; also raw powers
    G_list = [64, 256, 1024, 4096, 16384, 65536, 200000]
    # map a few n → bigStep for context
    ns = [10**6, 10**9, 10**12, 10**16]
    n_to_G = {n: big_step(n) for n in ns}

    n_theta_full = 400
    n_theta_deep = 400
    Q_deep = 40

    results = {"full_freq": [], "deep_arc": [], "n_to_bigStep": n_to_G, "fits": {}}
    mu = mobius_sieve(max(G_list) + 1)

    print("=== Exp2a: full-frequency random θ ===", flush=True)
    for G in G_list:
        thetas = rng.random(n_theta_full)
        vals = sample_S(mu, G, thetas)
        st = stats_block(vals, G)
        results["full_freq"].append(st)
        print(
            f"G={G:7d}  med/√G={st['median_over_sqrtG']:.3f}  "
            f"max/√G={st['max_over_sqrtG']:.3f}  "
            f"max/(G^{{3/4}}log^{{3/4}})={st['max_over_G34']:.3f}  "
            f"p99={st['p99']:.3f}  √G={st['sqrtG']:.3f}",
            flush=True,
        )

    print("=== Exp2b: deep-arc θ (avoid short rationals q≤Q) ===", flush=True)
    for G in G_list:
        thetas = np.array([deep_theta(rng, Q_deep) for _ in range(n_theta_deep)])
        vals = sample_S(mu, G, thetas)
        st = stats_block(vals, G)
        results["deep_arc"].append(st)
        print(
            f"G={G:7d}  med/√G={st['median_over_sqrtG']:.3f}  "
            f"max/√G={st['max_over_sqrtG']:.3f}  "
            f"max/(G^{{3/4}}log^{{3/4}})={st['max_over_G34']:.3f}  "
            f"p99={st['p99']:.3f}",
            flush=True,
        )

    # fit median ~ G^α
    for key in ("full_freq", "deep_arc"):
        pts = results[key]
        xs = np.array([p["G"] for p in pts], dtype=float)
        ys = np.array([p["median"] for p in pts], dtype=float)
        alpha, beta = fit_power_law(xs, ys)
        results["fits"][f"median_vs_G_{key}"] = {"alpha": alpha, "beta": beta}
        ysmax = np.array([p["max"] for p in pts], dtype=float)
        amax, bmax = fit_power_law(xs, ysmax)
        results["fits"][f"max_vs_G_{key}"] = {"alpha": amax, "beta": bmax}
        print(f"FIT {key}: median~G^{alpha:.4f}  max~G^{amax:.4f}", flush=True)

    # structure-B implication table at real bigStep scales
    print("=== structure B at real bigStep(n) ===", flush=True)
    impl = []
    for n, G in n_to_G.items():
        if G < 2:
            continue
        # interpolate median from fit if G beyond list
        med_est = None
        fit = results["fits"].get("median_vs_G_deep_arc")
        if fit:
            med_est = math.exp(fit["beta"] + fit["alpha"] * math.log(G))
        need = n ** 0.252
        sqrtG = math.sqrt(G)
        row = {
            "n": n,
            "bigStep": G,
            "sqrtG": sqrtG,
            "need_per_factor_n0.252": need,
            "margin_sqrtG": need / sqrtG,
            "med_est_deep": med_est,
            "med_est_over_sqrtG": (med_est / sqrtG) if med_est else None,
            "G34_log34": (G ** 0.75) * (math.log(max(G, 3)) ** 0.75),
        }
        impl.append(row)
        print(
            f"n=1e{int(math.log10(n))}  G={G:.0f}  √G={sqrtG:.3f}  "
            f"need={need:.3f}  margin(need/√G)={row['margin_sqrtG']:.4f}  "
            f"med_est/√G={row['med_est_over_sqrtG']}",
            flush=True,
        )
    results["structure_B_implication"] = impl

    out = Path(__file__).resolve().parent / "exp2_results.json"
    out.write_text(json.dumps(results, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
