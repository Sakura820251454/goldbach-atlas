# -*- coding: utf-8 -*-
"""Exp3: how many log factors fit in the n^{0.008} (cost-level ~ n^{0.0078}) slack?

Budget recap (structure B, from #8617 / VISIO arsenal):
  cost = G · |Σ1| · |Σ2|,  G = bigStep ≈ n^{127/256}
  |Σi| ≲ √G · L,  L = (log n)^k (polylog from Dirichlet/GRH machinery)
  cost ≲ G · G^{1/2} L · G^{1/2} L = G² L² = n^{254/256} L² = n^{0.9921875} L²
  need cost ≤ n  ⇒  L² ≤ n^{1 - 254/256} = n^{2/256} = n^{1/128} ≈ n^{0.0078125}

So (log n)^{2k} ≲ n^{0.0078125}  ⇒  k ≲ 0.0078125 · log n / (2 log log n).

Also report per-factor margin vs need n^{0.252}:
  √G = n^{127/512} = n^{0.248046875}
  slack per factor ≈ n^{0.00395} if split evenly — arsenal quotes n^{0.008}
  at cost level. We report both bookkeepings.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

# cost-level slack exponent
COST_SLACK = 1.0 / 128.0  # 0.0078125
# arsenal "margin n^0.008" (rounded)
ARSENAL_MARGIN = 0.008
# per-factor need exponent in structure-B reading of arsenal
NEED_FACTOR = 0.252
SQRT_G_EXP = 127.0 / 512.0  # 0.248046875


def max_k(n: float, slack_exp: float, powers_of_L: int = 2) -> float:
    """Max k with (log n)^{powers_of_L * k} ≤ n^{slack_exp}."""
    # L^{p} ≤ n^s  with L = (log n)^k  =>  p k log log n ≤ s log n
    ln = math.log(n)
    lln = math.log(ln)
    if lln <= 0:
        return float("inf")
    return slack_exp * ln / (powers_of_L * lln)


def main() -> None:
    ns = [10**6, 10**9, 10**12, 10**18, 10**30, 10**60, 10**100, 10**200]
    rows = []
    print("n | log n | k_max (L^2≤n^{1/128}) | k_max (L≤n^{0.008}) | k_max (L≤n^{0.004} per-factor)")
    for n in ns:
        ln = math.log(n)
        # cost-level: L^2 ≤ n^{1/128}, L=(log n)^k ⇒ k ≤ (1/128) log n / (2 log log n)
        k_cost2 = max_k(n, COST_SLACK, powers_of_L=2)
        # arsenal margin as single polylog budget: L ≤ n^{0.008}
        k_arm = max_k(n, ARSENAL_MARGIN, powers_of_L=1)
        # split per-factor: each L ≤ n^{0.008/2}≈ n^{0.004} if margin shared
        k_per = max_k(n, ARSENAL_MARGIN / 2.0, powers_of_L=1)
        # exact half-gap between need 0.252 and sqrtG
        half_gap = NEED_FACTOR - SQRT_G_EXP  # ~0.003953
        k_half = max_k(n, half_gap, powers_of_L=1)

        # also: for typical analytic-number-theory k = 1..12, does it fit?
        fits = {}
        for k in (1, 2, 3, 4, 6, 8, 10, 12, 16, 20):
            fits[k] = {
                "L2": (ln ** (2 * k)) <= (n ** COST_SLACK + 1e-300) or ln ** (2 * k) <= math.exp(COST_SLACK * ln),
                "L_le_n008": ln ** k <= math.exp(ARSENAL_MARGIN * ln),
            }
        # safer float: compare logs
        for k in fits:
            fits[k]["L2"] = (2 * k * math.log(ln)) <= COST_SLACK * ln
            fits[k]["L_le_n008"] = (k * math.log(ln)) <= ARSENAL_MARGIN * ln
            fits[k]["L_le_halfgap"] = (k * math.log(ln)) <= half_gap * ln

        row = {
            "n_exp": int(round(math.log10(n))),
            "log_n": ln,
            "k_max_cost_L2": k_cost2,
            "k_max_arsenal_L": k_arm,
            "k_max_per_factor_half008": k_per,
            "k_max_half_gap_0.00395": k_half,
            "half_gap": half_gap,
            "fits_log": {str(k): v for k, v in fits.items()},
        }
        rows.append(row)
        print(
            f"1e{row['n_exp']:3d} | {ln:7.2f} | k≤{k_cost2:6.2f} | "
            f"k≤{k_arm:6.2f} | k≤{k_half:6.2f} | "
            f"k=8 fits cost? {fits[8]['L2']}  k=12? {fits[12]['L2']}",
            flush=True,
        )

    # margin sensitivity: if we demand (log n)^{2k} ≤ n^{0.008} exactly (arsenal rounded)
    print("\n=== if slack were n^{0.008} at cost level (L^2) ===")
    for n in ns:
        ln = math.log(n)
        k = ARSENAL_MARGIN * ln / (2 * math.log(ln))
        print(f"1e{int(round(math.log10(n))):3d}: k_max={k:.3f}", flush=True)

    out = Path(__file__).resolve().parent / "exp3_results.json"
    out.write_text(json.dumps({"rows": rows}, indent=2), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
