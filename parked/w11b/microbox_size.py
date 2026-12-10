#!/usr/bin/env python3
"""Estimate Lean source size for W11b-style MicroBox chain on [1e13,1e14].

Models three encodings:
  A) unrolled per DualGuardStep (width 3145728) — expect infeasible
  B) per room-cell (width ~0.94*sqrt(a)) — expect infeasible
  C) sparse MicroBox every K cells + induction skeleton — target under 2 MiB
"""
from __future__ import annotations

import math
import sys

sys.stdout.reconfigure(encoding="utf-8")

BUDGET = 2 * 1024 * 1024  # 2 MiB


def est_steps(lo: int, hi: int, frac: float = 1.0) -> tuple[int, float]:
    n = 0
    a = lo
    total_w = 0
    while a < hi:
        w = max(1, int(frac * 0.94 * math.sqrt(a)))
        a += w
        total_w += w
        n += 1
    return n, total_w / max(n, 1)


def bytes_per_box(digits_a: int, digits_u: int, hex_extra: int = 200) -> int:
    """Rough Lean line size for one MicroBox.make style def."""
    # def pXXXX : PLift (Step a ... b ...) := W11bMicroBox.make 0x<hex> ...
    # plus set_option lines
    set_opt = len("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 2000000 in\n")
    # PLift type with two endpoints + 4 mid naturals + hex payload
    type_part = 40 + 4 * digits_a + 20  # Step type
    make_part = 30 + digits_u + hex_extra
    return set_opt + 40 + type_part + make_part + 10


def main() -> None:
    lo, hi = 10**13, 10**14
    n_room, avg_w = est_steps(lo, hi, 1.0)
    n_dg, avg_wd = est_steps(lo, hi, 1.0)  # same; DualGuard is larger span
    # DualGuardStep width 3145728 (Taska94 stride)
    n_dg = math.ceil((hi - lo) / 3145728)
    print("=== cell counts on [1e13, 1e14] ===")
    print(f"  room cells (w=0.94√a):     {n_room:,}  avg_w={avg_w:.0f}")
    print(f"  DualGuard (w=3145728):     {n_dg:,}")

    dig_a, dig_u = 14, 20  # a~1e13..1e14, u~2^21*a ~ 2e19..2e20
    b_box = bytes_per_box(dig_a, dig_u)
    print(f"\n=== bytes / MicroBox (est) = {b_box} ===")

    print("\n=== encoding A: one box per DualGuard ===")
    sz = n_dg * b_box
    print(f"  total ≈ {sz/1e6:.1f} MB  budget={BUDGET/1e6:.2f} MB  "
          f"{'FAIL' if sz > BUDGET else 'ok'}  over={sz/BUDGET:.0f}x")

    print("\n=== encoding B: one box per room cell ===")
    sz = n_room * b_box
    print(f"  total ≈ {sz/1e6:.1f} MB  over={sz/BUDGET:.0f}x  FAIL")

    print("\n=== encoding C: sparse box every K DualGuards + skeleton ===")
    # skeleton: induction proof ~ 20 KB fixed; pattern tree ~ 300 KB (from W11b)
    fixed = 300_000 + 20_000  # pattern + skeleton lemmas
    for K in [1, 10, 100, 1000, 10_000, 100_000, 1_000_000]:
        n_boxes = math.ceil(n_dg / K)
        sz = fixed + n_boxes * b_box
        mark = "OK" if sz <= BUDGET else f"over {sz/BUDGET:.1f}x"
        print(f"  K={K:>8,}  boxes={n_boxes:>10,}  "
              f"total={sz/1024/1024:7.2f} MiB  {mark}")

    # W11b reference
    print("\n=== W11b reference (accepted) ===")
    print("  file=1.95 MiB  microbox_count=336  "
          "range=[5e10,1e11] width=5e10")
    print("  boxes per 1e10 width =", 336 / 5)
    print("  our width 9e13 → naive scale boxes =", int(336 / 5 * 9))
    print("  naive scaled size MiB =", 1.95 * 9 / 5)


if __name__ == "__main__":
    main()
