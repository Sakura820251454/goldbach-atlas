# -*- coding: utf-8 -*-
"""Exp8b: hfib scan with on-the-fly sympy mobius (larger n, no huge sieve)."""
from __future__ import annotations

import json
import math
from pathlib import Path

from sympy import mobius


def mdiag(n: int) -> int:
    return int(math.floor(n ** (1.0 / 10.0)))


def scan_n(n: int) -> dict:
    M = mdiag(n)
    if M < 1:
        return {"n": n, "skipped": True}
    hmax = n // M
    if hmax < 1:
        return {"n": n, "skipped": True}
    fibers = []
    total_sum = 0
    cache: dict[int, int] = {}
    for u in range(1, M + 1):
        for v in range(1, M + 1):
            s = 0
            cnt = 0
            for h in range(1, hmax + 1):
                num = n - u * h
                if num <= 0:
                    break
                if num % v != 0:
                    continue
                hp = num // v
                if hp < 1 or hp > hmax:
                    continue
                idx = u * v + h * hp
                if idx <= 0:
                    continue
                if idx not in cache:
                    cache[idx] = int(mobius(idx))
                s += cache[idx]
                cnt += 1
            if cnt > 0:
                fibers.append((u, v, s, cnt))
                total_sum += s
    thr = n ** 0.35
    worst = max((abs(s) for _, _, s, _ in fibers), default=0)
    worst_info = max(fibers, key=lambda t: abs(t[2]), default=None)
    return {
        "n": n, "M": M, "hmax": hmax,
        "n_fibers_nonzero": len(fibers),
        "total_sum": total_sum, "abs_total": abs(total_sum),
        "thr_fiber": thr, "worst_fiber_abs": worst, "worst_fiber": worst_info,
        "hfib_violated": worst > thr,
        "thr_total": n ** 0.55,
        "total_violated": abs(total_sum) > n ** 0.55,
        "n_idx_cached": len(cache),
    }


def main():
    ns = [1024, 2048, 4096, 8192, 12000, 16384, 20000, 32768, 50000, 65536, 100000]
    results = []
    for n in ns:
        print(f"scan n={n} M={mdiag(n)} ...", flush=True)
        r = scan_n(n)
        results.append(r)
        if r.get("skipped"):
            print("  skipped", flush=True)
            continue
        flag = " **HFIB_VIOLATED**" if r.get("hfib_violated") else ""
        flag2 = " **TOTAL_VIOLATED**" if r.get("total_violated") else ""
        print(f"  nz={r['n_fibers_nonzero']} worst={r['worst_fiber_abs']} "
              f"thr={r['thr_fiber']:.2f} total={r['abs_total']} "
              f"thrT={r['thr_total']:.2f}{flag}{flag2}", flush=True)
    out = Path(__file__).with_name("exp8b_hfib_results.json")
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    viols = [r for r in results if r.get("hfib_violated")]
    tviols = [r for r in results if r.get("total_violated")]
    print("\n=== SUMMARY ===")
    print(f"scanned={sum(1 for r in results if not r.get('skipped'))}")
    print(f"hfib_violations={len(viols)} total_violations={len(tviols)}")
    for r in viols:
        print(f"  HFIB n={r['n']} worst={r['worst_fiber']} |S|={r['worst_fiber_abs']} > {r['thr_fiber']:.2f}")
    for r in tviols:
        print(f"  TOTAL n={r['n']} |Σ|={r['abs_total']} > {r['thr_total']:.2f}")


if __name__ == "__main__":
    main()
