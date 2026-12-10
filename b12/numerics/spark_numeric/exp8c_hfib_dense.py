# -*- coding: utf-8 -*-
"""Exp8c: dense hfib scan — characterize worst_fiber growth, test 0.45/0.50."""
from __future__ import annotations

import json
import math
from pathlib import Path

from sympy import mobius


def mdiag(n: int) -> int:
    return int(math.floor(n ** (1.0 / 10.0)))


def scan_n(n: int) -> dict | None:
    M = mdiag(n)
    if M < 1:
        return None
    hmax = n // M
    if hmax < 1:
        return None
    worst = 0
    worst_info = None
    total = 0
    cache: dict[int, int] = {}
    nz = 0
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
            if cnt:
                nz += 1
                total += s
                if abs(s) > worst:
                    worst = abs(s)
                    worst_info = (u, v, s, cnt)
    return {
        "n": n, "M": M, "hmax": hmax, "nz": nz,
        "worst": worst, "worst_f": worst_info,
        "total": abs(total),
        "v45": worst > n ** 0.45,
        "v50": worst > n ** 0.50,
        "t45": n ** 0.45, "t50": n ** 0.50,
    }


def main():
    ns = list(range(1024, 40000, 997)) + list(range(40000, 200001, 8000))
    # dedup sort
    ns = sorted(set(int(x) for x in ns if x >= 1024))
    results = []
    for n in ns:
        r = scan_n(n)
        if r is None:
            continue
        results.append(r)
        mark = ""
        if r["v50"]:
            mark = " V50"
        elif r["v45"]:
            mark = " v45"
        print(f"n={r['n']:>7} M={r['M']} worst={r['worst']:>5} "
              f"t45={r['t45']:.0f} t50={r['t50']:.0f} tot={r['total']:>5}{mark}",
              flush=True)
    out = Path(__file__).with_name("exp8c_hfib_dense.json")
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    v45 = [r for r in results if r["v45"]]
    v50 = [r for r in results if r["v50"]]
    print(f"\nscanned={len(results)} v45={len(v45)} v50={len(v50)}")
    if v50:
        print("V50:", [(r["n"], r["worst"], r["worst_f"]) for r in v50])
    if v45:
        print("V45:", [(r["n"], r["worst"]) for r in v45[:15]])


if __name__ == "__main__":
    main()
