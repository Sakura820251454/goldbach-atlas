# -*- coding: utf-8 -*-
"""Exp8: hfib_bound counterexample scan (出口④).

hfib_bound claims: ∀n≥1024, ∀u,v ∈ Icc 1 M,
  |Σ_{r ∈ uvFiber n u v} μ(index r)| ≤ n^{0.35}
where M = floor(n^{1/10}), index = u*v + h*h',
u*h + v*h' = n, 1≤h,h'≤n/M.

Scan: for each n, build all fibers, compute |S_uv|, flag if > n^{0.35}.
Also track total |Σ μ| vs n^{0.55}.

Suspect: random-typical |S| ~ n^{0.45} > n^{0.35} ⇒ expect counterexample.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import mobius_sieve  # noqa: E402


def mdiag(n: int) -> int:
    return int(math.floor(n ** (1.0 / 10.0)))


def scan_n(n: int, mu: np.ndarray) -> dict:
    M = mdiag(n)
    if M < 1:
        return {"n": n, "M": M, "skipped": True}
    hmax = n // M
    if hmax < 1:
        return {"n": n, "M": M, "hmax": hmax, "skipped": True}
    max_idx = 0
    fibers = []
    total_sum = 0
    n_fibers_nonzero = 0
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
                if idx >= len(mu):
                    return {"n": n, "M": M, "error": f"idx {idx} >= sieve {len(mu)}"}
                max_idx = max(max_idx, idx)
                s += int(mu[idx])
                cnt += 1
            if cnt > 0:
                n_fibers_nonzero += 1
                fibers.append((u, v, s, cnt))
                total_sum += s
    thr = n ** 0.35
    worst = max((abs(s) for _, _, s, _ in fibers), default=0)
    worst_info = max(fibers, key=lambda t: abs(t[2]), default=None)
    return {
        "n": n,
        "M": M,
        "hmax": hmax,
        "max_idx": max_idx,
        "n_fibers_nonzero": n_fibers_nonzero,
        "total_sum": total_sum,
        "abs_total": abs(total_sum),
        "thr_fiber": thr,
        "worst_fiber_abs": worst,
        "worst_fiber": worst_info,
        "hfib_violated": worst > thr,
        "thr_total": n ** 0.55,
        "total_violated": abs(total_sum) > n ** 0.55,
    }


def main():
    # n grid: geometric, stop when sieve would be too large
    ns = []
    x = 1024
    while x <= 200000:
        ns.append(int(x))
        x = int(x * 2)
    results = []
    for n in ns:
        M = mdiag(n)
        hmax = max(1, n // max(M, 1))
        # max index ≈ M*M + hmax*hmax
        need = M * M + hmax * hmax + 10
        if need > 50_000_000:
            results.append({"n": n, "M": M, "skipped": True, "need": need})
            print(f"n={n} skip need={need}", flush=True)
            continue
        print(f"n={n} M={M} hmax={hmax} sieve={need} ...", flush=True)
        mu = mobius_sieve(need)
        r = scan_n(n, mu)
        results.append(r)
        flag = " **HFIB_VIOLATED**" if r.get("hfib_violated") else ""
        flag2 = " **TOTAL_VIOLATED**" if r.get("total_violated") else ""
        print(f"  fibers_nz={r.get('n_fibers_nonzero')} worst_fiber={r.get('worst_fiber_abs')} "
              f"thr={r.get('thr_fiber'):.1f} total={r.get('abs_total')} "
              f"thr_t={r.get('thr_total'):.1f}{flag}{flag2}", flush=True)
    out = Path(__file__).with_name("exp8_hfib_results.json")
    out.write_text(json.dumps(results, indent=2), encoding="utf-8")
    # summary
    viols = [r for r in results if r.get("hfib_violated")]
    print("\n=== SUMMARY ===")
    print(f"scanned={sum(1 for r in results if not r.get('skipped'))} "
          f"hfib_violations={len(viols)}")
    if viols:
        print("HFIB_BOUND APPEARS FALSE (counterexamples found):")
        for r in viols[:10]:
            print(f"  n={r['n']} fiber={r['worst_fiber']} |S|={r['worst_fiber_abs']} "
                  f"> thr={r['thr_fiber']:.1f}")
    else:
        print("no hfib violation in scanned range (not a proof)")
    out.with_name("exp8_hfib_summary.txt").write_text(
        "\n".join(str(r) for r in results), encoding="utf-8")


if __name__ == "__main__":
    main()
