# -*- coding: utf-8 -*-
"""Exp6c — Farey endpoint-pair density vs q (狂想: q≤100+ 扫描).

Raw wide arcs may share endpoints only in degenerate cases (物理派: 标准弧
零共享端点). We measure:
  - exact shared-endpoint count among arcs with q ≤ Q
  - near-shared (|Δ| < tol) count
  - fraction of arcs that participate in any pair
  - as Q grows: does pair fraction ↑ (对消猜想活) or stay sparse (换分母增长估计)?
"""
from __future__ import annotations

import json
import math
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import b2cut, hcut  # noqa: E402


def arcs_upto(n: int, max_q: int):
    B, H = b2cut(n), hcut(n)
    out = []
    for q in range(1, min(B, max_q) + 1):
        eta = H / (q * n)
        for a in range(1, q + 1):
            if math.gcd(a, q) != 1:
                continue
            c = a / q
            al = max(0.0, c - eta)
            be = min(1.0, c + eta)
            if be > al:
                out.append((q, a, al, be))
    return out


def pair_stats(arcs, tol: float):
    # index endpoints
    ep = defaultdict(list)
    for i, (q, a, al, be) in enumerate(arcs):
        ep[round(al, 12)].append((i, "L"))
        ep[round(be, 12)].append((i, "R"))
    exact_pairs = 0
    arcs_in_pair = set()
    shared_eps = 0
    for e, lst in ep.items():
        if len(lst) >= 2:
            shared_eps += 1
            # number of unordered pairs among lst
            m = len(lst)
            exact_pairs += m * (m - 1) // 2
            for i, _s in lst:
                arcs_in_pair.add(i)

    # near-shared with tol (scan sorted endpoints)
    ends = []
    for i, (q, a, al, be) in enumerate(arcs):
        ends.append((al, i, "L"))
        ends.append((be, i, "R"))
    ends.sort()
    near_pairs = 0
    near_arcs = set()
    for j in range(len(ends) - 1):
        if ends[j + 1][0] - ends[j][0] <= tol and ends[j][1] != ends[j + 1][1]:
            near_pairs += 1
            near_arcs.add(ends[j][1])
            near_arcs.add(ends[j + 1][1])

    n = len(arcs)
    return {
        "n_arcs": n,
        "shared_exact_eps": shared_eps,
        "exact_pairs": exact_pairs,
        "frac_arcs_in_exact_pair": len(arcs_in_pair) / n if n else 0.0,
        "near_pairs_tol": near_pairs,
        "frac_arcs_in_near_pair": len(near_arcs) / n if n else 0.0,
        "tol": tol,
    }


def main():
    ns = [10**6, 10**8, 10**9]
    Qs = [16, 32, 64, 100, 128]
    # eta can be large for small n → arcs overlap heavily (few comps, many shared ends)
    # for large n arcs are tiny → almost no shared ends
    tols = [0.0, 1e-12, 1e-9]

    rows = []
    print("=== Exp6c Farey endpoint pair density vs Q ===", flush=True)
    for n in ns:
        for Q in Qs:
            arcs = arcs_upto(n, Q)
            rec = {"n": n, "Q": Q}
            for tol in tols:
                st = pair_stats(arcs, tol)
                key = f"tol{tol:g}"
                rec[key] = st
            rows.append(rec)
            s0 = rec["tol0"]
            s12 = rec["tol1e-12"]
            print(
                f"n={n:.0e} Q={Q:3d} arcs={s0['n_arcs']:4d}  "
                f"exact_pairs={s0['exact_pairs']:3d} "
                f"frac={s0['frac_arcs_in_exact_pair']:.3f}  "
                f"near@1e-12 pairs={s12['near_pairs_tol']:4d} "
                f"frac={s12['frac_arcs_in_near_pair']:.3f}",
                flush=True,
            )

    # trend of frac vs Q at each n
    print("\n=== frac_arcs_in_near_pair vs Q (tol=1e-12) ===", flush=True)
    for n in ns:
        pts = [r for r in rows if r["n"] == n]
        fr = [r["tol1e-12"]["frac_arcs_in_near_pair"] for r in pts]
        qs = [r["Q"] for r in pts]
        print(f"n={n:.0e}: " + " ".join(f"Q{q}:{f:.3f}" for q, f in zip(qs, fr)), flush=True)
        if len(pts) >= 3:
            xs = np.array(qs, float)
            ys = np.array(fr, float)
            # linear trend in Q
            coef = np.polyfit(xs, ys, 1)
            print(f"  linear slope vs Q = {coef[0]:.6f}  "
                  f"({'↑ grows' if coef[0] > 1e-4 else 'flat/sparse → 换分母增长估计'})",
                  flush=True)

    out = Path(__file__).resolve().parent / "exp6c_farey_results.json"
    out.write_text(json.dumps({"rows": rows}, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)


if __name__ == "__main__":
    main()
