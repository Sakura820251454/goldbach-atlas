# -*- coding: utf-8 -*-
"""STEP7-B3 移位谱探针：把 E_off 按指标差 D = m' − m 分组，
G(D) = Σ_{纤维} Σ_{h: I(h')+... } μ(m)μ(m+D)。

问题形态（front-3 第二证路）：
  E_off = Σ_D G(D)。
  若对"典型" D 有 |G(D)| ≪ #{pairs at D}（即固定移位的 2 点相消可用），
  且质量不集中在少数坏 D 上，则「固定移位相关界 + 对 D 求和」路线可行。
输出：distinct D 数、top-|G(D)|、集中度、每 D 相消比。
"""
import json
import sys
import os
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core_enum import Mdiag, MuProvider


def shift_profile(n, muprov):
    M = Mdiag(n)
    hmax = n // M
    # 纤维内配对（跨纤维对不属于 E_off）
    D_chunks = []
    w_chunks = []
    for u in range(1, M + 1):
        for v in range(1, M + 1):
            h = np.arange(1, hmax + 1, dtype=np.int64)
            t = n - u * h
            mask = (t >= v) & (t % v == 0)
            h = h[mask]
            t = t[mask]
            hp = t // v
            mask2 = hp <= hmax
            h = h[mask2]
            hp = hp[mask2]
            if h.size == 0:
                continue
            idx = u * v + h * hp
            mu = muprov.mu_of(idx)
            nz = mu != 0
            idx = idx[nz]
            mu = mu[nz].astype(np.int8)
            Lf = len(idx)
            if Lf < 2:
                continue
            for i in range(Lf):
                j = np.arange(i + 1, Lf)
                D_chunks.append(idx[j] - idx[i])
                w_chunks.append(mu[i] * mu[j])
    D = np.concatenate(D_chunks)
    w = np.concatenate(w_chunks).astype(np.int8)
    del D_chunks, w_chunks
    # 聚合 G(D)：无序对单份 w=μμ'，有序双份 → G=2Σw
    order = np.argsort(D, kind="stable")
    Ds = D[order]
    ws = w[order].astype(np.int64)
    uniq, start = np.unique(Ds, return_index=True)
    sums = np.add.reduceat(ws, start)
    counts = np.diff(np.append(start, len(Ds)))
    G = 2 * sums
    E_off = int(G.sum())
    # 集中度
    absG = np.abs(G)
    topk = 15
    top_idx = np.argsort(-absG)[:topk]
    top = [(int(uniq[i]), int(G[i]), int(counts[i])) for i in top_idx]
    # 相消比：|G(D)| / (2*count(D))
    with np.errstate(divide="ignore", invalid="ignore"):
        ratio = np.where(counts > 0, absG / (2.0 * counts), 0.0)
    # 质量集中：top10 |G| 占 Σ|G| 比例
    total_abs = float(absG.sum())
    top10_share = float(absG[np.argsort(-absG)[:10]].sum() / total_abs) \
        if total_abs else None
    out = dict(
        n=n, L=int(len(D)), n_pairs=int(len(D)), n_distinct_D=int(len(uniq)),
        E_off=E_off,
        sum_absG=total_abs,
        top10_share=top10_share,
        top=top,
        mean_cancel_ratio=float(ratio.mean()),
        median_cancel_ratio=float(np.median(ratio)),
        frac_D_ratio_lt_01=float((ratio < 0.1).mean()),
        frac_D_ratio_lt_03=float((ratio < 0.3).mean()),
    )
    return out


def main():
    ns = [int(x) for x in (sys.argv[1] if len(sys.argv) > 1
                           else "4096,8192").split(",")]
    muprov = MuProvider()
    results = []
    for n in ns:
        r = shift_profile(n, muprov)
        results.append(r)
        print(f"n={n} L={r['L']} pairs={r['n_pairs']} "
              f"distinctD={r['n_distinct_D']} E_off={r['E_off']} "
              f"top10_share={r['top10_share']:.3f} "
              f"meanCancel={r['mean_cancel_ratio']:.3f} "
              f"medCancel={r['median_cancel_ratio']:.3f} "
              f"frac<0.1={r['frac_D_ratio_lt_01']:.3f}", flush=True)
        for d, g, c in r["top"][:8]:
            print(f"    D={d:>12} G={g:>10} cnt={c:>8} "
                  f"|G|/2cnt={abs(g)/(2*c):.3f}", flush=True)
    json.dump(results, open("shift_profile_results.json", "w",
                            encoding="utf-8"), ensure_ascii=False, indent=1)


if __name__ == "__main__":
    main()
