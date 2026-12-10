# -*- coding: utf-8 -*-
"""STEP7-C typ 参数扫描：窗尺度 c × 阈值 t 的设计曲线。

动机（typ_scan 结论）：
  - 字面 B=1（n≤10⁶），t=3k=3 恒空虚；
  - FULL 窗 t=1（nonTyp=3-smooth 指标）平凡收口 ✓，但 t=2/3 的 nonTyp 12–98% → ΣN² 超预算 1.7–404×。
  本扫描回答：nonTyp ≤ f_req（Σ card_nonTyp² ≤ n·log² 的充要占比）在 (c_scale, t) 参数面上
  是否可达 —— 即 typ 二分的非典型侧平凡收口「需要什么参数」。

参数：
  c = c_scale · (log n)^{ε/8}，c_scale ∈ {0.25, 0.5, 1.0, 2.0}
  窗 j = (e^{2^j c}, e^{2^{j+1} c}]，全窗覆盖到 Imax（j 直到 lo ≥ Imax）
  t ∈ {1, 2, 3}
每配置产出：typ 占比、nonTyp 占比(med/max)、f_req、N2/bud、pair/bud、Snt2/bud、St2/bud、收口判定。
"""
import sys
import os
import json
import math
import numpy as np

BASE = r"D:\AIproject\goldbach\research_local\b12\fiberL2_num"
sys.path.insert(0, BASE)
from core_enum import Mdiag, enumerate_fibers, MuProvider  # noqa: EPS401

EPS = 0.5
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "typ_sweep_results.json")


def prime_sieve(limit):
    limit = int(limit)
    if limit < 2:
        return np.zeros(0, dtype=np.int64)
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0].astype(np.int64)


def factor_distinct(idx):
    """CSR：每个 I 的不同素因子（试除到 √Imax）。返回 (ptr, primes)。"""
    R = idx.size
    if R == 0:
        return np.zeros(1, dtype=np.int64), np.zeros(0, dtype=np.int64)
    Imax = int(idx.max())
    P = int(math.isqrt(Imax)) + 1
    primes = prime_sieve(P)
    rem = idx.copy()
    lists = [[] for _ in range(R)]
    for p in primes:
        p = int(p)
        m = rem % p == 0
        if not m.any():
            continue
        while True:
            for i in np.nonzero(m)[0]:
                lists[int(i)].append(p)
            rem[m] //= p
            m2 = m & (rem % p == 0)
            if not m2.any():
                break
            m = m2
    m = rem > 1
    for i in np.nonzero(m)[0]:
        lists[int(i)].append(int(rem[i]))
    ptr = np.zeros(R + 1, dtype=np.int64)
    flat = []
    for i, L in enumerate(lists):
        ptr[i + 1] = ptr[i] + len(L)
        flat.extend(L)
    return ptr, np.asarray(flat, dtype=np.int64)


def window_edges_from_c(c, Imax):
    edges = []
    j = 0
    while True:
        lo = math.exp((2 ** j) * c)
        hi = math.exp((2 ** (j + 1)) * c)
        edges.append((lo, hi))
        if lo >= Imax or j > 80:
            break
        j += 1
    return edges


def hit_counts(idx, ptr, flat, v_of, c, edges):
    """每 I 命中的不同窗数（p ∤ v 过滤；p 落在某窗内）。"""
    R = idx.size
    W = len(edges)
    cnt = np.zeros(R, dtype=np.int16)
    # 预算素数→窗映射（对 flat 中出现的不同素数）
    uniq = np.unique(flat)
    wmap = {}
    for p in uniq:
        p = int(p)
        lp = math.log(p)
        if lp <= c:
            w = -1  # 2,3（或 p < e^c）不在任何窗
        else:
            j = int(math.floor(math.log(lp / c, 2)))
            if j >= W:
                j = W - 1
            w = j
        wmap[p] = w
    for i in range(R):
        s, e = int(ptr[i]), int(ptr[i + 1])
        if s == e:
            continue
        v = v_of[i]
        seen = set()
        for k in range(s, e):
            p = int(flat[k])
            w = wmap[p]
            if w < 0:
                continue
            if v % p == 0:
                continue
            seen.add(w)
        cnt[i] = len(seen)
    return cnt


def scan_n(n, muprov, c_scales=(0.25, 0.5, 1.0, 2.0), ts=(1, 2, 3)):
    M = Mdiag(n)
    _, _, fibers = enumerate_fibers(n, muprov)
    parts = [f["idx"] for f in fibers if f["idx"].size]
    if not parts:
        return None
    idx_all = np.concatenate(parts)
    offsets = []
    pos = 0
    for f in fibers:
        offsets.append((pos, pos + f["idx"].size))
        pos += f["idx"].size
    v_all = np.concatenate([
        np.full(f["idx"].size, f["v"], dtype=np.int64) for f in fibers])
    mu_all = np.concatenate([
        f["mu"].astype(np.int64) if f["idx"].size else np.zeros(0, np.int64)
        for f in fibers])
    Imax = int(idx_all.max())
    budget = n * math.log(n + 2) ** 2
    # C2 基准（Σ C²）
    C2 = sum(int(f["idx"].size) ** 2 for f in fibers)
    f_req = math.sqrt(budget / C2) if C2 > 0 else None
    ptr, flat = factor_distinct(idx_all)
    base_c = math.log(n) ** (EPS / 8.0)
    rows = []
    for cs in c_scales:
        c = cs * base_c
        edges = window_edges_from_c(c, Imax)
        cnt = hit_counts(idx_all, ptr, flat, v_all, c, edges)
        for t in ts:
            typ = cnt >= t
            N2 = 0.0
            N_tot = 0
            T_tot = 0
            pair = 0.0
            S_nt2 = 0.0
            S_t2 = 0.0
            fracs = []
            for (s, e), f in zip(offsets, fibers):
                C = e - s
                if C == 0:
                    continue
                tm = typ[s:e]
                T = int(tm.sum())
                N = C - T
                N2 += N * N
                N_tot += N
                T_tot += T
                pair += N * (2 * C - N - 1)
                fracs.append(N / C)
                mu_f = mu_all[s:e]
                S_nt = int(mu_f[~tm].sum())
                S_nt2 += S_nt * S_nt
                S_t2 += int(mu_f[tm].sum()) ** 2
            fracs = np.array(fracs)
            rows.append(dict(
                n=n, c_scale=cs, c=c, W=len(edges), t=t,
                typ_frac=T_tot / idx_all.size,
                nt_frac_med=float(np.median(fracs)),
                nt_frac_max=float(fracs.max()),
                f_req=f_req, N2_bud=N2 / budget, pair_bud=pair / budget,
                Snt2_bud=S_nt2 / budget, St2_bud=S_t2 / budget,
                close_L2triv=(N2 <= budget),
                close_pair=(pair <= budget),
            ))
    return dict(n=n, M=M, Imax=Imax, budget=budget, C2=C2, f_req=f_req,
                rows=rows)


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which == "all":
        ns = [16384, 262144, 1000000]
    else:
        ns = [int(x) for x in which.split(",")]
    muprov = MuProvider()
    results = []
    for n in ns:
        r = scan_n(n, muprov)
        if r is None:
            continue
        results.append(r)
        print(f"=== n={n} Imax={r['Imax']} f_req={r['f_req']:.4f} "
              f"budget={r['budget']:.3e} ===", flush=True)
        for row in r["rows"]:
            print(f"  cs={row['c_scale']:<4} t={row['t']} W={row['W']} "
                  f"typ={row['typ_frac']:.4f} "
                  f"nt(med/max)={row['nt_frac_med']:.3f}/"
                  f"{row['nt_frac_max']:.3f} "
                  f"N2b={row['N2_bud']:.3f} pairb={row['pair_bud']:.3f} "
                  f"Snt2b={row['Snt2_bud']:.4f} St2b={row['St2_bud']:.4f} "
                  f"L2t={'Y' if row['close_L2triv'] else 'n'} "
                  f"pair={'Y' if row['close_pair'] else 'n'}", flush=True)
        with open(OUT, "w", encoding="utf-8") as fh:
            json.dump(results, fh, ensure_ascii=False, indent=1)
    print("saved", OUT)


if __name__ == "__main__":
    main()
