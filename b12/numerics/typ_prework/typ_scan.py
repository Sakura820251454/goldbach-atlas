# -*- coding: utf-8 -*-
"""STEP7-C typ 二分数值扫描（fiberL2 开路侦察）。

typ 谓词（ChowlaTypicalMoebiusCancellation 移植到纤维指标 I(h)）：
  L = log n（H ↦ n），c = L^{ε/8}，B = ⌊(1/2 − ε/4)·log L / log 2⌋
  窗口 j：素数 p ∈ (e^{2^j·c}, e^{2^{j+1}·c}]（dyadic 素数窗，逐段铺满 (e^c, ∞)）
  hit(j, I)：∃ p ∣ I, p ∤ v, p 落在窗口 j
  typ(I)：#{j ∈ 选中窗口 : hit(j,I)} ≥ t

配置：
  LIT3 : 窗 = Chowla 字面 B，t = 3k = 3（原版阈值）
  LIT1 : 窗 = Chowla 字面 B，t = 1（阈值放宽）
  FULL1: 窗 = 全部 dyadic 窗（铺到 Imax），t = 1
  FULL2: 全窗，t = 2
  FULL3: 全窗，t = 3（字面 3k 阈值 + 扩窗）

对每 (n, 配置) 产出：
  典型占比（全局 + 各纤维 min/median/max 非典型率）
  S_typ / S_nonTyp 分解（实测 μ），非典型收口三口径：
    L¹ 总量 |Σ S_nonTyp| / max_fiber |S_nonTyp|
    L² 平凡界 Σ card_nonTyp² vs n·log²
    对角对平凡界 Σ N(2C−N−1) vs n·log²（≥1 非典型的有序对）
  必要非典型率 f_req = sqrt(budget / Σ C²)

三关（u_ν / Type-I 盲 / P*）：候选陈述 × 符号序列 真假矩阵。
"""
import sys
import os
import json
import math
import numpy as np

BASE = r"D:\AIproject\goldbach\research_local\b12\fiberL2_num"
sys.path.insert(0, BASE)
from core_enum import Mdiag, enumerate_fibers, MuProvider, omega_of  # noqa: EPS401

EPS = 0.5          # ChowlaTypical ε
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "typ_scan_results.json")


# ---------------- 素数与窗口 ----------------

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


def chowla_B(n, eps=EPS):
    """字面 B = ⌊(1/2 − ε/4)·log L / log 2⌋，L = log n。"""
    L = math.log(n)
    if L <= 1:
        return 0
    return int(math.floor((0.5 - eps / 4) * math.log(L) / math.log(2)))


def window_edges(n, Imax, eps=EPS):
    """dyadic 窗列表 [(lo, hi), ...]，铺到覆盖 Imax；c = (log n)^{ε/8}。"""
    L = math.log(n)
    c = L ** (eps / 8.0)
    edges = []
    j = 0
    while True:
        lo = math.exp((2 ** j) * c)
        hi = math.exp((2 ** (j + 1)) * c)
        edges.append((lo, hi))
        if lo >= Imax or j > 60:
            break
        j += 1
    return c, edges


def window_of(p, edges, c):
    """素数 p 所在窗口下标；p ≤ e^c（即 2,3）返回 -1（不在任何窗）。"""
    lp = math.log(p)
    if lp <= c:
        return -1
    j = int(math.floor(math.log(lp / c, 2)))
    if j >= len(edges):
        j = len(edges) - 1
    return j


# ---------------- 指标分解：hit 矩阵 ----------------

def factor_hits(idx, edges, c):
    """对每个 I 分解（试除到 √Imax），返回 hit 矩阵 (R, W) bool。

    余部 r：试除后 r=1 或 r 为素数（两素因子 > √Imax 会超 Imax）。
    """
    R = idx.size
    W = len(edges)
    hits = np.zeros((R, W), dtype=bool)
    if R == 0:
        return hits
    Imax = int(idx.max())
    P = int(math.isqrt(Imax)) + 1
    primes = prime_sieve(P)
    rem = idx.copy()
    for p in primes:
        p = int(p)
        w = window_of(p, edges, c)
        if w < 0:
            # 2,3 不在窗内，但仍要除掉以保余部正确
            m = rem % p == 0
            if m.any():
                while True:
                    rem[m] //= p
                    m2 = m & (rem % p == 0)
                    if not m2.any():
                        break
                    m = m2
            continue
        m = rem % p == 0
        if not m.any():
            continue
        while True:
            hits[m, w] = True
            rem[m] //= p
            m2 = m & (rem % p == 0)
            if not m2.any():
                break
            m = m2
    # 余部素数
    m = rem > 1
    if m.any():
        for i in np.nonzero(m)[0]:
            r = int(rem[i])
            w = window_of(r, edges, c)
            if w >= 0:
                hits[i, w] = True
    return hits


# ---------------- 符号序列（三关对手） ----------------

def build_sequences(idx, n, muprov):
    """返回 {名字: int8 符号数组}。"""
    mu = muprov.mu_of(idx)
    om = omega_of(idx)
    seqs = {"true": mu.astype(np.int8),
            "allplus": np.ones(idx.size, dtype=np.int8)}
    lam = np.where(om % 2 == 0, 1, -1).astype(np.int8)
    seqs["lam"] = lam
    # Type-I 盲：只看 Ω_{≤Q}，Q = n^{0.2}
    Q = max(2, int(n ** 0.2))
    omQ = np.zeros(idx.size, dtype=np.int16)
    rem = idx.copy()
    for p in range(2, Q + 1):
        # 试除计数（散点，Q 小）
        pp = p
        # 素性粗查
        if p > 1:
            is_p = True
            d = 2
            while d * d <= p:
                if p % d == 0:
                    is_p = False
                    break
                d += 1
            if not is_p:
                continue
        m = rem % p == 0
        if not m.any():
            continue
        while True:
            omQ[m] += 1
            rem[m] //= p
            m2 = m & (rem % p == 0)
            if not m2.any():
                break
            m = m2
        rem = idx.copy() if False else rem  # rem 持续除小因子即可（Ω_{≤Q} 只需计数）
        # 注意：上面已把 ≤Q 因子除尽；后续 p 更大，不影响计数正确性
        # 但 rem 已改变导致后续整除判断错误 —— 修正：每轮用原始 idx 判断
        # （见下方重建）
    # 上面的增量除法有缺陷：改用原始 idx 逐 p 判断（Q ≤ 16，代价小）
    omQ = np.zeros(idx.size, dtype=np.int16)
    for p in range(2, Q + 1):
        is_p = True
        d = 2
        while d * d <= p:
            if p % d == 0:
                is_p = False
                break
            d += 1
        if not is_p:
            continue
        m = idx % p == 0
        if not m.any():
            continue
        work = idx[m].copy()
        cnt = np.zeros(m.sum(), dtype=np.int16)
        while True:
            mm = work % p == 0
            if not mm.any():
                break
            cnt[mm] += 1
            work[mm] //= p
        omQ[m] += cnt
    seqs["typeI"] = np.where(omQ % 2 == 0, 1, -1).astype(np.int8)
    # u_ν 单侧：[λ=+1]
    seqs["selberg"] = (lam == 1).astype(np.int8)
    # nu_rough 型：粗糙半素数核偏置（z = n^{0.2}）
    z = max(2, int(n ** 0.2))
    has_small = np.zeros(idx.size, dtype=bool)
    for p in range(2, z + 1):
        is_p = True
        d = 2
        while d * d <= p:
            if p % d == 0:
                is_p = False
                break
            d += 1
        if not is_p:
            continue
        has_small |= (idx % p == 0)
    rough_semiprime = (om == 2) & (~has_small)
    odd_rough = (om % 2 == 1) & (~has_small)
    seqs["nurotgh"] = np.where(rough_semiprime, 1,
                               np.where(odd_rough, -1, 0)).astype(np.int8)
    # P* 型：粗糙 μ（p≤20 因子 → 0，exp9b 同款）
    rough_mu = mu.copy()
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        rough_mu[idx % p == 0] = 0
    seqs["pstar"] = rough_mu.astype(np.int8)
    return seqs


# ---------------- 主扫描 ----------------

def scan_n(n, muprov):
    M = Mdiag(n)
    _, _, fibers = enumerate_fibers(n, muprov)
    parts_idx = [f["idx"] for f in fibers if f["idx"].size]
    if not parts_idx:
        return None
    idx_all = np.concatenate(parts_idx)
    # 每纤维在 idx_all 中的切片
    offsets = []
    pos = 0
    for f in fibers:
        offsets.append((pos, pos + f["idx"].size))
        pos += f["idx"].size
    Imax = int(idx_all.max())
    c, edges = window_edges(n, Imax)
    B_lit = chowla_B(n)
    hits = factor_hits(idx_all, edges, c)
    hitcnt_full = hits.sum(axis=1)
    W = len(edges)
    # 字面窗切片
    Bsel = min(B_lit, W)
    hitcnt_lit = hits[:, :Bsel].sum(axis=1) if Bsel > 0 \
        else np.zeros(idx_all.size, dtype=np.int64)

    configs = [
        ("LIT3", hitcnt_lit, 3),
        ("LIT1", hitcnt_lit, 1),
        ("FULL1", hitcnt_full, 1),
        ("FULL2", hitcnt_full, 2),
        ("FULL3", hitcnt_full, 3),
    ]

    # 序列只算一次（true 也在这里）
    seqs = build_sequences(idx_all, n, muprov)

    budget = n * math.log(n + 2) ** 2
    rows = []
    for cname, hcnt, t in configs:
        typ = hcnt >= t
        # 逐纤维计数
        C2 = 0.0
        N2 = 0.0
        N_tot = 0
        T_tot = 0
        pair_nontriv = 0.0
        S_nt2 = 0.0
        S_t2 = 0.0
        sum_abs_Snt = 0
        max_abs_Snt = 0
        sum_Snt = 0
        fracs = []
        for (s, e), f in zip(offsets, fibers):
            C = e - s
            if C == 0:
                continue
            tm = typ[s:e]
            T = int(tm.sum())
            N = C - T
            C2 += C * C
            N2 += N * N
            N_tot += N
            T_tot += T
            pair_nontriv += N * (2 * C - N - 1)  # 有序 h≠h' 且 ≥1 非典型
            fracs.append(N / C)
            mu_f = f["mu"]
            S_nt = int(mu_f[~tm].sum())
            S_t = int(mu_f[tm].sum())
            S_nt2 += S_nt * S_nt
            S_t2 += S_t * S_t
            sum_abs_Snt += abs(S_nt)
            max_abs_Snt = max(max_abs_Snt, abs(S_nt))
            sum_Snt += S_nt
        fracs = np.array(fracs)
        f_req = math.sqrt(budget / C2) if C2 > 0 else None
        row = dict(
            n=n, M=M, config=cname, B_lit=B_lit, W=W, t=t,
            R=int(idx_all.size),
            typ_frac=T_tot / idx_all.size,
            nt_frac=N_tot / idx_all.size,
            nt_frac_min=float(fracs.min()) if fracs.size else None,
            nt_frac_med=float(np.median(fracs)) if fracs.size else None,
            nt_frac_max=float(fracs.max()) if fracs.size else None,
            N_tot=N_tot, C2=C2, N2=N2, budget=budget,
            pair_nontriv=pair_nontriv,
            S_nt2=S_nt2, S_t2=S_t2,
            sum_abs_Snt=sum_abs_Snt, max_abs_Snt=max_abs_Snt,
            sum_Snt=sum_Snt,
            f_req=f_req,
            # 收口判定
            v_L1=(N_tot <= budget),
            v_L2triv=(N2 <= budget),
            v_L2act=(S_nt2 <= budget),
            v_pair=(pair_nontriv <= budget),
            v_typL2=(S_t2 <= budget),
        )
        rows.append(row)

    # ---- 三关：候选陈述 × 符号序列 ----
    gates = {}
    for cname, hcnt, t in configs:
        if cname not in ("LIT1", "FULL1", "FULL3"):
            continue
        typ = hcnt >= t
        g = {}
        for sname, s in seqs.items():
            c1 = c2 = c3 = True
            abs_nt_tot = 0
            nt2 = 0.0
            t2 = 0.0
            for (a, b), f in zip(offsets, fibers):
                if b == a:
                    continue
                tm = typ[a:b]
                snt = int(s[a:b][~tm].sum())
                st = int(s[a:b][tm].sum())
                abs_nt_tot += abs(snt)
                nt2 += snt * snt
                t2 += st * st
            # C1: 非典型 L¹ 总量 ≤ budget（平凡路 = card）
            c1 = abs_nt_tot <= budget
            # C2: 非典型 L² Σ S_nt² ≤ budget
            c2 = nt2 <= budget
            # C3: 典型 L² Σ S_t² ≤ budget（主体相消）
            c3 = t2 <= budget
            g[sname] = dict(C1=bool(c1), C2=bool(c2), C3=bool(c3),
                            abs_nt_tot=abs_nt_tot, nt2=nt2, t2=t2)
        gates[cname] = g

    return dict(n=n, M=M, c=c, edges=edges, B_lit=B_lit, W=W,
                Imax=Imax, rows=rows, gates=gates)


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which == "all":
        ns = [1024, 4096, 16384, 65536, 100000, 262144, 500000, 1000000]
    else:
        ns = [int(x) for x in which.split(",")]
    muprov = MuProvider()
    results = []
    for n in ns:
        r = scan_n(n, muprov)
        if r is None:
            continue
        results.append(r)
        print(f"=== n={n} M={r['M']} Imax={r['Imax']} "
              f"B_lit={r['B_lit']} W={r['W']} c={r['c']:.3f} "
              f"budget={r['rows'][0]['budget']:.3e} ===", flush=True)
        for row in r["rows"]:
            print(f"  {row['config']:6s} typ={row['typ_frac']:.4f} "
                  f"ntfrac(med/max)={row['nt_frac_med']:.3f}/"
                  f"{row['nt_frac_max']:.3f} "
                  f"f_req={row['f_req']:.4f} "
                  f"N2/bud={row['N2']/row['budget']:.3f} "
                  f"pair/bud={row['pair_nontriv']/row['budget']:.3f} "
                  f"Snt2/bud={row['S_nt2']/row['budget']:.4f} "
                  f"St2/bud={row['S_t2']/row['budget']:.4f} "
                  f"|Snt|_tot={row['sum_abs_Snt']} "
                  f"L1={row['v_L1']} L2t={row['v_L2triv']} "
                  f"L2a={row['v_L2act']} pair={row['v_pair']} "
                  f"typL2={row['v_typL2']}", flush=True)
        # 三关摘要（只打印 FULL3 / LIT1）
        for cname, g in r["gates"].items():
            line = "  GATE " + cname + ": "
            for sname, v in g.items():
                line += (f"{sname}[C1={'Y' if v['C1'] else 'n'}"
                         f"C2={'Y' if v['C2'] else 'n'}"
                         f"C3={'Y' if v['C3'] else 'n'}] ")
            print(line, flush=True)
        # 增量落盘
        with open(OUT, "w", encoding="utf-8") as fh:
            json.dump(results, fh, ensure_ascii=False, indent=1)
    print("saved", OUT)


if __name__ == "__main__":
    main()
