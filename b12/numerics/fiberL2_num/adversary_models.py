# -*- coding: utf-8 -*-
"""STEP7-B1 弹药三关：① P* 对手 ② u_ν/nu_rough 模型 ③ 小规模精确验证。

Part A — fiberL2 在对手符号序列下的表现（同一指标集，换符号）：
  true      : μ(I)（基线）
  allplus   : 恒 +1（最坏情形参照；若成立则目标式不用符号结构）
  lam       : λ(I)=(−1)^Ω（全 ±1，忽略平方自由）
  typeI(Q)  : (−1)^{Ω_{≤Q}(I)}（Type-I 盲模型：只看小素数 ≤ Q=n^{0.2}）
  selberg   : [λ(I)=+1]（u_ν 母对手单侧选择子：留偶相位、杀奇相位）
  nurotgh   : nu_rough 型——100% 奇偶偏置塞进平衡粗糙半素数核：
              s=+1 若 Ω=2 且 P^->z；s=−1 若 Ω 奇且无小因子；s=0 其余
  （z = n^{0.2}）

Part B — P* 区分统计（λ 矩 k=1..5、ρ(u)、λ5）：
  三个总体（公共带 [B/2, B]）：纤维指标总体 / 素数总体 / P* 总体
  P* = 素数 ∪ {p1·p2 : p1,p2 > B^{1/5}}（提示词定义）

Part C — 弹药恒等式 2T₁ = |A| − L_λ − 2T₃ 在纤维 Ω≤4 子集 A 上的验证
  （core_enum 已做，这里输出重排形态：
    S_A = |A| − 2P_A − 2T_A − (非平方自由修正)  —— 各项数值，
    展示 |A| 与 2T_A 的近相消与所需精度）
"""
import json
import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core_enum import (Mdiag, enumerate_fibers, MuProvider, omega_of,
                       omega_sieve, _is_prime64)


# ---------- 特征计算 ----------

def omega_le_Q_sieve(limit, Q):
    """Ω_{≤Q}(m) for m ≤ limit（Q 小，直接幂次累加）。"""
    om = np.zeros(limit + 1, dtype=np.int8)
    for p in range(2, Q + 1):
        if not _is_prime64(p):
            continue
        pp = p
        while pp <= limit:
            om[pp::pp] += 1
            pp *= p
    return om


def omega_le_Q_scatter(vals, Q):
    """散点 Ω_{≤Q}：只除 p ≤ Q。"""
    vals = np.asarray(vals, dtype=np.int64)
    om = np.zeros(len(vals), dtype=np.int8)
    rem = vals.copy()
    for p in range(2, Q + 1):
        if not _is_prime64(p):
            continue
        while True:
            m = rem % p == 0
            if not m.any():
                break
            rem[m] //= p
            om[m] += 1
    return om


def has_small_factor(vals, z):
    """P^-(m) ≤ z？（有小因子）。"""
    vals = np.asarray(vals, dtype=np.int64)
    out = np.zeros(len(vals), dtype=bool)
    for p in range(2, z + 1):
        if not _is_prime64(p):
            continue
        out |= (vals % p == 0)
    return out


def prime_mask_from_omega(om):
    return om == 1


# ---------- Part A：对手符号下的 fiberL2 ----------

def partA(n_list):
    muprov = MuProvider()
    rows = []
    for n in n_list:
        M = Mdiag(n)
        Q = max(2, int(n ** 0.2))
        z = max(2, int(n ** 0.2))
        S = {k: 0 for k in ["true", "allplus", "lam", "typeI",
                            "selberg", "nurotgh"]}
        fiberL2 = {k: 0 for k in S}
        L_total = 0
        for u in range(1, M + 1):
            for v in range(1, M + 1):
                # 单纤维
                hmax = n // M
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
                L_total += len(h)
                mu = muprov.mu_of(idx)
                om = omega_of(idx)
                lam = np.where(om % 2 == 0, 1, -1).astype(np.int8)
                omQ = omega_le_Q_scatter(idx, Q)
                typeI = np.where(omQ % 2 == 0, 1, -1).astype(np.int8)
                selberg = (lam == 1).astype(np.int8)  # u_ν 单侧
                has_small = has_small_factor(idx, z)
                rough_semiprime = (om == 2) & (~has_small)
                odd_rough = (om % 2 == 1) & (~has_small)
                nurotgh = np.where(rough_semiprime, 1,
                                   np.where(odd_rough, -1, 0)).astype(np.int8)
                seqs = dict(true=mu, allplus=np.ones_like(mu),
                            lam=lam, typeI=typeI, selberg=selberg,
                            nurotgh=nurotgh)
                for k, s in seqs.items():
                    Sv = int(s.sum())
                    S[k] += Sv
                    fiberL2[k] += Sv * Sv
        logn = math.log(n + 2)
        target = n * logn * logn
        rows.append(dict(
            n=n, M=M, L=L_total, target=target,
            fiberL2=fiberL2, S=S,
            ratio={k: fiberL2[k] / target for k in fiberL2},
        ))
        print(f"[A] n={n:>7} target={target:>12.0f} " +
              " ".join(f"{k}={fiberL2[k]:>10}(r={fiberL2[k]/target:.3f})"
                       for k in ["true", "allplus", "lam", "typeI",
                                 "selberg", "nurotgh"]), flush=True)
    return rows


# ---------- Part B：P* 区分统计 ----------

def partB(n_list, B=10 ** 7):
    rows = []
    # 预筛到 B：素数表、Ω、最小素因子标记
    print("[B] sieving to", B, flush=True)
    is_comp = np.zeros(B + 1, dtype=bool)
    is_comp[:2] = True
    for i in range(2, int(B ** 0.5) + 1):
        if not is_comp[i]:
            is_comp[i * i::i] = True
    primes = np.nonzero(~is_comp)[0]
    prime_set = ~is_comp
    # Ω 到 B（int8，用幂次累加）
    om = np.zeros(B + 1, dtype=np.int8)
    for p in primes:
        pp = int(p)
        if pp > B:
            break
        while pp <= B:
            om[pp::pp] += 1
            if pp > B // pp:  # 下一轮 pp*p 必 > B，防溢出提前退出
                break
            pp *= int(p)
    zB = int(B ** 0.2)
    has_small = np.zeros(B + 1, dtype=bool)
    for p in range(2, zB + 1):
        if prime_set[p]:
            has_small[p::p] = True
    # P*：素数 或 (Ω=2 且 P^->z)
    pstar = prime_set.copy()
    semiprime_rough = (om == 2) & (~has_small)
    pstar |= semiprime_rough
    lam_arr = np.where(om % 2 == 0, 1, -1).astype(np.int64)
    lo = B // 2
    band = slice(lo, B + 1)
    stats = {}
    for name, pop in [("prime", prime_set), ("pstar", pstar)]:
        m = pop[band]
        cnt = int(m.sum())
        lam = lam_arr[band][m]
        st = dict(count=cnt)
        for k in (1, 2, 3, 5):
            st[f"lam_moment_{k}"] = float((lam ** k).mean()) if cnt else None
        st["lam5_trunc"] = float(
            (lam * (om[band][m] <= 5)).mean()) if cnt else None
        for u in (2, 3, 4, 5):
            thr = int(B ** (1.0 / u))
            st[f"rho_{u}"] = float((~has_small[band][m][
                np.arange(lo, B + 1)[m] > thr]) .mean()) if False else \
                float((np.array([x > thr for x in
                                 (np.nonzero(m)[0] + lo)]).mean())
                      if cnt else None)
            # P^-(x) > B^{1/u} ⟺ 无素数 ≤ B^{1/u} 整除 x
        # 直接算 rough 密度：P^-(x) > B^{1/u}
        idx_band = np.nonzero(m)[0] + lo
        for u in (2, 3, 4, 5):
            thr = int(B ** (1.0 / u))
            rough = np.ones(cnt, dtype=bool)
            for p in range(2, thr + 1):
                if prime_set[p]:
                    rough &= (idx_band % p != 0)
            st[f"rho_{u}"] = float(rough.mean())
        stats[name] = st
    # 纤维指标总体（各 n 的指标落在带内者）
    muprov = MuProvider()
    for n in n_list:
        M = Mdiag(n)
        hmax = n // M
        all_idx = []
        for u in range(1, M + 1):
            for v in range(1, M + 1):
                h = np.arange(1, hmax + 1, dtype=np.int64)
                t = n - u * h
                mask = (t >= v) & (t % v == 0)
                h = h[mask]
                t = t[mask]
                hp = t // v
                mask2 = hp <= hmax
                hp = hp[mask2]
                if h.size == 0:
                    continue
                all_idx.append(u * v + h[mask2] * hp)
        if not all_idx:
            continue
        idx = np.concatenate(all_idx)
        sel = (idx >= lo) & (idx <= B)
        ib = idx[sel]
        cnt = len(ib)
        if cnt == 0:
            print(f"[B] n={n}: no indices in band [{lo},{B}] "
                  f"(idx range {idx.min()}..{idx.max()})", flush=True)
            continue
        om_i = omega_of(ib)
        lam_i = np.where(om_i % 2 == 0, 1, -1)
        has_small_i = has_small_factor(ib, zB)
        st = dict(count=cnt, idx_min=int(idx.min()), idx_max=int(idx.max()))
        for k in (1, 2, 3, 5):
            st[f"lam_moment_{k}"] = float((lam_i ** k).mean())
        st["lam5_trunc"] = float((lam_i * (om_i <= 5)).mean())
        for u in (2, 3, 4, 5):
            thr = int(B ** (1.0 / u))
            rough = ~has_small_factor(ib, thr)
            st[f"rho_{u}"] = float(rough.mean())
        stats[f"fiberidx_n{n}"] = st
        print(f"[B] n={n}: band count={cnt} "
              f"lam_mean={st['lam_moment_1']:.4f} "
              f"rho_3={st['rho_3']:.4f}", flush=True)
    return stats


# ---------- Part C：恒等式重排的项间账本 ----------

def partC(n_list):
    muprov = MuProvider()
    rows = []
    for n in n_list:
        M = Mdiag(n)
        _, _, fibers = enumerate_fibers(n, muprov)
        # 汇总 Ω≤4 子集 A 上的项
        P = T3 = NSQ = A = S_A = diag_A = 0
        S_B = 0
        for f in fibers:
            if len(f["idx"]) == 0:
                continue
            om = omega_of(f["idx"])
            mu = f["mu"]
            inA = om <= 4
            A += int(inA.sum())
            P += int((om[inA] == 1).sum())
            T3 += int((om[inA] == 3).sum())
            NSQ += int((inA & (mu == 0)).sum())
            S_A += int(mu[inA].sum())
            diag_A += int(np.count_nonzero(mu[inA]))
            S_B += int(mu[~inA].sum())
        # 恒等式重排：S_A = |A| − 2P − 2T3 − C_nonsq
        # 非平方自由修正：Σ_{A nonsqfree} λ = Σ_{A nonsqfree} c（恒等式对 nonsqfree 也成立）
        #   c = 1−2P−2T3，nonsqfree 处 P=0（非素数），T3 含 nonsqfree Ω=3
        #   ⇒ S_A = (|A| − 2P − 2T3) − Σ_{A nonsqfree} λ
        # 直接算 Σ nonsqfree λ：
        lam_nonsq = 0
        for f in fibers:
            if len(f["idx"]) == 0:
                continue
            om = omega_of(f["idx"])
            nonsq = (om <= 4) & (f["mu"] == 0)
            lam_nonsq += int(np.where(om[nonsq] % 2 == 0, 1, -1).sum())
        lhs = S_A
        rhs = A - 2 * P - 2 * T3 - lam_nonsq
        rows.append(dict(n=n, A=A, P=P, T3=T3, NSQ=NSQ,
                         S_A=S_A, S_B=S_B, lam_nonsq=lam_nonsq,
                         recomb_ok=(lhs == rhs),
                         cancel_ratio=(A / (2 * T3) if T3 else None),
                         S_total=S_A + S_B, diag_A=diag_A))
        print(f"[C] n={n:>7} A={A:>6} P={P:>5} T3={T3:>6} NSQ={NSQ:>5} "
              f"S_A={S_A:>6} S_B={S_B:>6} recomb={'OK' if lhs==rhs else f'FAIL {lhs} vs {rhs}'} "
              f"A/(2T3)={rows[-1]['cancel_ratio']:.4f}", flush=True)
    return rows


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    ns_small = [1024, 4096, 8192, 16384]
    if which in ("all", "A"):
        rows = partA(ns_small)
        json.dump(rows, open("adversary_partA.json", "w", encoding="utf-8"),
                  ensure_ascii=False, indent=1)
    if which in ("all", "B"):
        stats = partB([4096, 16384, 65536])
        json.dump(stats, open("adversary_partB.json", "w", encoding="utf-8"),
                  ensure_ascii=False, indent=1)
    if which in ("all", "C"):
        rows = partC(ns_small)
        json.dump(rows, open("adversary_partC.json", "w", encoding="utf-8"),
                  ensure_ascii=False, indent=1)


if __name__ == "__main__":
    main()
