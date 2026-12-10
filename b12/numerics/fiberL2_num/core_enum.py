# -*- coding: utf-8 -*-
"""fiberL2 精确枚举 — STEP7-B1 数值法证核心。

对每个 n：
  M = Mdiag(n) = floor(n^{1/10})，hmax = n // M
  纤维 (u,v) ∈ [1,M]²：h ∈ [1,hmax]，h' = (n−u h)/v ∈ [1,hmax]
  指标 I = u v + h h'（Lean: resonanceIndex）
  S_uv = Σ_h μ(I)，fiberL2 = Σ S_uv²

产出（结构 + 统计）：
  1. 恒等式级结构验证：
     (a) 纤维内指标碰撞 ⟺ 对合 h ↔ n/u − h（需 u|n）——精确验证
     (b) E_off 分解 = 2·N_reflect（碰撞对，非负可数） + E_off_nc（非碰撞对，需相消）
  2. 弹药恒等式 2T₁ = M_set − L_λ − 2T₃（Ω≤4 分层）在纤维/全集上的数值验证
  3. fiberL2 vs 目标 n·log²(n+2)；E_off vs E_diag；top 纤维；primorial n 行为
"""
import math
import json
import sys
import numpy as np

# ---------------- μ 计算（两级：小上限线性筛 / 大上限散点分解） ----------------

def mobius_sieve(limit):
    """mu[0..limit]，int8。numpy Eratosthenes + 逐素数修正（比纯 Python 线性筛快 ~50×）。"""
    limit = int(limit)
    mu = np.ones(limit + 1, dtype=np.int8)
    mu[0] = 0
    if limit < 2:
        return mu
    is_comp = np.zeros(limit + 1, dtype=bool)
    is_comp[:2] = True
    r = int(limit ** 0.5)
    for i in range(2, r + 1):
        if not is_comp[i]:
            is_comp[i * i::i] = True
    primes = np.nonzero(~is_comp)[0]
    for p in primes:
        mu[p::p] *= -1
    for p in primes:
        p2 = int(p) * int(p)
        if p2 > limit:
            break
        mu[p2::p2] = 0
    return mu


def omega_sieve(limit):
    """Ω(n)（计重数）到 limit，int16。numpy 筛 + 最小素因子分解。"""
    limit = int(limit)
    om = np.zeros(limit + 1, dtype=np.int16)
    if limit < 2:
        return om
    minp = np.zeros(limit + 1, dtype=np.int32)
    is_comp = np.zeros(limit + 1, dtype=bool)
    is_comp[:2] = True
    r = int(limit ** 0.5)
    for i in range(2, r + 1):
        if not is_comp[i]:
            is_comp[i * i::i] = True
    primes = np.nonzero(~is_comp)[0]
    for p in primes:
        minp[p::p] = p
    # 分解计 Ω：用 minp 链（向量化迭代）
    x = np.arange(limit + 1, dtype=np.int32)
    x[:2] = 1
    cnt = np.zeros(limit + 1, dtype=np.int16)
    while True:
        m = x > 1
        if not m.any():
            break
        # 关键：取「当前值」的素因子 minp[x[i]]，不是位置 i 的 minp[i]
        # （否则 floor 除法在 cofactor 不整除时吞掉因子）
        p = minp[x[m]]
        cnt[m] += 1
        x[m] = x[m] // p
    om = cnt
    return om


def _is_perfect_square(x):
    if x < 0:
        return False
    r = int(math.isqrt(x))
    return r * r == x


_MR_BASES = (2, 3, 5, 7, 11, 13, 23)  # < 3.3e24 足够（我们只到 ~1e12）


def _is_prime64(n):
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mu_scatter(vals, sieve_limit=2_000_000):
    """对散点 vals（≤ ~1e12）求 μ。策略：小素数 p ≤ y=vals^{1/3} 试除（含指数奇偶），
    余下 y-粗糙部分 r ∈ {1,p,p²,p·q}：r 为完全平方→0；素→−1；否则（p·q）→+1。"""
    vals = np.asarray(vals, dtype=np.int64)
    n = len(vals)
    res = np.ones(n, dtype=np.int8)
    alive = np.ones(n, dtype=bool)
    if n == 0:
        return res
    imax = int(vals.max())
    y = max(2, int(round(imax ** (1.0 / 3.0))) + 1)
    # 小素数筛到 y
    sieve = np.ones(y + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(y ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    small_primes = np.nonzero(sieve)[0]
    rem = vals.copy()
    for p in small_primes:
        p = int(p)
        if p * p > imax:
            break
        idx = np.nonzero(alive & (rem % p == 0))[0]
        if idx.size == 0:
            continue
        # 第一次除 + 符号翻转：所有含 p 的值（指数恰为 1 的值也必须翻符号）
        rem[idx] //= p
        res[idx] = -res[idx]
        # 第二次仍整除 ⇒ p² | 原值 ⇒ μ=0；同时把 p 因子除尽（保余部干净）
        j = idx[rem[idx] % p == 0]
        if j.size:
            while True:
                k = j[rem[j] % p == 0]
                if k.size == 0:
                    break
                rem[k] //= p
            res[j] = 0
            alive[j] = False
    # 余下 r：y-粗糙（由 y 定义保证 r 的素因子结构 ∈ {1,p,p²,p·q}）
    rest = np.nonzero(alive)[0]
    if rest.size:
        r = rem[rest]
        # r == 1 → 保持；r 完全平方 → 0；r 素 → 取负；否则 p·q → 不变
        for k in range(rest.size):
            v = int(r[k])
            if v == 1:
                continue
            if _is_perfect_square(v):
                res[rest[k]] = 0
            elif _is_prime64(v):
                res[rest[k]] = -res[rest[k]]
            # else: p·q，符号不变
    return res


def omega_scatter(vals):
    """散点 Ω（计重数）。小素数 p ≤ y=vals^{1/3} 试除计数；余部 r ∈ {1,p,p²,p·q}
    → Ω(r) ∈ {0,1,2,2}（r 为完全平方 ⇒ 2；素 ⇒ 1；否则 2）。"""
    vals = np.asarray(vals, dtype=np.int64)
    n = len(vals)
    res = np.zeros(n, dtype=np.int16)
    if n == 0:
        return res
    imax = int(vals.max())
    y = max(2, int(round(imax ** (1.0 / 3.0))) + 1)
    sieve = np.ones(y + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(y ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    small_primes = np.nonzero(sieve)[0]
    rem = vals.copy()
    for p in small_primes:
        p = int(p)
        idx = np.nonzero(rem % p == 0)[0]
        if idx.size == 0:
            continue
        while True:
            m = rem[idx] % p == 0
            if not m.any():
                break
            idx = idx[m]
            rem[idx] //= p
            res[idx] += 1
    rest = np.nonzero(rem > 1)[0]
    if rest.size:
        r = rem[rest]
        for k in range(rest.size):
            v = int(r[k])
            if _is_perfect_square(v):
                res[rest[k]] += 2
            elif _is_prime64(v):
                res[rest[k]] += 1
            else:
                res[rest[k]] += 2  # p·q
    return res


_OMEGA_SIEVE_LIMIT = 20_000_000
_omega_sieve_cache = None


def omega_of(arr):
    """Ω(arr)：小上限线性筛（缓存），否则散点。"""
    global _omega_sieve_cache
    arr = np.asarray(arr, dtype=np.int64)
    if arr.size == 0:
        return np.zeros(0, dtype=np.int16)
    imax = int(arr.max())
    if imax <= _OMEGA_SIEVE_LIMIT:
        if _omega_sieve_cache is None or len(_omega_sieve_cache) - 1 < imax:
            _omega_sieve_cache = omega_sieve(min(imax, _OMEGA_SIEVE_LIMIT))
        return _omega_sieve_cache[arr].copy()
    uniq, inv = np.unique(arr, return_inverse=True)
    om_u = np.zeros(uniq.size, dtype=np.int16)
    done = 0
    CHUNK = 200_000
    while done < uniq.size:
        sl = slice(done, min(done + CHUNK, uniq.size))
        om_u[sl] = omega_scatter(uniq[sl])
        done += CHUNK
    return om_u[inv]


class MuProvider:
    """按需提供 μ：小上限预筛，超限散点计算。"""

    SIEVE_LIMIT = 150_000_000

    def __init__(self):
        self._sieve = None
        self._cache = {}

    def _get_sieve(self, limit):
        if self._sieve is None or len(self._sieve) - 1 < limit:
            lim = min(limit, self.SIEVE_LIMIT)
            self._sieve = mobius_sieve(lim)
        return self._sieve

    def mu_of(self, arr):
        """arr: int64 ndarray → int8 ndarray μ(arr)。"""
        arr = np.asarray(arr, dtype=np.int64)
        out = np.zeros(arr.shape, dtype=np.int8)
        if arr.size == 0:
            return out
        imax = int(arr.max())
        if imax <= self.SIEVE_LIMIT:
            s = self._get_sieve(imax)
            out = s[arr].copy()
            return out
        # 散点：去重计算
        uniq, inv = np.unique(arr, return_inverse=True)
        mu_u = np.zeros(uniq.size, dtype=np.int8)
        # 分块避免内存爆炸
        done = 0
        CHUNK = 200_000
        while done < uniq.size:
            sl = slice(done, min(done + CHUNK, uniq.size))
            mu_u[sl] = mu_scatter(uniq[sl])
            done += CHUNK
        return mu_u[inv]


# ---------------- 纤维枚举 ----------------

def Mdiag(n):
    """floor(n^{1/10})，整数精确（避免浮点边界错）。"""
    if n <= 0:
        return 0
    lo, hi = 1, 1
    while hi ** 10 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 10 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def enumerate_fibers(n, muprov):
    """返回 (M, hmax, fibers)：fibers = list of dict(u,v,h,hp,idx,S,diag)。"""
    M = Mdiag(n)
    hmax = n // M
    fibers = []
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
                fibers.append(dict(u=u, v=v, h=h, hp=hp, idx=h.copy(),
                                   S=0, diag=0))
                continue
            idx = u * v + h * hp
            mu = muprov.mu_of(idx)
            fibers.append(dict(u=u, v=v, h=h, hp=hp, idx=idx,
                               S=int(mu.sum()), diag=int(np.count_nonzero(mu)),
                               mu=mu))
    return M, hmax, fibers


def fiber_stats(n, muprov, keep_mu=True):
    M, hmax, fibers = enumerate_fibers(n, muprov)
    R = 0
    E_diag = 0
    fiberL2 = 0
    S_list = []
    for f in fibers:
        R += len(f["h"])
        E_diag += f["diag"]
        fiberL2 += f["S"] * f["S"]
        S_list.append((f["u"], f["v"], f["S"], len(f["h"]), f["diag"]))
    E_off = fiberL2 - E_diag
    # ---- 结构 1(a)(b)：碰撞 = 对合；E_off = 2·N_reflect + E_off_nc ----
    N_reflect = 0
    collide_ok = True
    collide_pairs_total = 0
    for f in fibers:
        if len(f["h"]) == 0:
            continue
        u = f["u"]
        idx = f["idx"]
        order = np.argsort(idx, kind="stable")
        sidx = idx[order]
        dup = np.nonzero(sidx[1:] == sidx[:-1])[0]
        collide_pairs_total += len(dup)
        if len(dup) == 0:
            continue
        hs = f["h"]
        mu_map = {int(hh): int(mm)
                  for hh, mm in zip(hs.tolist(), f["mu"].tolist())}
        cls = {}
        for j in order:
            cls.setdefault(int(idx[j]), []).append(int(hs[j]))
        for m, members in cls.items():
            if len(members) > 2:
                collide_ok = False
            if len(members) == 2:
                a, b = members
                if u == 0 or (n % u) != 0 or a + b != n // u:
                    collide_ok = False
                # 两成员同指标 ⇒ 同 μ ⇒ 该无序对贡献 2μ² ≥ 0
                if mu_map.get(a, 0) != 0:
                    N_reflect += 1
    E_off_pair = 2 * N_reflect
    E_off_nc = E_off - E_off_pair
    # ---- 弹药恒等式：逐点 2·[素数] = 1 − λ − 2·[Ω=3]（仅 Ω≤4 处成立）
    #     求和形式 2T₁ = |A| − L_λ − 2T₃ 只在 Ω≤4 子集 A 上验证 ----
    layer_identity = None
    layer_pair = None
    offsets = []
    pos = 0
    parts = []
    for f in fibers:
        offsets.append(pos)
        parts.append(f["idx"])
        pos += len(f["idx"])
    all_idx = (np.concatenate(parts) if parts and pos > 0
               else np.array([], dtype=np.int64))
    om_all = omega_of(all_idx) if all_idx.size else np.zeros(0, dtype=np.int16)
    if all_idx.size:
        A = om_all <= 4
        Mset = int(A.sum())
        if Mset:
            omA = om_all[A]
            T = [int(np.sum(omA == k)) for k in range(1, 5)]
            lam = np.where(omA % 2 == 0, 1, -1)
            L_lam = int(lam.sum())
            lhs = 2 * T[0]
            rhs = Mset - L_lam - 2 * T[2]
            layer_identity = dict(
                Mset=Mset, T1=T[0], T2=T[1], T3=T[2], T4=T[3],
                L_lambda=L_lam, lhs=lhs, rhs=rhs, ok=(lhs == rhs),
                frac_A=Mset / int(all_idx.size),
                om_ge5=int(all_idx.size) - Mset)
    # E_off 按 Ω 层对 (k,k') 分解矩阵：mat[k,k'] = Σ_{i≠j, lay_i=k, lay_j=k'} μ_iμ_j
    # 纤维内向量化：W_k = Σ_{i∈k} μ_i，D_k = Σ_{i∈k} μ_i²
    #   mat += W⊗W − diag(D)（减去 i=j 自配对）
    if pos > 0:
        mat = np.zeros((6, 6), dtype=np.float64)
        for fi, f in enumerate(fibers):
            L = len(f["idx"])
            if L == 0:
                continue
            om_f = om_all[offsets[fi]:offsets[fi] + L]
            lay = np.minimum(om_f, 5).astype(np.int32)
            mu_f = f["mu"].astype(np.float64)
            W = np.bincount(lay, weights=mu_f, minlength=6)
            D = np.bincount(lay, weights=mu_f * mu_f, minlength=6)
            mat += np.outer(W, W) - np.diag(D)
        layer_pair = np.rint(mat).astype(np.int64).tolist()
    logn = math.log(n + 2)
    out = dict(
        n=n, M=M, hmax=hmax, R=R, E_diag=E_diag, fiberL2=fiberL2,
        E_off=E_off, E_off_pair=E_off_pair, E_off_nc=E_off_nc,
        N_reflect=N_reflect, collide_pairs=collide_pairs_total,
        collide_ok=collide_ok,
        target=n * logn * logn,
        ratio_target=fiberL2 / (n * logn * logn),
        ratio_R=fiberL2 / R if R else None,
        Eoff_over_Ediag=E_off / E_diag if E_diag else None,
        max_absS=max(abs(s[2]) for s in S_list) if S_list else 0,
        top_fibers=sorted(S_list, key=lambda x: -x[2] * x[2])[:6],
        layer_identity=layer_identity,
        layer_pair=layer_pair,
        layer_pair_sum=(sum(sum(r) for r in layer_pair)
                        if layer_pair is not None else None),
    )
    return out


# ---------------- 主流程 ----------------

def default_n_list():
    ns = []
    # 小 n 密扫
    ns += [64, 100, 216, 512, 1000, 1024, 2048, 4096]
    # 2^k
    ns += [8192, 16384, 32768, 65536, 131072, 262144]
    # primorial
    ns += [6, 30, 210, 2310, 30030, 510510]
    # 10 的幂
    ns += [10 ** 4, 10 ** 5, 10 ** 6]
    # 高合成 / 随机
    ns += [720720, 997920]
    ns += [12345, 65431, 483111]
    # 中段加密（ratioT 随 n 演化是关键问题）
    ns += [50000, 80000, 150000, 200000, 400000, 600000, 800000, 999983]
    # M=4 段（n ≥ 1e8 才有，1e6 内 M 最大 3）
    return sorted(set(ns))


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    ns = default_n_list()
    if which != "all":
        ns = [int(x) for x in which.split(",")]
    muprov = MuProvider()
    results = []
    out = f"core_enum_results_{which}.json"
    for n in ns:
        r = fiber_stats(n, muprov)
        results.append(r)
        # 增量落盘（长跑防丢）
        with open(out, "w", encoding="utf-8") as f:
            json.dump(results, f, ensure_ascii=False, indent=1)
        li = r["layer_identity"]
        li_s = ("L_id ok" if li and li["ok"]
                else (f"L_id FAIL lhs={li['lhs']} rhs={li['rhs']}" if li else "L_id N/A"))
        print(f"n={n:>8} M={r['M']} R={r['R']:>9} fiberL2={r['fiberL2']:>9} "
              f"Ediag={r['E_diag']:>9} Eoff={r['E_off']:>8} "
              f"pair={r['E_off_pair']:>7} nc={r['E_off_nc']:>8} "
              f"ratioT={r['ratio_target']:.4f} ratioR={r['ratio_R']:.4f} "
              f"maxS={r['max_absS']} coll_ok={r['collide_ok']} {li_s}", flush=True)
    print("saved", out)


if __name__ == "__main__":
    main()
