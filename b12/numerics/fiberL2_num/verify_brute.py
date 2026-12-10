# -*- coding: utf-8 -*-
"""独立暴力验证：用完全独立的 μ（试除法）复算指定 (n,u,v) 的 S 与 fiberL2，
与 core_enum 的结果对照，排除筛法/散点 bug。"""
import math
import sys
import numpy as np


def mu_trial(x):
    """朴素试除 μ(x)，x ≤ 3.3e11。"""
    if x <= 0:
        return 0
    m = x
    res = 1
    d = 2
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0:
                return 0
            res = -res
        d += 1 if d == 2 else 2
    # m 剩余素因子（或 1）
    if m > 1:
        res = -res
    return res


def fiber_S_brute(n, u, v, M):
    hmax = n // M
    S = 0
    diag = 0
    for h in range(1, hmax + 1):
        t = n - u * h
        if t < v or t % v:
            continue
        hp = t // v
        if hp > hmax:
            continue
        idx = u * v + h * hp
        mu = mu_trial(idx)
        S += mu
        if mu:
            diag += 1
    return S, diag


def main():
    # (n, u, v) 抽样：大 n 的 maxS 纤维 + 16384 的 (2,2)
    cases = [(16384, 2, 2), (65431, 1, 3), (65431, 3, 1),
             (65536, 2, 1), (100000, 1, 3)]
    Mdiag_local = lambda n: max(k for k in range(1, 60) if k ** 10 <= n)
    for n, u, v in cases:
        M = Mdiag_local(n)
        S, diag = fiber_S_brute(n, u, v, M)
        print(f"n={n} M={M} fiber({u},{v}): S_brute={S} diag={diag}", flush=True)


if __name__ == "__main__":
    main()
