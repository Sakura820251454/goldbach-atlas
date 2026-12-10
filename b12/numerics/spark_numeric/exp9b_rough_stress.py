# -*- coding: utf-8 -*-
"""Exp9b: rough-mobius (P*-ish, all prime factors > 20) stress on fiberL2 T0, small n."""
from __future__ import annotations
import math, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import mobius_sieve

def mdiag(n): return int(math.floor(n ** (1.0/10.0)))

def scan(n, mu):
    M = mdiag(n)
    if M < 1: return None
    H = n // M
    if H < 1: return None
    L = math.log(n + 2)
    target = n * L * L
    L2 = 0.0; maxidx = 0
    cache = {}
    from sympy import mobius
    for u in range(1, M+1):
        for v in range(1, M+1):
            s = 0
            for h in range(1, H+1):
                num = n - u*h
                if num <= 0: break
                if num % v: continue
                hp = num // v
                if hp < 1 or hp > H: continue
                idx = u*v + h*hp
                if idx < len(mu):
                    m = int(mu[idx])
                else:
                    if idx not in cache:
                        cache[idx] = int(mobius(idx))
                    m = cache[idx]
                s += m
            L2 += s*s
    return L2, target

def main():
    N = 30_000_000  # covers maxidx for n<=32768? 32768^1.6? track: use n<=20000 (maxidx=1e8 no)
    # choose ns with maxidx <= 3e7: n=4096 -> 4096^2*0.25=4.2e6; n=10000->2.5e7; n=16384->6.7e7 too big
    N = 30_000_000
    mu = mobius_sieve(N)
    # rough: zero out entries divisible by any prime <= 20
    rough = mu.copy()
    for p in (2,3,5,7,11,13,17,19):
        rough[p::p] = 0
    for n in [1024, 2048, 4096, 8192, 10000, 12000, 16000]:
        L2, tgt = scan(n, rough)
        if L2 is None: continue
        print(f"rough n={n} L2/tgt={L2/tgt:.4f} T0={L2<=tgt}", flush=True)

if __name__ == "__main__":
    main()
