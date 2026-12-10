# -*- coding: utf-8 -*-
"""Exp9: fiberL2 component-bound counterexample scan (fixed index range)."""
from __future__ import annotations
import json, math, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import mobius_sieve

def mdiag(n): return int(math.floor(n ** (1.0/10.0)))

def scan_n(n, mu_provider):
    M = mdiag(n)
    if M < 1: return None
    H = n // M
    if H < 1: return None
    L = math.log(n + 2)
    cardB = n * (1 + math.log(M))**2 + M*M
    target = n * L * L
    fiberL2 = 0.0; diag = 0.0; card = 0; t3_bad = 0; max_idx = 0
    cache = {}
    for u in range(1, M+1):
        for v in range(1, M+1):
            s = 0; cnt = 0
            v1 = v // math.gcd(u, v)
            for h in range(1, H+1):
                num = n - u*h
                if num <= 0: break
                if num % v: continue
                hp = num // v
                if hp < 1 or hp > H: continue
                idx = u*v + h*hp
                if idx > max_idx: max_idx = idx
                m = mu_provider(idx, cache)
                s += m; cnt += 1
                if m: diag += 1.0
            fiberL2 += s*s
            card += cnt
            if cnt > H//v1 + 1: t3_bad += 1
    off = fiberL2 - diag
    return dict(n=n, M=M, H=H, card=card, cardB=cardB, max_idx=max_idx,
                fiberL2=fiberL2, diag=diag, off=off,
                target=target, budget=target - cardB,
                t0=fiberL2 <= target + 1e-9,
                t1=card <= cardB + 1e-9,
                t2=off <= (target - cardB) + 1e-9,
                t3_bad=t3_bad,
                rL2=fiberL2/target, rCard=card/cardB)

def make_provider(mu_arr, N, use_sympy_over):
    if mu_arr is not None:
        def prov(idx, cache):
            return int(mu_arr[idx]) if idx <= N else _sympy_mu(idx, cache)
    else:
        def prov(idx, cache):
            return _sympy_mu(idx, cache)
    return prov

def _sympy_mu(idx, cache):
    if idx in cache: return cache[idx]
    from sympy import mobius
    v = int(mobius(idx))
    cache[idx] = v
    return v

def main():
    ns = [1024, 1500, 2048, 3000, 4096, 5000, 8192, 10000, 16384, 20000,
          32768, 50000, 65536, 100000, 200000, 262144, 500000, 1000000]
    # first pass: find max idx needed with cheap mu=0 placeholder? No — just sieve
    # progressively: sieve up to 3e8 covers idx for n up to ~?
    SIEVE_N = 300_000_000
    mu = mobius_sieve(SIEVE_N)
    res = []; fails = {"t0": [], "t1": [], "t2": [], "t3": []}
    prov = make_provider(mu, SIEVE_N, None)
    for n in ns:
        r = scan_n(n, prov)
        if r is None: continue
        res.append(r)
        for k in ("t0","t1","t2"):
            if not r[k]: fails[k].append(n)
        if r["t3_bad"]: fails["t3"].append((n, r["t3_bad"]))
        print(f"n={n:8d} maxidx={r['max_idx']:12d} card={r['card']:9d} cardB={r['cardB']:12.1f} "
              f"rCard={r['rCard']:.3f} L2/tgt={r['rL2']:.4f} off={r['off']:+11.1f} "
              f"budget={r['budget']:.0f} T0={r['t0']} T1={r['t1']} T2={r['t2']} T3bad={r['t3_bad']}",
              flush=True)
    # rough mu (B=20) P*-ish stress on T0
    print("--- rough mu B=20 (T0 stress) ---", flush=True)
    # build rough version of sieve
    N = SIEVE_N
    spf = np.zeros(N+1, dtype=np.int32)
    for i in range(2, int(N**0.5)+1):
        if spf[i] == 0:
            for j in range(i*i, N+1, i):
                if spf[j] == 0: spf[j] = i
    for i in range(2, N+1):
        if spf[i] == 0: spf[i] = i  # prime
    rough = mu.copy()
    for m in range(2, N+1):
        x = m
        while x > 1:
            p = spf[x]
            if p <= 20:
                rough[m] = 0; break
            while x % p == 0: x //= p
    prov_r = make_provider(rough, N, None)
    rough_res = []; rough_fails = []
    for n in [1024, 4096, 16384, 65536, 262144, 1000000]:
        r = scan_n(n, prov_r)
        if r is None: continue
        rough_res.append(r)
        print(f"  rough n={n:8d} L2/tgt={r['rL2']:.4f} T0={r['t0']} off={r['off']:+11.1f}", flush=True)
        if not r["t0"]: rough_fails.append(n)
    out = dict(res=res, fails={k:v for k,v in fails.items()}, rough_fails=rough_fails,
               rough_res=[{k:v for k,v in r.items() if k in ('n','rL2','t0','off','budget')} for r in rough_res])
    Path("exp9_fiberL2_results.json").write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("FAILS:", {k:v for k,v in fails.items() if v}, "rough_fails:", rough_fails, flush=True)

if __name__ == "__main__":
    main()
