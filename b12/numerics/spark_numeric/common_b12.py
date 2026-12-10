# -*- coding: utf-8 -*-
"""Shared helpers for b12 longLongPair spark numeric experiments.

Cuts mirror FrontierType2B2B3ShortStep / B12BilateralShortStep:
  Ucut  = floor(n^(1/16))
  B1cut = floor(n^(1/4))
  B2cut = floor(n^(1/3))
  Hcut  = 256 * B2cut * log2(n+2)^2
  bigStep = Ucut * floor(n^(111/256))   # ~ n^(127/256)
Deep arc D = complement of wide(n, B2cut, Hcut).
"""
from __future__ import annotations

import math
from typing import List, Tuple

import numpy as np


def ucut(n: int) -> int:
    return int(math.floor(n ** (1.0 / 16.0)))


def b1cut(n: int) -> int:
    return int(math.floor(n ** (0.25)))


def b2cut(n: int) -> int:
    return int(math.floor(n ** (1.0 / 3.0)))


def hcut(n: int) -> int:
    # Nat.log 2 (n+2) in Lean = floor(log2(n+2)); use real log2 for smooth toy
    return int(256 * b2cut(n) * (math.log2(n + 2) ** 2))


def big_step(n: int) -> int:
    return max(1, ucut(n) * int(math.floor(n ** (111.0 / 256.0))))


def mobius_sieve(N: int) -> np.ndarray:
    """μ(0..N) via linear-ish sieve (N small enough for spark runs)."""
    mu = np.ones(N + 1, dtype=np.int8)
    is_comp = np.zeros(N + 1, dtype=bool)
    primes: List[int] = []
    mu[0] = 0
    for i in range(2, N + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > N:
                break
            is_comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                break
            else:
                mu[ip] = -mu[i]
    return mu


def is_wide(t: float, n: int, B: int, H: int, max_q: int | None = None) -> bool:
    """Membership in wide(n,B,H): ∃ q≤B, a≤q, gcd(a,q)=1, |t-a/q| ≤ H/(q n)."""
    if max_q is None:
        max_q = B
    Hf = float(H)
    nf = float(n)
    for q in range(1, max_q + 1):
        width = Hf / (q * nf)
        # nearest a/q to t
        a = int(round(t * q))
        # check a-1,a,a+1
        for da in (-1, 0, 1):
            aa = a + da
            if aa < 1 or aa > q:
                continue
            if math.gcd(aa, q) != 1:
                continue
            if abs(t - aa / q) <= width:
                return True
    return False


def sample_deep_arcs(
    n: int,
    n_samples: int,
    rng: np.random.Generator,
    B: int | None = None,
    H: int | None = None,
    max_q_probe: int | None = None,
    max_tries: int = 40,
) -> np.ndarray:
    """Rejection-sample t ∈ (0,1) outside wide(n,B,H)."""
    if B is None:
        B = b2cut(n)
    if H is None:
        H = hcut(n)
    if max_q_probe is None:
        # full B can be expensive; probe up to min(B, 64) for spark speed
        max_q_probe = min(B, 64)
    out: List[float] = []
    tries = 0
    while len(out) < n_samples and tries < max_tries * n_samples:
        tries += 1
        t = float(rng.random())
        if t <= 0.0 or t >= 1.0:
            continue
        if not is_wide(t, n, B, H, max_q=max_q_probe):
            out.append(t)
    if not out:
        # fallback: midpoints of coarse grid far from 0,1
        out = [0.5 + 0.4 * (i + 1) / (n_samples + 1) for i in range(n_samples)]
    return np.array(out[:n_samples], dtype=np.float64)


def phase(x: np.ndarray | float) -> np.ndarray:
    return np.exp(2j * np.pi * np.asarray(x, dtype=np.float64))


def wave_sum(u: int, l: int, r: int, t: float) -> complex:
    """wave u l r t = Σ_{h=l+1..r} phase(u*h*t)  (Lean: Ioc l r)."""
    if r <= l:
        return 0j
    hs = np.arange(l + 1, r + 1, dtype=np.float64)
    return complex(np.sum(phase(u * hs * t)))


def fit_power_law(xs: np.ndarray, ys: np.ndarray) -> Tuple[float, float]:
    """log y ≈ alpha log x + beta; return (alpha, beta). ys>0."""
    lx = np.log(xs)
    ly = np.log(np.maximum(ys, 1e-300))
    A = np.vstack([lx, np.ones_like(lx)]).T
    coef, *_ = np.linalg.lstsq(A, ly, rcond=None)
    return float(coef[0]), float(coef[1])


def g_theory(n: int) -> dict:
    """Budget reference exponents for structure B."""
    G = big_step(n)
    return {
        "n": n,
        "Ucut": ucut(n),
        "B1cut": b1cut(n),
        "B2cut": b2cut(n),
        "Hcut": hcut(n),
        "bigStep": G,
        "sqrtG": math.sqrt(G),
        "G34": G ** 0.75,
        # need per-factor |Σ| ≤ n^{0.252} roughly when cost = G·|Σ1|·|Σ2|
        "need_per_factor": n ** 0.252,
        "margin_vs_need": (n ** 0.252) / max(math.sqrt(G), 1e-30),
    }
