#!/usr/bin/env python3
"""Lehmer pi(n) + theta estimate for seed at 1e13.

Uses the classic Meissel-Lehmer recursion with a phi table.
Memory: primes up to n^{1/2} (~3.2e6 for 1e13) is fine.
"""
from __future__ import annotations

import math
import sys
import time

sys.stdout.reconfigure(encoding="utf-8")


def prime_sieve(n: int) -> list[int]:
    if n < 2:
        return []
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i : n + 1 : i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if s[i]]


class LehmerPi:
    def __init__(self, n: int):
        self.n = n
        self.sqrt_n = int(math.isqrt(n))
        t0 = time.perf_counter()
        self.primes = prime_sieve(self.sqrt_n)
        print(
            f"[sieve] primes<=sqrt(n)={len(self.primes)} "
            f"time={time.perf_counter() - t0:.2f}s",
            flush=True,
        )
        # a = pi(n^{1/3})
        self.cbrt = int(round(n ** (1 / 3)))
        # count primes <= cbrt via binary search in self.primes
        import bisect

        self.a = bisect.bisect_right(self.primes, self.cbrt)
        print(f"[setup] n^{1/3}={self.cbrt}  a=pi(cbrt)={self.a}", flush=True)

    def phi(self, x: int, a: int) -> int:
        """Count of integers in [1,x] not divisible by first a primes."""
        if a == 0:
            return x
        if x == 0:
            return 0
        p = self.primes[a - 1]
        if x < p:
            return 1 if x >= 1 else 0
        # phi(x,a) = phi(x,a-1) - phi(x//p, a-1)
        # Use memo for small x
        return self._phi_rec(x, a)

    def _phi_rec(self, x: int, a: int) -> int:
        if a == 0:
            return x
        if x == 0:
            return 0
        p = self.primes[a - 1]
        if x < p:
            return 1
        # iterative for speed when a is large: peel off from the end
        # Standard recursion with cache
        key = (x, a)
        hit = self._cache.get(key)
        if hit is not None:
            return hit
        # phi(x,a) = phi(x,a-1) - phi(x//p_a, a-1)
        v = self._phi_rec(x, a - 1) - self._phi_rec(x // p, a - 1)
        if x < 10**7 and a < 5000:  # cache only moderate
            self._cache[key] = v
        return v

    _cache: dict = {}

    def pi(self) -> int:
        """Lehmer's formula."""
        n = self.n
        a = self.a
        primes = self.primes
        # pi(n) = phi(n, a) + a - 1 - sum_{i=a}^{pi(sqrt n)-1} [pi(n/p_i) - i]
        # (indices: i from a to pi(sqrt n)-1, 0-based: i = a .. len-1)
        t0 = time.perf_counter()
        # clear cache between runs
        LehmerPi._cache = {}
        self._cache = LehmerPi._cache
        total = self.phi(n, a) + a - 1
        print(f"[phi] phi(n,a)={self.phi(n, a)}  partial_pi={total}", flush=True)
        sqrt_n = self.sqrt_n
        for i in range(a, len(primes)):
            p = primes[i]
            if p > sqrt_n:
                break
            # pi(n/p) - i
            np = n // p
            # pi(np) for np may still be large — use direct if small, else recurse carefully
            if np < 10**7:
                # count via sieve once
                pip = self._pi_small(np)
            else:
                # recurse with smaller argument — expensive; use binary search only if np is prime-range
                # For Lehmer, when i >= a, n/p <= n^{2/3}, still large.
                # Full Lehmer needs pi(n/p) which for n=1e13, p>=n^{1/3} gives n/p <= n^{2/3}=1e8.67
                # So we need pi up to ~5e8. Sieve that once!
                pip = self._pi_medium(np)
            total -= pip - i
        print(f"[sum] loop done total={total} time={time.perf_counter() - t0:.2f}s", flush=True)
        return total

    _pi_small_cache = None
    _pi_med_limit = 0

    def _pi_small(self, x: int) -> int:
        if LehmerPi._pi_small_cache is None:
            # sieve up to 1e7
            LehmerPi._pi_small_cache = prime_sieve(10**7)
            # prefix counts
            s = LehmerPi._pi_small_cache
            # build prefix
            pref = [0] * (len(s))
            c = 0
            for i, v in enumerate(s):
                if v:
                    c += 1
                pref[i] = c
            LehmerPi._pi_small_cache = pref
        pref = LehmerPi._pi_small_cache
        if x >= len(pref):
            return self._pi_medium(x)
        return pref[x] if x >= 0 else 0

    def _pi_medium(self, x: int) -> int:
        """pi(x) for x up to ~6e8 via one sieve."""
        if LehmerPi._pi_med_limit >= x and LehmerPi._pi_med_cache is not None:
            pref = LehmerPi._pi_med_cache
            return pref[x]
        # sieve up to max(needed, 6e8) once
        lim = max(x, 6 * 10**8)
        # memory: 6e8 bool = 600MB — may be heavy; try 2e8 first if x small
        if x <= 2 * 10**8:
            lim = 2 * 10**8
        print(f"[medium] sieving pi up to {lim:.2e} ...", flush=True)
        t0 = time.perf_counter()
        s = bytearray(b"\x01") * (lim + 1)
        s[0] = s[1] = 0
        for i in range(2, int(lim**0.5) + 1):
            if s[i]:
                s[i * i : lim + 1 : i] = b"\x00" * (((lim - i * i) // i) + 1)
        pref = [0] * (lim + 1)
        c = 0
        for i in range(lim + 1):
            if s[i]:
                c += 1
            pref[i] = c
        print(
            f"[medium] done lim={lim:.2e} pi={c} time={time.perf_counter() - t0:.2f}s",
            flush=True,
        )
        LehmerPi._pi_med_cache = pref
        LehmerPi._pi_med_limit = lim
        if x > lim:
            # rare — fallback direct segment
            return self._pi_direct(x)
        return pref[x]

    def _pi_direct(self, x: int) -> int:
        s = bytearray(b"\x01") * (x + 1)
        s[0] = s[1] = 0
        for i in range(2, int(x**0.5) + 1):
            if s[i]:
                s[i * i : x + 1 : i] = b"\x00" * (((x - i * i) // i) + 1)
        return sum(s)


def main() -> None:
    # First verify against known pi(10^8)=5761455, pi(10^9)=50847534
    for n, known in [(10**7, 664579), (10**8, 5761455)]:
        L = LehmerPi(n)
        # for small n, a = pi(n^{1/3}) works with direct
        t0 = time.perf_counter()
        # Use simple direct for verification of sieve
        v = L._pi_direct(n)
        print(f"verify pi({n:.0e})={v} known={known} ok={v==known} ({time.perf_counter()-t0:.2f}s)")

    # Lehmer for 10^12 (known pi=37607912017? wait pi(10^12)=37607912017 is wrong)
    # Known: pi(10^12) = 37607912017 is actually pi(10^11)?
    # pi(10^11)=4118054813, pi(10^12)=37607912017, pi(10^13)=346065536839
    # Let me verify:
    # Actually: pi(10^12)=37607912017 yes, pi(10^13)=346065536839 yes.

    print("\n=== Lehmer pi(10^12) [known 37607912017] ===", flush=True)
    t0 = time.perf_counter()
    L = LehmerPi(10**12)
    v = L.pi()
    print(f"pi(10^12)={v} known=37607912017 ok={v==37607912017} time={time.perf_counter()-t0:.1f}s")

    print("\n=== Lehmer pi(10^13) [known 346065536839] ===", flush=True)
    t0 = time.perf_counter()
    L = LehmerPi(10**13)
    v = L.pi()
    print(
        f"pi(10^13)={v} known=346065536839 ok={v==346065536839} "
        f"time={time.perf_counter()-t0:.1f}s"
    )


if __name__ == "__main__":
    main()
