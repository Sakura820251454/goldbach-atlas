#!/usr/bin/env python3
"""POC: roomCheck fine-step certificate cost on [1e13, 1e13+WIN].

Measures:
1) per-step segmented sieve for Δψ (log-sum) time
2) roomCheckUp integer u construction + self-check
3) extrapolation to full [1e13, 1e14]

Constants match Taska94 roomCheckUp. No Lean required.
"""
from __future__ import annotations

import math
import sys
import time
from dataclasses import dataclass

sys.stdout.reconfigure(encoding="utf-8")

# ---- Taska94 constants ----
GRID_SCALE = 1048576  # 2^20
GUARD_CONST_SQ = 9715284743028736  # (2*gridScale*47)^2
TWO_GS = 2 * GRID_SCALE  # 2097152


def room_check_up(a: int, u: int) -> bool:
    """Exact Lean roomCheckUp a u = true."""
    rhs = TWO_GS * a
    if u <= rhs:
        return True
    d = (u - rhs) * 50
    return d * d <= a * GUARD_CONST_SQ


def max_u_for_room(a: int) -> int:
    """Largest u with roomCheckUp a u = true."""
    rhs = TWO_GS * a
    d_max = math.isqrt(a * GUARD_CONST_SQ) // 50
    while d_max > 0 and (d_max * 50) ** 2 > a * GUARD_CONST_SQ:
        d_max -= 1
    return rhs + d_max


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    s = bytearray(b"\x01") * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            step = i
            start = i * i
            s[start : n + 1 : step] = b"\x00" * (((n - start) // step) + 1)
    return [i for i in range(2, n + 1) if s[i]]


def delta_psi(lo: int, hi: int, small_primes: list[int]) -> float:
    """Sum log p for all p^k in (lo, hi]. Exact for ranges with hi ~ 1e13."""
    if hi <= lo:
        return 0.0
    total = 0.0
    start = max(2, lo + 1)
    length = hi - start + 1
    if length <= 0:
        return 0.0
    seg = bytearray(b"\x01") * length  # seg[i] <-> start+i
    limit = int(hi**0.5) + 1
    for p in small_primes:
        if p > limit:
            break
        first = ((start + p - 1) // p) * p
        if first < p * p:
            first = p * p
        if first > hi:
            continue
        # slice-assign zeros (much faster than per-element loop)
        idx0 = first - start
        step = p
        # bytearray slice with step: use memoryview trick via loop of slices
        # CPython: seg[idx0::step] = b'\x00' * len
        sl = seg[idx0::step]
        seg[idx0::step] = b"\x00" * len(sl)
    # sum log of primes in (lo, hi]
    # fast path: iterate only marked positions
    # use int.from_bytes? still need per-prime log — collect primes first
    # For speed: walk seg in chunks with find
    pos = 0
    while pos < length:
        if seg[pos]:
            x = start + pos
            if x > lo:
                total += math.log(x)
            pos += 1
        else:
            # skip run of zeros
            nxt = seg.find(b"\x01", pos)
            if nxt < 0:
                break
            pos = nxt
    # prime powers p^k, k>=2, in (lo, hi]
    for p in small_primes:
        if p < 2:
            continue
        pp = p * p
        while pp <= hi:
            if pp > lo:
                total += math.log(p)
            if pp > hi // p:
                break
            pp *= p
    return total


@dataclass
class Step:
    a: int
    b: int
    u: int
    room_ok: bool
    dpsi: float
    gen_s: float


def run_poc(win_lo: int, win_hi: int, frac: float = 0.5, log_every: int = 20) -> list[Step]:
    """Cover [win_lo, win_hi] with width = frac * 0.94 * sqrt(a)."""
    t_start = time.perf_counter()
    t0 = time.perf_counter()
    sp = primes_up_to(int(math.isqrt(win_hi)) + 100)
    t_sieve_base = time.perf_counter() - t0
    print(f"[init] primes<=sqrt(hi)={len(sp)}  time={t_sieve_base:.3f}s", flush=True)

    steps: list[Step] = []
    a = win_lo
    n = 0
    while a < win_hi:
        t1 = time.perf_counter()
        width = max(1, int(frac * 0.94 * math.sqrt(a)))
        b = min(a + width, win_hi)
        dpsi = delta_psi(a, b, sp)
        u_room = max_u_for_room(a)
        # Leading-term check: psi(b) ~ b fits in room U_max = max_u/(2gs)
        psi_approx_b = b
        u_approx = math.ceil(TWO_GS * psi_approx_b)
        room_approx = room_check_up(a, u_approx)
        # Also check room allows the max u itself (sanity)
        room_maxu = room_check_up(a, u_room)
        gen_s = time.perf_counter() - t1
        st = Step(a=a, b=b, u=u_room, room_ok=room_approx and room_maxu, dpsi=dpsi, gen_s=gen_s)
        steps.append(st)
        n += 1
        if n % log_every == 0 or n <= 3:
            print(
                f"  step[{n}] a={a} b={b} w={b-a} dpsi={dpsi:.6f} "
                f"room_approx={room_approx} room_maxu={room_maxu} gen={gen_s*1000:.2f}ms",
                flush=True,
            )
        a = b
    total = time.perf_counter() - t_start
    print(
        f"[done] steps={len(steps)} total={total:.3f}s "
        f"avg={1000*total/max(1,len(steps)):.2f}ms/step",
        flush=True,
    )
    return steps


def extrapolate(steps: list[Step], lo: int, hi: int) -> None:
    if not steps:
        return
    avg_w = sum(s.b - s.a for s in steps) / len(steps)
    avg_t = sum(s.gen_s for s in steps) / len(steps)
    total_w = hi - lo
    est_n = int(total_w / avg_w) if avg_w else 0
    est_t = est_n * avg_t
    bytes_raw = est_n * 60
    bytes_lean = est_n * 120
    print("\n=== EXTRAPOLATION ===")
    print(f"  measured window: {steps[0].a}..{steps[-1].b}  steps={len(steps)}")
    print(f"  avg width={avg_w:.1f}  avg gen={avg_t*1000:.2f}ms")
    print(f"  target [{lo},{hi}] width={total_w}")
    print(f"  est steps={est_n:,}")
    print(f"  est gen time={est_t/3600:.2f} h  ({est_t/86400:.3f} d)")
    print(f"  est raw cert~={bytes_raw/1e6:.1f} MB   lean lines~={bytes_lean/1e6:.1f} MB")
    print(f"  vs W11b 2MB / ~2e5 steps -> ratio steps={est_n/2e5:.1f}x")


def main() -> None:
    # Larger window + smaller frac so we get enough steps to time reliably.
    # max room width @1e13 ~ 2.97e6; frac=0.1 => ~2.97e5 per step,
    # 2e7 window => ~67 steps.
    WIN_LO = 10**13
    WIN_HI = 10**13 + 2 * 10**7
    FRAC = 0.1
    print(f"POC window [{WIN_LO}, {WIN_HI}]  frac={FRAC} of room max", flush=True)
    steps = run_poc(WIN_LO, WIN_HI, frac=FRAC, log_every=10)
    ok = sum(1 for s in steps if s.room_ok)
    print(f"\nroom_approx pass: {ok}/{len(steps)}")
    if steps and ok < len(steps):
        bad = next(s for s in steps if not s.room_ok)
        print(
            f"  first fail a={bad.a} b={bad.b} w={bad.b-bad.a} "
            f"maxw={0.94*math.sqrt(bad.a):.0f}"
        )
    extrapolate(steps, 10**13, 10**14)
    out = r"D:\AIproject\goldbach\goldbach-work\poc\steps_1e13_2e7.tsv"
    with open(out, "w", encoding="utf-8") as f:
        f.write("a\tb\twidth\tu\troom_ok\tdpsi\tgen_ms\n")
        for s in steps:
            f.write(
                f"{s.a}\t{s.b}\t{s.b-s.a}\t{s.u}\t{int(s.room_ok)}\t"
                f"{s.dpsi:.9f}\t{s.gen_s*1000:.3f}\n"
            )
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
