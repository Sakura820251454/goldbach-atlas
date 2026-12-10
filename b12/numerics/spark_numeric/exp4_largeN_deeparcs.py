# -*- coding: utf-8 -*-
"""Exp4: large-n where deep arc D = wide^c is NONEMPTY (n ≳ 2.5e8).

Answers:
  (phys①) confirm empty-D regime end; resonance vs artifact on real D
  (crazy C) L² / Parseval audit: full-period Fourier coeff at n vs deep-arc integral
  (crazy A) β_q: mass per denominator q on deep arcs; Σ c_q(n) β_q vs longLong proxy
  (crazy B) random-sign variance vs μ variance on same kernel
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_b12 import (  # noqa: E402
    b1cut,
    b2cut,
    big_step,
    fit_power_law,
    hcut,
    is_wide,
    mobius_sieve,
    phase,
    ucut,
    wave_sum,
)


def deep_accept(n: int, n_try: int, rng: np.random.Generator) -> float:
    B, H = b2cut(n), hcut(n)
    mq = min(B, 64)
    acc = 0
    for _ in range(n_try):
        t = float(rng.random())
        if not is_wide(t, n, B, H, max_q=mq):
            acc += 1
    return acc / n_try


def long_atoms(n: int, lo: int, hi: int, S: int, mu: np.ndarray, cap: int = 2500):
    """Long atoms: step=a*s > bigStep. S is an UPPER cap on s (Lean uses S=n).

    Critical: s must start above bigStep/a, otherwise left band (a≤B1) has
    zero long atoms when B1·S_cap < bigStep (the bug that emptied nL).
    """
    M, U = big_step(n), ucut(n)
    items = []
    for a in range(lo + 1, hi + 1):
        if a >= len(mu):
            break
        s_min = M // a + 1  # smallest s with a*s > M
        s_max = min(S, n, len(mu) - 1)
        for s in range(max(1, s_min), s_max + 1):
            step = a * s
            if step <= M:
                continue
            r = n // step
            l = U // s
            if r <= l:
                continue
            w = float(mu[a]) * float(mu[s])
            if w == 0.0:
                continue
            items.append((a, s, step, l, r, w))
    if len(items) > cap:
        rng = np.random.default_rng(4242 + n)
        idx = rng.choice(len(items), size=cap, replace=False)
        items = [items[i] for i in idx]
    return items


def weight_stats(items) -> dict:
    ws = np.array([abs(w) for *_rest, w in [(i[0], i[1], i[2], i[3], i[4], i[5]) for i in items]] or [0.0])
    # items tuples: a,s,step,l,r,w
    ws = np.array([abs(it[5]) for it in items], dtype=float) if items else np.array([0.0])
    s1 = float(ws.sum())
    s2 = float((ws ** 2).sum())
    return {
        "N": len(items),
        "sum_abs": s1,
        "sum_sq": s2,
        "ratio_sq_over_abs2": (s2 / (s1 ** 2)) if s1 > 0 else float("nan"),
        # effective support size
        "n_eff": (s1 ** 2 / s2) if s2 > 0 else float("nan"),
    }


def full_period_coeff_n(left, right, n: int) -> complex:
    """Fourier coeff of W_L·W_R at frequency n on [0,1]:
    Σ_{ω+ν=n} c_ω d_ν, building freq→amp maps (subsample h,k)."""
    def fmap(items, h_cap=12):
        # freq -> amp
        m = {}
        for a, s, step, l, r, w in items:
            for h in range(l + 1, min(r, l + h_cap) + 1):
                freq = step * h
                m[freq] = m.get(freq, 0j) + w * 1.0  # wave term e(step*h*t), amp=w
        return m

    FL, FR = fmap(left), fmap(right)
    acc = 0j
    for w, amp in FL.items():
        nu = n - w
        if nu in FR:
            acc += amp * FR[nu]
    # Note: true wave sums h over full (l,r]; h_cap undercounts.
    # Also missing that each atom's wave is geometric — full sum would add all h.
    return acc, len(FL), len(FR)


def full_coeff_full_h(left, right, n: int, max_terms=5_000_000) -> complex:
    """Exact-in-h Fourier coeff at n: for each left freq uh, need v k = n-uh."""
    # Build right index: for each (step_r, k) with k in (l,r], freq=step_r*k
    # Group right by frequency — can be large; cap total right terms.
    from collections import defaultdict

    right_by_freq = defaultdict(complex)
    terms = 0
    for a, s, step, l, r, w in right:
        for k in range(l + 1, r + 1):
            right_by_freq[step * k] += w
            terms += 1
            if terms > max_terms:
                break
        if terms > max_terms:
            break

    acc = 0j
    terms_l = 0
    for a, s, step, l, r, w in left:
        for h in range(l + 1, r + 1):
            freq = step * h
            need = n - freq
            if need in right_by_freq:
                acc += w * right_by_freq[need]
            terms_l += 1
            if terms_l > max_terms:
                break
        if terms_l > max_terms:
            break
    return acc


def deep_integral_proxy(
    left, right, n: int, n_t: int, rng: np.random.Generator, max_q: int
) -> dict:
    B, H = b2cut(n), hcut(n)
    ts = []
    tries = 0
    while len(ts) < n_t and tries < n_t * 80:
        tries += 1
        t = float(rng.random())
        if not is_wide(t, n, B, H, max_q=max_q):
            ts.append(t)
    if not ts:
        return {"empty_D": True, "tries": tries}
    vals = []
    for t in ts:
        wl = 0j
        for _a, _s, step, l, r, w in left:
            wl += w * wave_sum(step, l, r, t)
        wr = 0j
        for _a, _s, step, l, r, w in right:
            wr += w * wave_sum(step, l, r, t)
        vals.append(wl * wr * phase(-n * t))
    vals = np.array(vals)
    # If D has measure μ_D, ∫_D f ≈ μ_D * E[f|D].
    # We don't know μ_D exactly; report E[f|D] and accept_rate as μ_D proxy.
    return {
        "empty_D": False,
        "accept_rate": len(ts) / tries if tries else 0.0,
        "abs_mean_D": float(abs(np.mean(vals))),
        "rms_D": float(np.sqrt(np.mean(np.abs(vals) ** 2))),
        "n_t": len(ts),
        "tries": tries,
    }


def beta_q_mass(left, right, n: int, q_list, n_samples: int, rng) -> dict:
    """β_q ≈ empirical mass of integrand samples near rationals a/q (wide cores)
    — for deep-arc story we want mass on deep arcs vs near each q.

    Simpler proxy: fraction of random t within H/(q n) of some a/q (i.e. wide
    contribution attributable to denominator q), times mean |integrand| there.
    """
    B, H = b2cut(n), hcut(n)
    out = {}
    # sample t, label by smallest q that covers (if any)
    cover_count = {q: 0 for q in q_list}
    deep_count = 0
    abs_sum_cover = {q: 0.0 for q in q_list}
    abs_sum_deep = 0.0
    n_try = n_samples
    for _ in range(n_try):
        t = float(rng.random())
        hit_q = None
        for q in q_list:
            if q > B:
                continue
            width = H / (q * n)
            a = int(round(t * q))
            for da in (-1, 0, 1):
                aa = a + da
                if 1 <= aa <= q and math.gcd(aa, q) == 1 and abs(t - aa / q) <= width:
                    hit_q = q
                    break
            if hit_q:
                break
        # cheap integrand: one wave each side (subsample atoms)
        wl = 0j
        for it in left[:: max(1, len(left) // 40)]:
            wl += it[5] * wave_sum(it[2], it[3], it[4], t)
        wr = 0j
        for it in right[:: max(1, len(right) // 40)]:
            wr += it[5] * wave_sum(it[2], it[3], it[4], t)
        val = abs(wl * wr)
        if hit_q is None:
            deep_count += 1
            abs_sum_deep += val
        else:
            cover_count[hit_q] += 1
            abs_sum_cover[hit_q] += val
    for q in q_list:
        c = cover_count[q]
        out[f"q={q}"] = {
            "count": c,
            "freq": c / n_try,
            "mean_abs_integrand": (abs_sum_cover[q] / c) if c else 0.0,
            "mass_proxy": abs_sum_cover[q] / n_try,
        }
    out["deep"] = {
        "count": deep_count,
        "freq": deep_count / n_try,
        "mean_abs_integrand": (abs_sum_deep / deep_count) if deep_count else 0.0,
        "mass_proxy": abs_sum_deep / n_try,
    }
    # Ramanujan c_q(n) = gcd(q,n) for reference
    out["c_q_n"] = {f"q={q}": math.gcd(q, n) for q in q_list}
    return out


def random_vs_mu_var(left, right, n: int, n_trials: int, rng) -> dict:
    """Same frequency kernel: variance of Σ_{ω+ν=n} α β with μ-weights vs random ±1."""
    from collections import defaultdict

    def build(items, h_cap=10):
        m = defaultdict(complex)
        for a, s, step, l, r, w in items:
            for h in range(l + 1, min(r, l + h_cap) + 1):
                m[step * h] += w
        return dict(m)

    FL, FR = build(left), build(right)
    # kernel pairs
    pairs = []
    for w, ampL in FL.items():
        nu = n - w
        if nu in FR:
            pairs.append((ampL, FR[nu]))
    if not pairs:
        return {"n_pairs": 0}

    mu_vals = np.array([p[0] for p in pairs])
    mu_vals_r = np.array([p[1] for p in pairs])
    q_mu = float(np.abs(np.sum(mu_vals * mu_vals_r)))
    # random signs on underlying atom weights: simulate by random ± on pair amps
    samples = []
    for _ in range(n_trials):
        eps1 = rng.choice([-1.0, 1.0], size=len(pairs))
        eps2 = rng.choice([-1.0, 1.0], size=len(pairs))
        samples.append(abs(np.sum(eps1 * mu_vals * eps2 * mu_vals_r)))
    samples = np.array(samples)
    return {
        "n_pairs": len(pairs),
        "q_mu": q_mu,
        "q_rand_mean": float(samples.mean()),
        "q_rand_sd": float(samples.std()),
        "q_rand_p95": float(np.quantile(samples, 0.95)),
        "ratio_mu_over_rand_mean": q_mu / samples.mean() if samples.mean() > 0 else float("nan"),
        "ratio_mu_over_rand_p95": q_mu / float(np.quantile(samples, 0.95))
        if np.quantile(samples, 0.95) > 0
        else float("nan"),
    }


def main() -> None:
    rng = np.random.default_rng(20261209)
    # n where D nonempty: ~2.5e8 first H/n<0.5; use 1e9, 3e9, 1e10, 3e10
    ns = [10**9, 3 * 10**9, 10**10, 3 * 10**10]
    results = {"per_n": [], "fits": {}}

    print("=== Exp4: large-n deep-arc regime ===", flush=True)
    for n in ns:
        n = int(n)
        U0, B10, B20 = ucut(n), b1cut(n), b2cut(n)
        M0 = big_step(n)
        # s must reach above bigStep/a for left band (a≤B1): s ≳ M/B1
        # cap S for runtime; sieve μ up to max(B2, S)
        S = int(min(n, max(4096, 4 * (M0 // max(B10, 1) + 1))))
        S = min(S, 20000)
        need = max(B20, S, 100) + 10
        # don't sieve past ~2e6 (runtime); s beyond that is rare after cap
        need = min(need, 2_000_000)
        mu = mobius_sieve(need)

        U, B1, B2, H, M = ucut(n), b1cut(n), b2cut(n), hcut(n), big_step(n)
        left = long_atoms(n, U, B1, S, mu)
        right = long_atoms(n, B1, B2, S, mu)

        acc = deep_accept(n, 2000, rng)
        deep = deep_integral_proxy(left, right, n, 20, rng, max_q=min(B2, 64))
        wl_s = weight_stats(left)
        wr_s = weight_stats(right)

        # full coeff (capped)
        coeff = full_coeff_full_h(left, right, n, max_terms=2_000_000)

        # β_q for a few q dividing-ish range
        q_list = [q for q in range(max(2, B2 // 4), B2 + 1) if q <= B2][:12]
        # prefer q | n
        q_div = [q for q in q_list if n % q == 0]
        q_nd = [q for q in q_list if n % q != 0][:6]
        beta = beta_q_mass(left, right, n, sorted(set(q_div + q_nd)) or q_list, 80, rng)

        rv = random_vs_mu_var(left, right, n, 200, rng)

        row = {
            "n": n,
            "Ucut": U,
            "B1": B1,
            "B2": B2,
            "H": H,
            "bigStep": M,
            "H_over_n": H / n,
            "accept_rate": acc,
            "deep": deep,
            "left_weights": wl_s,
            "right_weights": wr_s,
            "full_coeff_abs": abs(coeff),
            "full_coeff_over_n": abs(coeff) / n,
            "beta_q": beta,
            "random_vs_mu": rv,
            # C audit numbers
            "CS_bound_full": math.sqrt(wl_s["sum_sq"] * wr_s["sum_sq"]),
            "CS_bound_over_n": math.sqrt(wl_s["sum_sq"] * wr_s["sum_sq"]) / n,
        }
        results["per_n"].append(row)

        print(
            f"n={n:.0e}  H/n={row['H_over_n']:.4f}  acc={acc:.4f}  "
            f"D_empty={deep.get('empty_D')}  "
            f"|coeff|/n={row['full_coeff_over_n']:.4e}  "
            f"CS/n={row['CS_bound_over_n']:.4e}  "
            f"nL={wl_s['N']} nR={wr_s['N']}  "
            f"ratio_sq_L={wl_s['ratio_sq_over_abs2']:.4f}",
            flush=True,
        )
        if not deep.get("empty_D"):
            print(
                f"   deep |mean|={deep['abs_mean_D']:.4e}  "
                f"rms={deep['rms_D']:.4e}  accept={deep['accept_rate']:.4f}",
                flush=True,
            )
        if rv.get("n_pairs", 0) > 0:
            print(
                f"   μ Q={rv['q_mu']:.4e}  rand mean={rv['q_rand_mean']:.4e}  "
                f"μ/rand={rv['ratio_mu_over_rand_mean']:.4f}  "
                f"μ/rand_p95={rv['ratio_mu_over_rand_p95']:.4f}",
                flush=True,
            )
        # deep vs cover mass
        if "deep" in beta:
            print(
                f"   deep mass_proxy={beta['deep']['mass_proxy']:.4e} "
                f"freq={beta['deep']['freq']:.4f}",
                flush=True,
            )
            for k, v in beta.items():
                if k.startswith("q=") and v["count"] > 0:
                    print(
                        f"   {k}: freq={v['freq']:.4f} mass={v['mass_proxy']:.4e} "
                        f"c_q(n)={beta.get('c_q_n', {}).get(k, '?')}",
                        flush=True,
                    )

    out = Path(__file__).resolve().parent / "exp4_largeN_results.json"
    out.write_text(json.dumps(results, indent=2, default=str), encoding="utf-8")
    print(f"wrote {out}", flush=True)

    # verdicts
    print("\n=== verdicts ===", flush=True)
    print(
        "C (Parseval 'cheap'): CS_bound = √(Σw1² Σw2²); "
        "true |∫_D| must be ≤ μ_D·sup but full coeff is Σ_{ω+ν=n}. "
        "Deep-arc indicator breaks full-period Parseval — compare full_coeff vs deep integral.",
        flush=True,
    )
    for row in results["per_n"]:
        d = row["deep"]
        if d.get("empty_D"):
            print(f"n={row['n']:.0e}: D empty — longLong=0 trivially", flush=True)
        else:
            print(
                f"n={row['n']:.0e}: |full_coeff|/n={row['full_coeff_over_n']:.3e}  "
                f"deep|mean|/n={d['abs_mean_D']/row['n']:.3e}  "
                f"CS/n={row['CS_bound_over_n']:.3e}",
                flush=True,
            )


if __name__ == "__main__":
    main()
