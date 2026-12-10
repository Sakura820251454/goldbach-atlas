#!/usr/bin/env python3
"""Assemble ε=0.008 / 10^12 generalization chain from Task647b6b0."""
from pathlib import Path

SRC = Path(r"D:\AIproject\goldbach\research_local\mertens\Task647b6b0fc8cb8af726d26c3b.lean")
lines = SRC.read_text(encoding="utf-8", errors="replace").splitlines(True)


def grab(a: int, b: int) -> str:
    """1-based inclusive start, exclusive end."""
    return "".join(lines[a - 1 : b - 1])


helpers = grab(27, 59)
odd_block = grab(397, 554)
abel = grab(554, 586)
odd_five = grab(736, 778)
int_sqrt = grab(796, 875)
psi_lower = grab(1055, 1081)

log_sqrt = r"""private lemma log_bounds {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) : 27 ≤ Real.log x ∧ Real.log x ≤ 35 := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le hx
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)) hx
  have hhigh := Real.log_le_log hx0 hhi
  rw [Real.log_pow] at hlow hhigh
  norm_num only [Nat.cast_ofNat] at hlow hhigh
  constructor <;> linarith only [hlow, hhigh, log_ten_bounds.1, log_ten_bounds.2]

private lemma sqrt_lower {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (1000000 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num : (0 : ℝ) < 10 ^ (12 : ℕ))]
  exact (by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ 12).trans hx

"""

psi_sqrt = r"""private lemma psi_sqrt_relative {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    |Chebyshev.psi (Real.sqrt t) - Real.sqrt t| ≤ 0.008 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have ht1 : 1 < t := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have hL : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have hAlog : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 28 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.2]
  have hAexp : Real.exp ((1 / 8 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.1]
  have hAroot : (31 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (1 / 8 : ℝ) ≤ 28 / 31 := by
    calc Real.log t / t ^ (1 / 8 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 8)
            hAexp (hAexp.trans ht) ht
      _ ≤ 28 / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 28 / 31 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hroot8 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log t ≤ (28 / 31 : ℝ) * t ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hroot8).mp hratio
  have hsq8 : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hsq4 : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlogsq : (Real.log t) ^ 2 ≤ ((28 / 31 : ℝ) ^ 2) * t ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hL hlog 2
    rw [mul_pow, hsq8] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlogsq (Real.rpow_nonneg ht0.le (1 / 4 : ℝ))
  have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    norm_num
  have hschoenfeld := schoenfeld_psi_large (t := Real.sqrt t)
    ((by norm_num : (30000 : ℝ) ≤ 1000000).trans (sqrt_lower ht))
  rw [hss, Real.log_sqrt ht0.le] at hschoenfeld
  apply hschoenfeld.trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg t)
  have hconst : ((28 / 31 : ℝ) ^ 2) / (32 * Real.pi) ≤ 0.008 := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith [sq_nonneg Real.pi, hpi3]
  nlinarith only [hmul, hsq4, hpi, Real.sqrt_nonneg t, hconst]

"""

pp_bounds = r"""private lemma prime_power_bounds {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    0.992 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤
        1.008 * Real.sqrt t + 1.39 * t ^ (1 / 3 : ℝ) + t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht8 : 8 ≤ t := (by norm_num : (8 : ℝ) ≤ 10 ^ (12 : ℕ)).trans ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_sqrt_relative ht)
  have hsplit := psi_sub_theta_split ht8
  have hodd := oddTail_five_le ht2
  have htheta : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ 1.39 * t ^ (1 / 3 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0 _)).trans
      (mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg ht0 _))
  constructor
  · linarith only [hsplit, hl, Chebyshev.theta_nonneg (t ^ (1 / 3 : ℝ)), oddTail_nonneg 5 t]
  · linarith only [hsplit, hu, hodd, htheta]

"""


def retarget(src: str) -> str:
    src = src.replace("(10 : ℝ) ^ (14 : ℕ)", "(10 : ℝ) ^ (12 : ℕ)")
    src = src.replace("10 ^ (14 : ℕ)", "10 ^ (12 : ℕ)")
    src = src.replace("(10 : ℝ) ^ (13 : ℕ)", "(10 : ℝ) ^ (12 : ℕ)")
    src = src.replace("10 ^ (13 : ℕ)", "10 ^ (12 : ℕ)")
    src = src.replace("hx13", "hx12")
    src = src.replace("0.994", "0.992")
    src = src.replace("1.006", "1.008")
    src = src.replace("0.006", "0.008")
    src = src.replace("(1 / 29 : ℝ)", "(1 / 27 : ℝ)")
    src = src.replace("(0.01 / 3000000 : ℝ)", "(0.01 / 1000000 : ℝ)")
    src = src.replace(
        "by norm_num : (10 : ℝ) ^ (8 : ℕ) ≤ 10 ^ (13 : ℕ)",
        "by norm_num : (10 : ℝ) ^ (8 : ℕ) ≤ 10 ^ (12 : ℕ)",
    )
    src = src.replace(
        "(by norm_num : (10 : ℝ) ^ (13 : ℕ) ≤ 10 ^ (14 : ℕ)).trans hx",
        "(by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hx",
    )
    src = src.replace(
        "(by norm_num : (10 : ℝ) ^ (14 : ℕ) ≤ 10 ^ (14 : ℕ)).trans hx",
        "(by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hx",
    )
    src = src.replace("log_bounds hx13 hhi", "log_bounds hx12 hhi")
    src = src.replace("log_bounds hx hhi", "log_bounds hx12 hhi")
    src = src.replace("sqrt_lower hx", "sqrt_lower hx12")
    src = src.replace("psi_tail_small hx13", "psi_tail_small hx12")
    src = src.replace("psi_tail_small hx ", "psi_tail_small hx12 ")
    src = src.replace("psi_tail_small hx\n", "psi_tail_small hx12\n")
    return src


pp_end = retarget(grab(875, 900))
pp_tail = retarget(grab(900, 952))
psi_tail = retarget(grab(952, 969))
mertens_neg = retarget(grab(969, 1027))

# lower_of_endpoint: keep 647 version for [10^14,10^15]; we assemble separately

blocks = {
    "helpers": helpers,
    "odd_block": odd_block,
    "abel": abel,
    "log_sqrt": log_sqrt,
    "psi_sqrt": psi_sqrt,
    "odd_five": odd_five,
    "pp_bounds": pp_bounds,
    "int_sqrt": int_sqrt,
    "pp_end": pp_end,
    "pp_tail": pp_tail,
    "psi_tail": psi_tail,
    "mertens_neg": mertens_neg,
    "psi_lower": psi_lower,
}

for k, v in blocks.items():
    bad = []
    if k in ("pp_end", "pp_tail", "psi_tail", "mertens_neg", "psi_sqrt", "pp_bounds", "log_sqrt"):
        if "10 ^ (14" in v or "(10 : ℝ) ^ (14" in v:
            bad.append("has14")
        if "0.994" in v:
            bad.append("0.994")
    print(f"{k}: {len(v)} {bad or ''}")

# 保存
import pickle

out = Path(r"D:\AIproject\goldbach\research_local\mertens\chain_blocks.pkl")
out.write_bytes(pickle.dumps(blocks))
print("saved", out, "total", sum(len(v) for v in blocks.values()))
