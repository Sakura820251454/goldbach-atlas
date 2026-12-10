# -*- coding: utf-8 -*-
"""Insert L² dual-form assembly into B12MuSum.lean."""
from pathlib import Path

p = Path(r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12MuSum.lean")
t = p.read_text(encoding="utf-8")

# Avoid double insert
if "muSum_abs_of_fiber_L2" in t:
    print("already present")
    raise SystemExit(0)

ins = t.rfind("end B12MuSum")
if ins < 0:
    raise SystemExit("no end")

l2 = r"""
/-! ## ④a 双形之二：聚合 L²（选路修订 · 铁律 ∀n 纤维内 L² ⊢ ④）

点态 max 装配 → n^{0.65}·log²；聚合 CS 装配 → n^{0.55}·log。**双形并行**。 -/
/-- 纤维平方和（L² 质量）。 -/
def fiberL2 (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2

/-- **CS 装配（0 sorry）**：`fiberL2 ≤ n^{0.9}·log²(n+2)` ⇒ `|Σ| ≤ n^{0.55}·log(n+2)`。 -/
theorem muSum_abs_of_fiber_L2 (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hL2 : fiberL2 n ≤ (n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.55 : ℝ) * Real.log (n + 2) := by
  classical
  rw [muSum_eq_fiber_sum n]
  unfold fiberL2 at hL2
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hlog : 0 ≤ Real.log (n + 2) := by
    have hge : (1:ℝ) ≤ (n : ℝ) + 2 := by
      have : (1:ℕ) ≤ n := Nat.lt_of_lt_of_le (by norm_num) hn
      exact_mod_cast (by linarith : (1:ℕ) ≤ n + 2)
    exact Real.log_nonneg hge
  have hcard : ((Icc 1 (Mdiag n)).card : ℝ) = (Mdiag n : ℝ) := by
    simp [Nat.card_Icc]
  have houter :
      (∑ u ∈ Icc 1 (Mdiag n),
          (∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v)) ^ 2
      ≤ ((Icc 1 (Mdiag n)).card : ℝ)
        * ∑ u ∈ Icc 1 (Mdiag n),
            (∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hinner : ∀ u ∈ Icc 1 (Mdiag n),
      (∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v) ^ 2
      ≤ ((Icc 1 (Mdiag n)).card : ℝ)
        * ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2 := by
    intro u hu
    exact sq_sum_le_card_mul_sum_sq
  have hsum_inner :
      (∑ u ∈ Icc 1 (Mdiag n),
          (∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v) ^ 2)
      ≤ ∑ u ∈ Icc 1 (Mdiag n),
          (((Icc 1 (Mdiag n)).card : ℝ)
            * ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2) :=
    sum_le_sum hinner
  have hT2 :
      (∑ u ∈ Icc 1 (Mdiag n),
          (∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v)) ^ 2
      ≤ (Mdiag n : ℝ) *
          ((Mdiag n : ℝ) *
            ∑ u ∈ Icc 1 (Mdiag n),
              ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2) := by
    refine le_trans houter ?_
    rw [hcard]
    refine le_trans (mul_le_mul_of_nonneg_left hsum_inner (by positivity)) ?_
    simp only [sum_mul]
    congr 1
    funext u
    rw [hcard]
    ring
  have habs2 :
      |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| ^ 2
      = (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v) ^ 2 :=
    (sq_abs _).symm
  have hM := Mdiag_le n
  have hM2 : (Mdiag n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hM02 : (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (0.2 : ℝ) := by
    congr 1
    norm_num
  have hL2pos : 0 ≤
      ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => sq_nonneg _
  have hL2le : ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2
      ≤ (n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2 := hL2
  have hstep :
      (Mdiag n : ℝ) *
          ((Mdiag n : ℝ) *
            ∑ u ∈ Icc 1 (Mdiag n),
              ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2)
      = (Mdiag n : ℝ) ^ 2 *
          ∑ u ∈ Icc 1 (Mdiag n),
            ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2 := by
    ring
  have hx09 : (0:ℝ) ≤ (n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have hbound_sq :
      |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| ^ 2
      ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [habs2]
    refine le_trans hT2 ?_
    rw [hstep]
    refine le_trans (mul_le_mul_of_nonneg_right hM2 hL2pos) ?_
    -- (n^{0.2}) * (n^{0.9} * log²) = n^{1.1} * log²
    rw [hM02]
    have ha : (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ)
        = (n : ℝ) ^ ((0.2 : ℝ) + 0.9) := (Real.rpow_add hnpos _ _).symm
    calc (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2)
        = ((n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ)) * (Real.log (n + 2)) ^ 2 := by
          ring
      _ = (n : ℝ) ^ ((0.2 : ℝ) + 0.9) * (Real.log (n + 2)) ^ 2 := by
          rw [ha]
      _ = (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
          congr 1
          norm_num
  have hnn : 0 ≤
      |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| :=
    abs_nonneg _
  have hrhs : 0 ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have hsqrt : Real.sqrt
      |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
      ≤ Real.sqrt ((n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2) :=
    Real.sqrt_le_sqrt hbound_sq
  have hleft : Real.sqrt
      |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
      = |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| := by
    rw [Real.sqrt_eq_iff_sq_eq hnn (abs_nonneg _)]
    ring
  have hright : Real.sqrt ((n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2)
      = (n : ℝ) ^ (0.55 : ℝ) * Real.log (n + 2) := by
    have hra : ((n : ℝ) ^ (0.55 : ℝ)) ^ 2 = (n : ℝ) ^ (1.1 : ℝ) := by
      have h1 : ((n : ℝ) ^ (0.55 : ℝ)) ^ 2
          = (n : ℝ) ^ ((0.55 : ℝ) * 2) := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        ring
      rw [h1]
      congr 1
      norm_num
    rw [← hra, ← mul_pow]
    rw [Real.sqrt_mul (Real.pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
        (sq_nonneg _)]
    rw [Real.sqrt_sq_eq_abs]
    rw [abs_of_nonneg hlog]
    ring
  rw [hleft, hright] at hsqrt
  exact hsqrt

end B12MuSum
"""

text = t[:ins] + l2
p.write_text(text, encoding="utf-8")
print("inserted L2")
print("sorry lines:")
for i, l in enumerate(text.splitlines(), 1):
    if l.strip().startswith("sorry"):
        print(i, l)
