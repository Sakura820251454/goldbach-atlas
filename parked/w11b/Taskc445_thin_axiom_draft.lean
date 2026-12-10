import Mathlib

/-!
# 草稿：受信公理落地后的最短证明（勿在公理入 allowedAxioms 前提交）

依赖：`Lib.Numerics.psi_error_bound_094`（Büthe 2018 Thm 2(a)，PR #7999）
冻结命题：∀ x, 10^13 ≤ x → x ≤ 10^14 → Chebyshev.psi x - x ≤ 0.94 * √x
-/

theorem Conjectures.Cuts.Taskc445b93e5ccf44f59a402485 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1) := by
  intro x1 hx10 hx14
  have h11 : (11 : ℝ) < x1 := by
    have : (11 : ℝ) < (10 : ℝ) ^ (13 : ℕ) := by norm_num
    linarith
  have h19 : x1 ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have habs := Lib.Numerics.psi_error_bound_094 x1 h11 h19
  exact (abs_le.mp habs).2
