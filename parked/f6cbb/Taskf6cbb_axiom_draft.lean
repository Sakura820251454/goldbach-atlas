import Mathlib

/-!
# 草稿：f6cbb030 受信公理版（#7999 合入且 allowedAxioms 更新后使用）

冻结命题：∀ x, 10^14 ≤ x → x ≤ 10^19 → x − ψ x ≤ 0.94 √x
公理：Lib.Numerics.psi_error_bound_094 : |ψ x − x| ≤ 0.94 √x  (11 < x ≤ 10^19)
-/

theorem Conjectures.Cuts.Taskf6cbb0302d163f2812cd76cc :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * Real.sqrt x1) := by
  intro x1 hx14 hx19
  have h11 : (11 : ℝ) < x1 := by
    have : (11 : ℝ) < (10 : ℝ) ^ (14 : ℕ) := by norm_num
    linarith
  have h19 : x1 ≤ (10 : ℝ) ^ (19 : ℕ) := hx19
  have habs := Lib.Numerics.psi_error_bound_094 x1 h11 h19
  -- |ψ−x| ≤ 0.94√x  ⇒  −0.94√x ≤ ψ−x  ⇒  x−ψ ≤ 0.94√x
  have hle : -(0.94 * Real.sqrt x1) ≤ Chebyshev.psi x1 - x1 :=
    (abs_le.mp habs).1
  linarith
