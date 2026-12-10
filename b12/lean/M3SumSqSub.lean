import Mathlib

open scoped BigOperators
open Classical

/-!
# M3 辅助恒等式

(∑ i ∈ s, a i)² − ∑ i ∈ s, a i² = ∑ i ∈ s, ∑ j ∈ s with i ≠ j, a i * a j

路径：`pow_two` → `Finset.sum_mul_sum` → 外层 `Finset.sum_congr` 逐点拆分
→ `Finset.sum_filter_add_sum_filter_not`（对角/非对角）→ `eq_sub_of_add_eq`。
-/

variable {ι : Type*} {M : Type*} [CommRing M]

lemma m3_sum_sq_sub_sum_sq (s : Finset ι) (a : ι → M) :
    ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s with i ≠ j, a i * a j := by
  -- 对角项 a i² 化为 a i * a i
  have hdiag : ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, a i * a i :=
    Finset.sum_congr rfl fun i _ => pow_two (a i)
  -- 展开平方并合并为逐点差
  rw [pow_two, Finset.sum_mul_sum, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  -- 内层：∑ j, a i * a j − a i * a i = ∑ j ∈ filter (· ≠ i), a i * a j
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j => i ≠ j) (fun j => a i * a j)
  -- 对角过滤和 = a i * a i（i ∈ s）
  have hd : ∑ j ∈ s with ¬(i ≠ j), a i * a j = a i * a i := by
    have hfilter : Finset.filter (fun j => ¬(i ≠ j)) s = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, ne_eq, not_not]
      constructor
      · rintro ⟨_, h⟩; exact h.symm
      · rintro h; subst h; exact ⟨hi, rfl⟩
    rw [hfilter, Finset.sum_singleton]
  rw [hd] at hsplit
  exact (eq_sub_of_add_eq hsplit).symm
