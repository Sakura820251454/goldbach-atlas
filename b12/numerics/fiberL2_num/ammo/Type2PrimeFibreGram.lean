import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach

open Finset

private theorem positiveTiltDenominator {x : ℝ} (hx : 2 ≤ x) :
    0 < x ^ 2 - x + 1 := by
  nlinarith [sq_nonneg (x - 1)]

/-- The probabilities in the prime-sieve comparison are either the original uniform
probability or its tilt by the local surviving-density factor. -/
theorem Type2PrimeFibreGramLocal {x t rho : ℝ} (hx : 2 ≤ x)
    (ht₁ : 1 / x ≤ t) (ht₂ : t ≤ 1 / (x - 1))
    (hrho : rho = 1 / x ∨ rho = x / (x ^ 2 - x + 1)) :
    |rho - t| ≤ 1 / (x * (x - 1)) ∧
      rho * (1 - t) ^ 2 + (1 - rho) * t ^ 2 ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have hm : 0 < x - 1 := by linarith
  have hd : 0 < x ^ 2 - x + 1 := positiveTiltDenominator hx
  have hl : 1 / x ≤ rho := by
    rcases hrho with rfl | rfl
    · exact le_rfl
    · apply (div_le_div_iff₀ hx0 hd).mpr
      nlinarith
  have hu : rho ≤ 1 / (x - 1) := by
    rcases hrho with rfl | rfl
    · exact (div_le_div_iff₀ hx0 hm).mpr (by linarith)
    · apply (div_le_div_iff₀ hd hm).mpr
      nlinarith
  have hwidth : 1 / (x - 1) - 1 / x = 1 / (x * (x - 1)) := by
    field_simp
    ring
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  have hleft : rho * (1 - 1 / x) ^ 2 + (1 - rho) * (1 / x) ^ 2 ≤ 1 / x := by
    rcases hrho with rfl | rfl
    · have heq : 1 / x -
          (1 / x * (1 - 1 / x) ^ 2 + (1 - 1 / x) * (1 / x) ^ 2) = 1 / x ^ 2 := by
        field_simp
        ring
      linarith [show 0 ≤ 1 / x ^ 2 by positivity]
    · have heq : 1 / x -
          (x / (x ^ 2 - x + 1) * (1 - 1 / x) ^ 2 +
            (1 - x / (x ^ 2 - x + 1)) * (1 / x) ^ 2) =
          (2 * x - 1) / (x ^ 2 * (x ^ 2 - x + 1)) := by
        field_simp
        ring
      have hn : 0 ≤ 2 * x - 1 := by linarith
      have hp : 0 ≤ (2 * x - 1) / (x ^ 2 * (x ^ 2 - x + 1)) :=
        div_nonneg hn (by positivity)
      linarith
  have hright : rho * (1 - 1 / (x - 1)) ^ 2 +
      (1 - rho) * (1 / (x - 1)) ^ 2 ≤ 1 / x := by
    rcases hrho with rfl | rfl
    · have heq : 1 / x -
          (1 / x * (1 - 1 / (x - 1)) ^ 2 + (1 - 1 / x) * (1 / (x - 1)) ^ 2) =
          (x - 2) / (x * (x - 1) ^ 2) := by
        field_simp
        ring
      have hp : 0 ≤ (x - 2) / (x * (x - 1) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    · have heq : 1 / x -
          (x / (x ^ 2 - x + 1) * (1 - 1 / (x - 1)) ^ 2 +
            (1 - x / (x ^ 2 - x + 1)) * (1 / (x - 1)) ^ 2) =
          (2 * (x - 1) ^ 2 - 1) / (x * (x - 1) ^ 2 * (x ^ 2 - x + 1)) := by
        field_simp
        ring
      have hn : 0 ≤ 2 * (x - 1) ^ 2 - 1 := by
        nlinarith [sq_nonneg (x - 2)]
      have hp : 0 ≤ (2 * (x - 1) ^ 2 - 1) / (x * (x - 1) ^ 2 * (x ^ 2 - x + 1)) :=
        div_nonneg hn (by positivity)
      linarith
  let a : ℝ := 1 / x
  let b : ℝ := 1 / (x - 1)
  let moment (s : ℝ) : ℝ := rho * (1 - s) ^ 2 + (1 - rho) * s ^ 2
  have hgap : 0 < b - a := by
    dsimp [a, b]
    rw [hwidth]
    positivity
  have hsecant : (b - a) * (1 / x - moment t) =
      (b - t) * (1 / x - moment a) + (t - a) * (1 / x - moment b) +
        (b - a) * ((t - a) * (b - t)) := by
    dsimp only [moment]
    ring
  have hnonneg : 0 ≤ (b - t) * (1 / x - moment a) +
      (t - a) * (1 / x - moment b) + (b - a) * ((t - a) * (b - t)) := by
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht₂) (sub_nonneg.mpr hleft))
      (mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hright)))
      (mul_nonneg hgap.le (mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht₂)))
  rw [← hsecant] at hnonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg hgap)

/-- Conditioning on a nonzero prime residue gives probability exactly 1/(x-1). -/
theorem Type2PrimeFibreConditioned {x t : ℝ} (hx : 2 ≤ x)
    (ht₁ : 1 / x ≤ t) (ht₂ : t ≤ 1 / (x - 1)) :
    1 / (x - 1) - t ≤ 1 / (x * (x - 1)) ∧
      1 / (x - 1) * (1 - t) ^ 2 + (1 - 1 / (x - 1)) * t ^ 2 ≤ 1 / x := by
  have hx0 : 0 < x := by linarith
  have hm : 0 < x - 1 := by linarith
  have hwidth : 1 / (x - 1) - 1 / x = 1 / (x * (x - 1)) := by
    field_simp
    ring
  constructor
  · linarith
  · let b := 1 / (x - 1)
    let a := 1 / x
    have hgap : a - (b * (1 - a) ^ 2 + (1 - b) * a ^ 2) =
        1 / (x ^ 2 * (x - 1)) := by
      dsimp only [a, b]
      field_simp
      ring
    have hpos : 0 ≤ 1 / (x ^ 2 * (x - 1)) := by positivity
    have hta : a ≤ t := ht₁
    have htb : t ≤ b := ht₂
    have hp := mul_nonneg (sub_nonneg.mpr hta) (show 0 ≤ 2*b-t-a by linarith)
    change b * (1-t)^2 + (1-b)*t^2 ≤ a
    nlinarith only [hgap, hpos, hp]

/-- The Gram entry in a finite product law factors over the sites and vanishes
when a site used by just one column is centered in that law. -/
theorem Type2PrimeFibreGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (rho centerS centerT : ι → ℝ) (i : ι)
    (hcenter : (i ∈ s ∧ i ∉ t ∧ centerS i = rho i) ∨
      (i ∈ t ∧ i ∉ s ∧ centerT i = rho i)) :
    (∑ bits : ι → Bool,
      (∏ j, if bits j then rho j else 1 - rho j) *
      (∏ j ∈ s, ((if bits j then 1 else 0) - centerS j)) *
      (∏ j ∈ t, ((if bits j then 1 else 0) - centerT j))) = 0 := by
  let localFactor (j : ι) (b : Bool) : ℝ :=
    (if b then rho j else 1 - rho j) *
      (if j ∈ s then (if b then 1 else 0) - centerS j else 1) *
      (if j ∈ t then (if b then 1 else 0) - centerT j else 1)
  have hfactor (bits : ι → Bool) :
      (∏ j, if bits j then rho j else 1 - rho j) *
      (∏ j ∈ s, ((if bits j then 1 else 0) - centerS j)) *
      (∏ j ∈ t, ((if bits j then 1 else 0) - centerT j)) =
        ∏ j, localFactor j (bits j) := by
    simp only [localFactor, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Fintype.univ_bool]
  rcases hcenter with ⟨hs, ht, hc⟩ | ⟨ht, hs, hc⟩ <;>
    simp [localFactor, hs, ht, hc] <;> ring

end Conjectures.Goldbach
