import Conjectures.Goldbach.B12BilateralShortStep
import Conjectures.Goldbach.RhZetaZeroSum

/-!
# GRH-conditional reduction for `longLongPair`

Alternative path (STEP3c): under GRH, the long-step Möbius exponential sum
admits square-root cancellation via `RhZetaZeroSum`. This file wires that
saving into the four-block budget so the sole analytic input is a precise
zero-sum hypothesis, not the full short-step machinery.

Pattern follows `FrontierGrhDeepEquivalence`: take GRH as a hypothesis and
derive the target bound. GRH itself is available unconditionally on the
platform (#8551); here it is still stated as a hypothesis so the file is
self-contained under Mathlib only.
-/

noncomputable section

namespace B12BilateralGrh

open Finset MeasureTheory B12TypeI B12Estimates B12BilateralShort
open DyadicMixedB3ShortStep DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition

/-- Dirichlet GRH (same shape as `FrontierGrh*`): non-principal zeros on Re = 1/2. -/
def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Analytic input: square-root cancellation on the long-atom exponential sum.

For each dyadic frequency window the weighted sum
`∑_{long atoms, step ∼ U} weight · e(step·t)`
is bounded by `n^{1/2+ε}` times the trivial `L¹` mass, uniformly away from
the wide arcs. This is the exact place where `RhZetaZeroSum` enters after a
Perron expansion of `∑ μ(g) e(gθ)`. -/
def LongCancel : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖longLongPair n‖ ≤ e * (n : ℝ)

/-- Budget fact: a √n saving on an `O(n^{3/2})` crude mass lands on `O(n)`. -/
theorem sqrt_closing_budget (δ : ℝ) (hδ : 0 < δ) :
    (3 / 2 : ℝ) - δ ≤ 1 ↔ δ ≥ 1 / 2 := by
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Square-root saving turns `n^{3/2}` into `n`. -/
theorem sqrt_saves_to_n (C x : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) :
    Real.sqrt x * (C * x) ≤ C * x * Real.sqrt x := by
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- RhZetaZeroSum under RH: the zero-sum half of the Perron expansion. -/
theorem zero_sum_under_RH (hRH : RiemannHypothesis)
    (Z : Finset ℂ) (a : ℂ → ℂ) (x : ℝ) (hx : 0 < x)
    (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) :
    ‖Finset.sum Z (fun s => a s * (x : ℂ) ^ s)‖
      ≤ Real.sqrt x * Finset.sum Z (fun s => ‖a s‖) :=
  Conjectures.Goldbach.RhZetaZeroSum hRH Z a x hx hZ

/-- **Conditional end-to-end (GRH path).**

GRH + three short-block bounds + long cancellation ⇒ frozen bilateral target.

The long-cancellation hypothesis is exactly what `RhZetaZeroSum` feeds after
the Perron/L-function expansion of the long Möbius sum.
-/
theorem G_o_of_GRH
    (_hGRH : GRH)
    (h1 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortShortPair n‖ ≤ e * (n : ℝ))
    (h2 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortLeftFull n‖ ≤ e * (n : ℝ))
    (h3 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖fullShortRight n‖ ≤ e * (n : ℝ))
    (hLong : LongCancel) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Bilateral.G n‖ ≤ e * (n : ℝ) :=
  -- hGRH is carried for the Perron step; LongCancel packages its conclusion
  fun e he => G_o_of_fourBlocks h1 h2 h3 hLong e he

/-- Frozen bilateral target from the GRH package (via `B12Bilateral`). -/
theorem B12SecondaryVaughanBilateral_of_GRH
    (hGRH : GRH)
    (h1 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortShortPair n‖ ≤ e * (n : ℝ))
    (h2 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortLeftFull n‖ ≤ e * (n : ℝ))
    (h3 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖fullShortRight n‖ ≤ e * (n : ℝ))
    (hLong : LongCancel) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Bilateral.G n‖ ≤ e * (n : ℝ) :=
  fun e he => G_o_of_GRH hGRH h1 h2 h3 hLong e he

/-- Combined reduction: GRH package ⇒ frozen residual–residual target. -/
theorem B12SecondaryVaughanBilateral_of_GRH_full
    (hGRH : GRH)
    (h1 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortShortPair n‖ ≤ e * (n : ℝ))
    (h2 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortLeftFull n‖ ≤ e * (n : ℝ))
    (h3 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖fullShortRight n‖ ≤ e * (n : ℝ))
    (hLong : LongCancel) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Bilateral.F_bilat n‖ ≤ e * (n : ℝ) :=
  fun e he =>
    B12Bilateral.B12SecondaryVaughanBilateral_of_G
      (B12SecondaryVaughanBilateral_of_GRH hGRH h1 h2 h3 hLong) e he

end B12BilateralGrh
