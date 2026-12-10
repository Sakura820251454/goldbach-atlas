import Conjectures.Goldbach.B12SecondaryVaughanMixed

/-!
# B12 bilateral algebraic reduction

Uses the verified Mixed stack (`B12Estimates.J`, `B12TypeI.band`) to prove
`F_bilat = G - F_mixed` and hence reduce the frozen bilateral target to `G = o(n)`.

Frozen expressions are the same lets as in
`Conjectures.Goldbach.B12SecondaryVaughanBilateral` / `...Mixed`.
-/

noncomputable section

namespace B12Bilateral

open Finset MeasureTheory ArithmeticFunction
open B12TypeI B12Estimates DyadicMixedB3ShortStep
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition DyadicMixedB4LowBand
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Frozen residual–residual pair (both sides Vaughan residual). -/
def F_bilat (n : ℕ) : ℂ :=
  B12Estimates.J n (band n (Ucut n) (B1cut n) (Rpart n))
    (band n (B1cut n) (B2cut n) (Rpart n))

/-- Frozen mixed pair controlled by the verified Mixed theorem. -/
def F_mixed (n : ℕ) : ℂ :=
  B12Estimates.J n (band n (Ucut n) (B1cut n) (Lpart n))
      (band n (B1cut n) (B2cut n) vonMangoldt)
  + B12Estimates.J n (band n (Ucut n) (B1cut n) (Rpart n))
      (band n (B1cut n) (B2cut n) (Lpart n))

/-- Type-I/Type-I pair that remains after subtracting the mixed term. -/
def G (n : ℕ) : ℂ :=
  B12Estimates.J n (band n (Ucut n) (B1cut n) vonMangoldt)
    (band n (B1cut n) (B2cut n) vonMangoldt)

theorem F_mixed_eq (n : ℕ) : F_mixed n = B12Estimates.F n := rfl

theorem R_diff (n : ℕ) :
    (fun k => Rpart n k) = fun k => vonMangoldt k - Lpart n k := by
  funext k
  have hv := congrArg (fun f : ArithmeticFunction ℝ => f k) (vaughan_identity n)
  change Lpart n k + Rpart n k = vonMangoldt k at hv
  linarith

theorem band_R (n lo hi : ℕ) :
    band n lo hi (Rpart n)
      = fun m => band n lo hi vonMangoldt m - band n lo hi (Lpart n) m :=
  band_Rpart n lo hi

/-- Pointwise algebraic identity on the Mixed-module `J`. -/
theorem F_bilat_eq (n : ℕ) : F_bilat n = G n - F_mixed n := by
  unfold F_bilat G F_mixed
  rw [band_R n (Ucut n) (B1cut n), band_R n (B1cut n) (B2cut n)]
  -- J (A1-B1) (A2-B2) = J A1 A2 - J A1 B2 - J B1 A2 + J B1 B2
  have h1 : B12Estimates.J n
      (fun m => band n (Ucut n) (B1cut n) vonMangoldt m
        - band n (Ucut n) (B1cut n) (Lpart n) m)
      (fun m => band n (B1cut n) (B2cut n) vonMangoldt m
        - band n (B1cut n) (B2cut n) (Lpart n) m)
      = B12Estimates.J n
          (fun m => band n (Ucut n) (B1cut n) vonMangoldt m
            - band n (Ucut n) (B1cut n) (Lpart n) m)
          (band n (B1cut n) (B2cut n) vonMangoldt)
        - B12Estimates.J n
            (fun m => band n (Ucut n) (B1cut n) vonMangoldt m
              - band n (Ucut n) (B1cut n) (Lpart n) m)
            (band n (B1cut n) (B2cut n) (Lpart n)) := by
    -- additivity on the right: J u (a-b) = J u a - J u b
    have hall : ∀ u a b : ℕ → ℝ,
        B12Estimates.J n u (fun m => a m - b m)
          = B12Estimates.J n u a - B12Estimates.J n u b := by
      intro u a b
      have h := B12Estimates.J_sub_left n a b u
      rw [B12Estimates.J_comm n a u, B12Estimates.J_comm n b u,
        B12Estimates.J_comm n (fun m => a m - b m) u] at h
      -- h : J u (a-b) = J u a - J u b after commute
      simpa [B12Estimates.J_comm] using h
    exact hall ..
  have h2 : B12Estimates.J n
      (fun m => band n (Ucut n) (B1cut n) vonMangoldt m
        - band n (Ucut n) (B1cut n) (Lpart n) m)
      (band n (B1cut n) (B2cut n) vonMangoldt)
      = B12Estimates.J n (band n (Ucut n) (B1cut n) vonMangoldt)
          (band n (B1cut n) (B2cut n) vonMangoldt)
        - B12Estimates.J n (band n (Ucut n) (B1cut n) (Lpart n))
          (band n (B1cut n) (B2cut n) vonMangoldt) :=
    B12Estimates.J_sub_left ..
  have h3 : B12Estimates.J n
      (fun m => band n (Ucut n) (B1cut n) vonMangoldt m
        - band n (Ucut n) (B1cut n) (Lpart n) m)
      (band n (B1cut n) (B2cut n) (Lpart n))
      = B12Estimates.J n (band n (Ucut n) (B1cut n) vonMangoldt)
          (band n (B1cut n) (B2cut n) (Lpart n))
        - B12Estimates.J n (band n (Ucut n) (B1cut n) (Lpart n))
          (band n (B1cut n) (B2cut n) (Lpart n)) :=
    B12Estimates.J_sub_left ..
  rw [h1, h2, h3]
  ring

/-- Mixed pair is `o(n)` on even `n` (verified theorem). -/
theorem F_mixed_o (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖F_mixed n‖ ≤ e * (n : ℝ) := by
  obtain ⟨N, h⟩ := Conjectures.Goldbach.B12SecondaryVaughanMixed e he
  refine ⟨N, fun n hn heven => ?_⟩
  have h' := h n hn heven
  -- h' bounds the let-expression; it is definitionally B12Estimates.F after the
  -- same simp bridge Mixed uses, and F_mixed = B12Estimates.F by rfl
  simpa [F_mixed, B12Estimates.F, B12Estimates.J, B12TypeI.band,
    B12TypeI.Lpart, B12TypeI.Rpart, B12TypeI.logPart, B12TypeI.zetaPart,
    B12TypeI.shortFactor, B12TypeI.smallMu, B12TypeI.smallLambda,
    B12TypeI.trunc, B12TypeI.mob,
    DyadicMixedB3ShortStep.Ucut, DyadicMixedB3ShortStep.B1cut,
    DyadicMixedB3ShortStep.B2cut, DyadicMixedB3ShortStep.Hcut,
    DyadicMixedB4LowBand.lowMoebiusWeight, DyadicMixedB4ArcGeometry.wide,
    DyadicMixedB4ArcDecomposition.plainPolynomial, DyadicMixedB4Geometric.phase]
    using h'

/-- End-to-end: `G = o(n)` on even `n` implies the frozen residual–residual target. -/
theorem B12SecondaryVaughanBilateral_of_G
    (hG : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖G n‖ ≤ e * (n : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖F_bilat n‖ ≤ e * (n : ℝ) := by
  intro e he
  have he2 : 0 < e / 2 := by positivity
  obtain ⟨N1, h1⟩ := F_mixed_o (e / 2) he2
  obtain ⟨N2, h2⟩ := hG (e / 2) he2
  refine ⟨max N1 N2, fun n hn heven => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  have hmix := h1 n hn1 heven
  have hg := h2 n hn2 heven
  calc
    ‖F_bilat n‖ = ‖G n - F_mixed n‖ := by rw [F_bilat_eq]
    _ ≤ ‖G n‖ + ‖F_mixed n‖ := norm_sub_le ..
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := add_le_add hg hmix
    _ = e * (n : ℝ) := by ring

/-- Public reduction: frozen bilateral target from the Type-I/Type-I estimate. -/
theorem Conjectures.Goldbach.B12SecondaryVaughanBilateral_of_G
    (hG : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖G n‖ ≤ e * (n : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F_bilat n‖ ≤ e * (n : ℝ) :=
  fun e he => B12Bilateral.B12SecondaryVaughanBilateral_of_G hG e he

end B12Bilateral
