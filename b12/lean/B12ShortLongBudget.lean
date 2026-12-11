import Conjectures.Goldbach.B12ShortShortBudget

/-!
# STEP8-SLF: budget bounds for the short × long blocks `shortLeftFull` and `fullShortRight`

The two remaining single-sided blocks of the four-block decomposition
(`B12BilateralShortStep.FourBlockDecomposition_exact`):

* `shortLeftFull  = (short atoms U..B1) * lamWave(B1..B2) * phase(-nt)`;
* `fullShortRight = lamWave(U..B1) * (short atoms B1..B2) * phase(-nt)`.

Both are instances of the *one-sided* mixed engine `B12FiniteWaves.norm_pair_le`
(a full Λ-band polynomial against one family of short waves with `step ≤ bigStep`).
The short-side fibre weight is the bound already proved in `B12ShortShortBudget`
(`short_fibre_log_weight_le`, with `W = T²`); no new fibre estimate is needed.

Exports (all sorry-free):

* `band_eq_lowBandCoefficient` : the band polynomial of `lamWave_eq` is exactly
  the `lowBandCoefficient` of the mixed engine;
* `shortLeftFull_eq_pair`, `fullShortRight_eq_pair` : integral ↔ engine bridges;
* `norm_cross_le` : generic quantitative bound
  `‖pair (short lo'..hi')‖ ≤ totalConstantB · T⁷ · logBudget⁷ · n^(255/256)`
  (the engine gives `T² · totalConstantB · finalScaleB = totalConstantB · T⁶ · ...`,
  monotone up to `T⁷`);
* `shortLeftFull_o`, `fullShortRight_o` : unconditional `o(n)`, matching
  verbatim the `h2`/`h3` hypotheses of `G_o_of_fourBlocks`
  (`B12BilateralShortStep.lean:489–492`).

The only prerequisite is the main-tree module `B12ShortShortBudget`; no existing
file is modified.
-/

noncomputable section

namespace B12ShortLongBudget

open Finset MeasureTheory ArithmeticFunction Filter
open B12BilateralShort B12TypeI
open DyadicMixedB3ShortStep DyadicMixedB4EnergyTail
open DyadicMixedB4ArcGeometry DyadicMixedB4Scale DyadicMixedB4LowBand

open scoped Classical

/-- The `vonMangoldt` band polynomial of `lamWave_eq` is exactly the mixed
engine's `lowBandCoefficient` (same divisor filter and the same `Λ` weight). -/
theorem band_eq_lowBandCoefficient (n lo hi : ℕ) :
    (fun m => (B12TypeI.band n lo hi ArithmeticFunction.vonMangoldt m : ℂ)) =
      fun m => (DyadicMixedB4LowBand.lowBandCoefficient (Ucut n) lo hi m : ℂ) := by
  funext m
  simp only [B12TypeI.band, DyadicMixedB4LowBand.lowBandCoefficient]

/-- **SL bridge.** `shortLeftFull` is the one-sided engine pair with the full
band `(B1cut, B2cut)` on the polynomial side and the short family
`(Ucut, B1cut)` on the wave side. -/
theorem shortLeftFull_eq_pair (n : ℕ) :
    shortLeftFull n =
      B12FiniteWaves.pair n (B1cut n) (B2cut n)
        (B12BilateralShort.shortAtoms n (Ucut n) (B1cut n))
        (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
        (fun i => B12TypeI.logWeight n (B12BilateralShort.muN n) i) := by
  unfold B12BilateralShort.shortLeftFull B12FiniteWaves.pair
  congr 1
  funext t
  by_cases ht : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
  · simp only [Set.indicator_of_mem ht]
    rw [← B12BilateralShort.lamWave_eq n (B1cut n) (B2cut n)
      (B12BilateralShort.B2cut_le_n' n) t]
    rw [band_eq_lowBandCoefficient]
    ring
  · simp [ht]

/-- **FS bridge.** `fullShortRight` is the one-sided engine pair with the full
band `(Ucut, B1cut)` on the polynomial side and the short family
`(B1cut, B2cut)` on the wave side. -/
theorem fullShortRight_eq_pair (n : ℕ) :
    fullShortRight n =
      B12FiniteWaves.pair n (Ucut n) (B1cut n)
        (B12BilateralShort.shortAtoms n (B1cut n) (B2cut n))
        (fun j => B12TypeI.step j.1) (fun j => j.2) (fun j => B12TypeI.upper n j.1)
        (fun j => B12TypeI.logWeight n (B12BilateralShort.muN n) j) := by
  unfold B12BilateralShort.fullShortRight B12FiniteWaves.pair
  congr 1
  funext t
  by_cases ht : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
  · simp only [Set.indicator_of_mem ht]
    rw [← B12BilateralShort.lamWave_eq n (Ucut n) (B1cut n)
      (B12BilateralShort.B1cut_le_n' n) t]
    rw [band_eq_lowBandCoefficient]
  · simp [ht]

/-- **Quantitative one-sided bound.**

For a full Λ-band `(lo, hi)` with `Ucut n ≤ lo`, `hi ≤ B2cut n`, against a short
atom family `(lo', hi')` with `hi' ≤ n`, the pair integral is bounded by
`totalConstantB · T⁷ · logBudget⁷ · n^(255/256)`.

The engine `B12FiniteWaves.norm_pair_le` is applied with fibre weight `W = T²`
(`short_fibre_log_weight_le`); the engine's `W · totalConstantB · finalScaleB`
is `totalConstantB · T⁶ · logBudget⁷ · n^(255/256)`, enlarged to `T⁷` since
`T ≥ 1`. -/
theorem norm_cross_le (n lo hi lo' hi' : ℕ) (hn : 65536 ≤ n)
    (hiN : hi' ≤ n) (hL : Ucut n ≤ lo) (hB : hi ≤ B2cut n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖B12FiniteWaves.pair n lo hi (B12BilateralShort.shortAtoms n lo' hi')
        (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
        (fun i => B12TypeI.logWeight n (B12BilateralShort.muN n) i)‖ ≤
      B12Generic.totalConstantB * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
        (n : ℝ) ^ (255 / 256 : ℝ) := by
  have np : 0 < n := by omega
  have nLower : 2 ≤ n := by omega
  have L1 : 1 ≤ DyadicMixedB4EnergyTail.logBudget n :=
    DyadicMixedB4EnergyTail.one_le_logBudget n
  have L0 : 0 ≤ DyadicMixedB4EnergyTail.logBudget n := zero_le_one.trans L1
  have hW : (0 : ℝ) < T ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one T1) 2
  have steps : ∀ p ∈ B12BilateralShort.shortAtoms n lo' hi',
      0 < B12TypeI.step p.1 ∧ B12TypeI.step p.1 ≤ bigStep n :=
    fun p hp => B12BilateralShort.short_step_le hp
  have ends : ∀ p ∈ B12BilateralShort.shortAtoms n lo' hi',
      B12TypeI.upper n p.1 ≤ n / B12TypeI.step p.1 := fun p _ => le_rfl
  have weights : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (B12BilateralShort.shortAtoms n lo' hi').filter
          (fun p => B12TypeI.step p.1 = u),
        ‖B12TypeI.logWeight n (B12BilateralShort.muN n) p‖) ≤
        T ^ 2 * DyadicMixedB4EnergyTail.logBudget n := by
    intro u hu
    exact B12ShortShortBudget.short_fibre_log_weight_le n lo' hi' np hiN T1 divisorBound u
      (mem_Icc.mp hu).1 (mem_Icc.mp hu).2
  have key := B12FiniteWaves.norm_pair_le n lo hi (B12BilateralShort.shortAtoms n lo' hi')
    (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
    (fun i => B12TypeI.logWeight n (B12BilateralShort.muN n) i)
    (T ^ 2) hW nLower hn hL hB width cover steps ends weights T1 divisorBound
  have hfinal :
      T ^ 2 * B12Generic.totalConstantB * DyadicMixedB3ShortStep.finalScaleB n T =
        B12Generic.totalConstantB * T ^ 6 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
          (n : ℝ) ^ (255 / 256 : ℝ) := by
    unfold DyadicMixedB3ShortStep.finalScaleB
    ring
  have hmono :
      B12Generic.totalConstantB * T ^ 6 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
          (n : ℝ) ^ (255 / 256 : ℝ) ≤
        B12Generic.totalConstantB * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
          (n : ℝ) ^ (255 / 256 : ℝ) := by
    have h67 : T ^ 6 ≤ T ^ 7 := pow_le_pow_right₀ T1 (by decide)
    have hL7 : (0 : ℝ) ≤ DyadicMixedB4EnergyTail.logBudget n ^ 7 := pow_nonneg L0 7
    have hX : (0 : ℝ) ≤ (n : ℝ) ^ (255 / 256 : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      B12Generic.totalConstantB * T ^ 6 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
            (n : ℝ) ^ (255 / 256 : ℝ)
          = (B12Generic.totalConstantB * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
              (n : ℝ) ^ (255 / 256 : ℝ)) * T ^ 6 := by ring
      _ ≤ (B12Generic.totalConstantB * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
              (n : ℝ) ^ (255 / 256 : ℝ)) * T ^ 7 :=
          mul_le_mul_of_nonneg_left h67
            (mul_nonneg (mul_nonneg B12Generic.totalConstantB_nonnegative hL7) hX)
      _ = B12Generic.totalConstantB * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
              (n : ℝ) ^ (255 / 256 : ℝ) := by ring
  calc
    ‖B12FiniteWaves.pair n lo hi (B12BilateralShort.shortAtoms n lo' hi')
        (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
        (fun i => B12TypeI.logWeight n (B12BilateralShort.muN n) i)‖
        ≤ T ^ 2 * B12Generic.totalConstantB *
            DyadicMixedB3ShortStep.finalScaleB n T := key
    _ = B12Generic.totalConstantB * T ^ 6 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
          (n : ℝ) ^ (255 / 256 : ℝ) := hfinal
    _ ≤ B12Generic.totalConstantB * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
          (n : ℝ) ^ (255 / 256 : ℝ) := hmono

/-- `shortLeftFull = o(n)` (the `h2` hypothesis of `G_o_of_fourBlocks`).
Evenness is not used. -/
theorem shortLeftFull_o :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortLeftFull n‖ ≤ e * (n : ℝ) := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 65536, eventually_width_bigStep,
    eventually_cover_bigStep,
    B12Scales.eventually_budget B12Generic.totalConstantB e
      B12Generic.totalConstantB_nonnegative he]
    with n hn width cover budget
  obtain ⟨T, T1, divs, small⟩ := budget
  intro _heven
  have np : 0 < n := by omega
  have hcut := B12Scales.cut_order n np
  rw [shortLeftFull_eq_pair n]
  exact (norm_cross_le n (B1cut n) (B2cut n) (Ucut n) (B1cut n) hn
    (B12BilateralShort.B1cut_le_n' n) hcut.1 le_rfl width cover T1 divs).trans small

/-- `fullShortRight = o(n)` (the `h3` hypothesis of `G_o_of_fourBlocks`).
Evenness is not used. -/
theorem fullShortRight_o :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖fullShortRight n‖ ≤ e * (n : ℝ) := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 65536, eventually_width_bigStep,
    eventually_cover_bigStep,
    B12Scales.eventually_budget B12Generic.totalConstantB e
      B12Generic.totalConstantB_nonnegative he]
    with n hn width cover budget
  obtain ⟨T, T1, divs, small⟩ := budget
  intro _heven
  have np : 0 < n := by omega
  have hcut := B12Scales.cut_order n np
  rw [fullShortRight_eq_pair n]
  exact (norm_cross_le n (Ucut n) (B1cut n) (B1cut n) (B2cut n) hn
    (B12BilateralShort.B2cut_le_n' n) le_rfl hcut.2 width cover T1 divs).trans small

end B12ShortLongBudget
