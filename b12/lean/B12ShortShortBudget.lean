import Conjectures.Goldbach.B12BilateralShortStep

/-!
# STEP8-SS: budget for the short × short block `shortShortPair`

`shortShortPair` is the double short-atom wave integral of
`B12BilateralShortStep`.  This file exports, with no sorry:

* `short_fibre_log_weight_le` : the lamWave short-atom fibre weight bound
  `Σ_{step = u} ‖lowMoebiusWeight a · μ(s) · suffixLogIncrement‖ ≤ T² · logBudget`
  (the `μ(s)` factor costs nothing because `‖μ‖ ≤ 1`, hence `T²` rather than `T³`);
* `shortShortPair_eq_pair` : bridge from the integral to the corner `pair`;
* `norm_shortShortPair_le` : quantitative bound
  `‖shortShortPair n‖ ≤ 4K · T⁵ · logBudget⁵ · n^(127/128)`;
* `norm_shortShortPair_le_T7` : same with `T⁷`, matching the SPARK §6 target shape;
* `shortShortPair_o` : `shortShortPair = o(n)`.
-/

noncomputable section

namespace B12ShortShortBudget

open Finset MeasureTheory ArithmeticFunction Filter
open B12BilateralShort B12TypeI
open DyadicMixedB3ShortStep DyadicMixedB4EnergyTail
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Weight of one lamWave atom: `lowMoebiusWeight(U) a · μ(s) · suffixLogIncrement`. -/
def ssWeight (n : ℕ) (i : Σ _ : B12TypeI.Index, ℕ) : ℂ :=
  B12TypeI.logWeight n (muN n) i

/-- The truncated Möbius factor of a lamWave atom has norm at most one. -/
theorem norm_muN_le_one (n s : ℕ) : ‖(muN n s : ℂ)‖ ≤ 1 := by
  by_cases hs : s ≤ n
  · simpa [muN, B12TypeI.trunc, B12TypeI.mob, hs, Complex.norm_real, Real.norm_eq_abs] using
      (show |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s))
  · simp [muN, B12TypeI.trunc, hs]

/-- **Fibre weight bound for lamWave short atoms.**

For `u ≤ bigStep n`, the total norm of the weights
`lowMoebiusWeight (Ucut n) a · μ(s) · suffixLogIncrement (lower) j`
over all log atoms with `step = a * s = u` is at most `T² · logBudget n`,
where `T` bounds the divisor count up to `n`.
-/
theorem short_fibre_log_weight_le (n lo hi : ℕ) (hn : 0 < n)
    (hiBound : hi ≤ n) {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (u : ℕ) (hu : 0 < u) (hub : u ≤ bigStep n) :
    (∑ i ∈ (B12BilateralShort.shortAtoms n lo hi).filter (fun i => B12TypeI.step i.1 = u),
      ‖B12TypeI.logWeight n (muN n) i‖) ≤
      T ^ 2 * DyadicMixedB4EnergyTail.logBudget n := by
  have np : 0 < n := hn
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have hun : u ≤ n := hub.trans (bigStep_le n np)
  -- `shortAtoms` is `logItems` cut by `step ≤ bigStep`; for `u ≤ bigStep`
  -- the fibre at `u` is unchanged by the cut.
  have hfilter : (B12BilateralShort.shortAtoms n lo hi).filter (fun i => B12TypeI.step i.1 = u)
      = (B12TypeI.logItems n lo hi n).filter (fun i => B12TypeI.step i.1 = u) := by
    ext p
    simp only [B12BilateralShort.shortAtoms, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hlog, _hle⟩, heq⟩
      exact ⟨hlog, heq⟩
    · rintro ⟨hlog, heq⟩
      exact ⟨⟨hlog, by rw [heq]; exact hub⟩, heq⟩
  calc
    (∑ i ∈ (B12BilateralShort.shortAtoms n lo hi).filter (fun i => B12TypeI.step i.1 = u),
        ‖B12TypeI.logWeight n (muN n) i‖)
        = (∑ i ∈ (B12TypeI.logItems n lo hi n).filter
              (fun i => B12TypeI.step i.1 = u),
            ‖B12TypeI.logWeight n (muN n) i‖) := by rw [hfilter]
    _ ≤ T ^ 2 * 1 * DyadicMixedB4EnergyTail.logBudget n :=
        B12TypeI.fibre_log_weight_le n lo hi n (muN n) T 1 hn T0 zero_le_one
          hiBound le_rfl divisorBound (fun s _ => norm_muN_le_one n s) u hu hun
    _ = T ^ 2 * DyadicMixedB4EnergyTail.logBudget n := by ring

/-- Bridge from the integral definition to the corner `pair` sum. -/
theorem shortShortPair_eq_pair (n : ℕ) :
    shortShortPair n =
      B12TwoWaves.pair n (B12BilateralShort.shortAtoms n (Ucut n) (B1cut n))
        (B12BilateralShort.shortAtoms n (B1cut n) (B2cut n))
        (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
        (fun j => B12TypeI.step j.1) (fun j => j.2) (fun j => B12TypeI.upper n j.1)
        (fun i => B12TypeI.logWeight n (muN n) i)
        (fun j => B12TypeI.logWeight n (muN n) j) := by
  unfold shortShortPair
  exact B12Estimates.waves_integral_eq_pair n _ _ _ _ _ _ _ _ _ _

/-- **Quantitative budget for `shortShortPair`.**
`‖shortShortPair n‖ ≤ 4K · T⁵ · logBudget⁵ · n^(127/128)`. -/
theorem norm_shortShortPair_le (n : ℕ) (hn : 65536 ≤ n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖shortShortPair n‖ ≤
      (4 * B12TwoWaves.K) * T ^ 5 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
        (n : ℝ) ^ (127 / 128 : ℝ) := by
  have np : 0 < n := by omega
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have L1 : 1 ≤ DyadicMixedB4EnergyTail.logBudget n :=
    DyadicMixedB4EnergyTail.one_le_logBudget n
  have L0 : 0 ≤ DyadicMixedB4EnergyTail.logBudget n := zero_le_one.trans L1
  let A : Finset (Σ _ : B12TypeI.Index, ℕ) := B12BilateralShort.shortAtoms n (Ucut n) (B1cut n)
  let B : Finset (Σ _ : B12TypeI.Index, ℕ) := B12BilateralShort.shortAtoms n (B1cut n) (B2cut n)
  let w : (Σ _ : B12TypeI.Index, ℕ) → ℂ := fun i => B12TypeI.logWeight n (muN n) i
  let W : ℝ := T ^ 2 * DyadicMixedB4EnergyTail.logBudget n
  have W0 : 0 ≤ W := by
    dsimp [W]
    exact mul_nonneg (pow_nonneg T0 2) L0
  have stepA : ∀ i ∈ A, B12TypeI.step i.1 ∈ Icc 1 (bigStep n) := by
    intro i hi
    have hi' : i ∈ B12BilateralShort.shortAtoms n (Ucut n) (B1cut n) := hi
    exact mem_Icc.mpr (short_step_le hi')
  have stepB : ∀ j ∈ B, B12TypeI.step j.1 ∈ Icc 1 (bigStep n) := by
    intro j hj
    have hj' : j ∈ B12BilateralShort.shortAtoms n (B1cut n) (B2cut n) := hj
    exact mem_Icc.mpr (short_step_le hj')
  have weightA : ∀ u ∈ Icc 1 (bigStep n),
      (∑ i ∈ A.filter (fun i => B12TypeI.step i.1 = u), ‖w i‖) ≤ W := by
    intro u hu
    have hu1 : 0 < u := (mem_Icc.mp hu).1
    have hub : u ≤ bigStep n := (mem_Icc.mp hu).2
    exact short_fibre_log_weight_le n (Ucut n) (B1cut n) np (B1cut_le_n' n) T1
      divisorBound u hu1 hub
  have weightB : ∀ u ∈ Icc 1 (bigStep n),
      (∑ j ∈ B.filter (fun j => B12TypeI.step j.1 = u), ‖w j‖) ≤ W := by
    intro u hu
    have hu1 : 0 < u := (mem_Icc.mp hu).1
    have hub : u ≤ bigStep n := (mem_Icc.mp hu).2
    exact short_fibre_log_weight_le n (B1cut n) (B2cut n) np (B2cut_le_n' n) T1
      divisorBound u hu1 hub
  have eq : shortShortPair n =
      B12TwoWaves.pair n A B (fun i => B12TypeI.step i.1) (fun i => i.2)
        (fun i => B12TypeI.upper n i.1) (fun j => B12TypeI.step j.1) (fun j => j.2)
        (fun j => B12TypeI.upper n j.1) w w :=
    shortShortPair_eq_pair n
  rw [eq]
  have key := B12TwoWaves.norm_pair_le n A B
    (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
    (fun j => B12TypeI.step j.1) (fun j => j.2) (fun j => B12TypeI.upper n j.1)
    w w W W W0 W0 hn width stepA stepB
    (fun i _ => le_rfl) (fun j _ => le_rfl) weightA weightB
  have cost := B12TwoBudget.cost_sum_le n hn T1 divisorBound
  calc
    ‖B12TwoWaves.pair n A B (fun i => B12TypeI.step i.1) (fun i => i.2)
        (fun i => B12TypeI.upper n i.1) (fun j => B12TypeI.step j.1) (fun j => j.2)
        (fun j => B12TypeI.upper n j.1) w w‖
        ≤ B12TwoWaves.K * W * W *
            (∑ t ∈ Icc 1 (bigStep n), ∑ z ∈ Icc 1 (bigStep n),
              B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n)
                t z) := key
    _ ≤ B12TwoWaves.K * W * W *
          (4 * T * DyadicMixedB4EnergyTail.logBudget n ^ 3 *
            (n : ℝ) ^ (127 / 128 : ℝ)) :=
        mul_le_mul_of_nonneg_left cost
          (mul_nonneg (mul_nonneg B12TwoWaves.Kpos.le W0) W0)
    _ = (4 * B12TwoWaves.K) * T ^ 5 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
          (n : ℝ) ^ (127 / 128 : ℝ) := by
        dsimp [W]
        ring

/-- Same quantitative budget with the `T⁷` shape of the SPARK §6 target. -/
theorem norm_shortShortPair_le_T7 (n : ℕ) (hn : 65536 ≤ n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖shortShortPair n‖ ≤
      (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
        (n : ℝ) ^ (127 / 128 : ℝ) := by
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have hK : 0 ≤ 4 * B12TwoWaves.K := mul_nonneg (by norm_num) B12TwoWaves.Kpos.le
  have L0 : 0 ≤ DyadicMixedB4EnergyTail.logBudget n :=
    zero_le_one.trans (DyadicMixedB4EnergyTail.one_le_logBudget n)
  have hX : 0 ≤ (n : ℝ) ^ (127 / 128 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1 : T ^ 5 ≤ T ^ 7 := pow_le_pow_right₀ T1 (by decide)
  calc
    ‖shortShortPair n‖ ≤ (4 * B12TwoWaves.K) * T ^ 5 *
        DyadicMixedB4EnergyTail.logBudget n ^ 5 * (n : ℝ) ^ (127 / 128 : ℝ) :=
        norm_shortShortPair_le n hn width T1 divisorBound
    _ = ((4 * B12TwoWaves.K) * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
          (n : ℝ) ^ (127 / 128 : ℝ)) * T ^ 5 := by ring
    _ ≤ ((4 * B12TwoWaves.K) * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
          (n : ℝ) ^ (127 / 128 : ℝ)) * T ^ 7 :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg hK (pow_nonneg L0 5)) hX)
    _ = (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
          (n : ℝ) ^ (127 / 128 : ℝ) := by ring

/-- `shortShortPair = o(n)` on all sufficiently large `n` (evenness is not needed). -/
theorem shortShortPair_o :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortShortPair n‖ ≤ e * (n : ℝ) := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 65536, eventually_width_bigStep,
    B12Scales.eventually_budget (4 * B12TwoWaves.K) e
      (mul_nonneg (by norm_num) B12TwoWaves.Kpos.le) he]
    with n hn width budget
  obtain ⟨T, T1, divs, small⟩ := budget
  intro _heven
  have np : 0 < n := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast np
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have L1 : 1 ≤ DyadicMixedB4EnergyTail.logBudget n :=
    DyadicMixedB4EnergyTail.one_le_logBudget n
  have L0 : 0 ≤ DyadicMixedB4EnergyTail.logBudget n := zero_le_one.trans L1
  have hK : 0 ≤ 4 * B12TwoWaves.K := mul_nonneg (by norm_num) B12TwoWaves.Kpos.le
  have hmono : (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
      (n : ℝ) ^ (127 / 128 : ℝ) ≤
      (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
        (n : ℝ) ^ (255 / 256 : ℝ) := by
    have h2 : DyadicMixedB4EnergyTail.logBudget n ^ 5 ≤
        DyadicMixedB4EnergyTail.logBudget n ^ 7 := pow_le_pow_right₀ L1 (by decide)
    have h3 : (n : ℝ) ^ (127 / 128 : ℝ) ≤ (n : ℝ) ^ (255 / 256 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    calc
      (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 5 *
          (n : ℝ) ^ (127 / 128 : ℝ)
          = ((4 * B12TwoWaves.K) * T ^ 7) *
              (DyadicMixedB4EnergyTail.logBudget n ^ 5 *
                (n : ℝ) ^ (127 / 128 : ℝ)) := by ring
      _ ≤ ((4 * B12TwoWaves.K) * T ^ 7) *
              (DyadicMixedB4EnergyTail.logBudget n ^ 7 *
                (n : ℝ) ^ (255 / 256 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2 h3 (Real.rpow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg L0 7))
            (mul_nonneg hK (pow_nonneg T0 7))
      _ = (4 * B12TwoWaves.K) * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
            (n : ℝ) ^ (255 / 256 : ℝ) := by ring
  exact (norm_shortShortPair_le_T7 n hn width T1 divs).trans (hmono.trans small)

end B12ShortShortBudget
