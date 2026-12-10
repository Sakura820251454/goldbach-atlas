import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4
import Conjectures.Goldbach.FrontierType2B2B3ShortStep

/-!
Secondary Vaughan mixed terms on the original divisor windows and deep arcs.
Short-step families are expanded exactly; no analytic estimate is assumed.
The two Type-I factors have step at most n^(11/24). The final bound is
C T^7 (1+log(n+2))^7 n^(255/256), with a divisor envelope T.

Source credits, Apache-2.0:
* mtrya, FrontierType2B2B3ShortStep, main 9b47a07a8;
* FrontierType2B2B4 and FrontierType2B3B4, same revision;
* muxkin's geometric estimates, PR 2468, 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9;
* DFQDZZ's Ramanujan identities, PR 316, e4ab24712555ae8c2c926adf19d368a9fb392c35;
* B13BilateralVaughanReduction, exact convolution and Abel identities;
* BlueType2B2B3RootStep, divisor and logarithm envelopes.
The selected B34 geometric text is placed in its own namespace to avoid
collisions with the accepted B24 declarations.
-/



/-!
General finite short-step families, with a variable left divisor window.
Adapted from mtrya's FrontierType2B2B3ShortStep, Apache-2.0;
its analytic dependencies retain the attribution in their source files.
-/
namespace B12Generic
open Finset MeasureTheory DyadicMixedB3ShortStep
open DyadicMixedB4LowBand DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4EnergyTail
noncomputable section

variable {Atom : Type}

class Data (Atom : outParam Type) where
  leftLower : ℕ → ℕ
  leftUpper : ℕ → ℕ
  leftLower_ge : ∀ n, Ucut n ≤ leftLower n
  leftUpper_le : ∀ n, leftUpper n ≤ B2cut n
  atoms : ℕ → ℕ → ℕ → ℕ → Finset Atom
  step : Atom → ℕ
  lower : ℕ → ℕ → Atom → ℕ
  upper : ℕ → ℕ → Atom → ℕ
  weight : ℕ → Atom → ℂ
  step_range : ∀ n lo hi cap p, p ∈ atoms n lo hi cap →
    0 < step p ∧ step p ≤ bigStep n
  upper_bound : ∀ n lo hi cap p, p ∈ atoms n lo hi cap → upper n hi p ≤ n / step p
  fibre_bound : ∀ n lo hi cap u, u ∈ Icc 1 (bigStep n) →
    (∑ p ∈ (atoms n lo hi cap).filter (fun p => step p = u), ‖weight n p‖) ≤ logBudget n

variable [family : Data Atom]
def leftLow (n : ℕ) := Data.leftLower (Atom := Atom) n
def leftHigh (n : ℕ) := Data.leftUpper (Atom := Atom) n
def shortAtoms (n lo hi cap : ℕ) := Data.atoms (Atom := Atom) n lo hi cap
def shortStep (p : Atom) := Data.step (Atom := Atom) p
def shortLow (n lo : ℕ) (p : Atom) := Data.lower (Atom := Atom) n lo p
def shortHigh (n hi : ℕ) (p : Atom) := Data.upper (Atom := Atom) n hi p
def shortWeight (n : ℕ) (p : Atom) := Data.weight (Atom := Atom) n p
def bandTwo (n m : ℕ) : ℂ :=
  (lowBandCoefficient (Ucut n) (leftLow n) (leftHigh n) m : ℂ)
theorem shortStep_range {n lo hi cap : ℕ} {p : Atom} (hp : p ∈ shortAtoms n lo hi cap) :
    0 < shortStep p ∧ shortStep p ≤ bigStep n := Data.step_range (Atom := Atom) n lo hi cap p hp
theorem fibreWeight_le (n lo hi cap u : ℕ) (hu : u ∈ Icc 1 (bigStep n)) :
    (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight n p‖) ≤ logBudget n :=
  Data.fibre_bound (Atom := Atom) n lo hi cap u hu

section Reduction

open MeasureTheory
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4Scale DyadicMixedB4LowBand

/-- The deep-arc (minor-arc) integral in the frozen form. -/
def deepIntegral (n lo hi cap : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => plainPolynomial n (bandTwo n) x *
      (∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) * phase (-(n : ℝ) * x)) t

/-- Integral of the band-2 shifted polynomial against one atom's wave. -/
def atomIntegral (n lo hi cap : ℕ) (p : Atom) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x *
      wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) t

/-- The reduced target: weighted sum of per-atom integrals. -/
def atomSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * atomIntegral n lo hi cap p

theorem deepIntegral_eq_atomSum (n lo hi cap : ℕ) :
    deepIntegral n lo hi cap = atomSum n lo hi cap := by
  classical
  have hint : ∀ p ∈ shortAtoms n lo hi cap,
      IntervalIntegrable (fun t => ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => shiftedPolynomial n (bandTwo n) x *
          wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) t) volume (0:ℝ) 1 := by
    intro p _
    refine indicator_intervalIntegrable ?_ (wide_measurable n (B2cut n) (Hcut n)).compl
    exact (shiftedPolynomial_continuous n (bandTwo n)).mul
      (DyadicMixedB4OffWaveMoment.wave_continuous _ _ _)
  have hfun : ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => plainPolynomial n (bandTwo n) x *
          (∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) * phase (-(n : ℝ) * x))
      = fun t => ∑ p ∈ shortAtoms n lo hi cap,
          (shortWeight n) p * (((wide n (B2cut n) (Hcut n))ᶜ).indicator
            (fun x => shiftedPolynomial n (bandTwo n) x *
              wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) t) := by
    funext x
    by_cases hmem : x ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem hmem]
      have hfact : (∑ p ∈ shortAtoms n lo hi cap,
              (shortWeight n) p * (shiftedPolynomial n (bandTwo n) x *
                wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x))
          = shiftedPolynomial n (bandTwo n) x * (∑ p ∈ shortAtoms n lo hi cap,
              (shortWeight n) p * wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) := by
        have h1 : (∑ p ∈ shortAtoms n lo hi cap,
                (shortWeight n) p * (shiftedPolynomial n (bandTwo n) x *
                  wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x))
            = (∑ p ∈ shortAtoms n lo hi cap,
              shiftedPolynomial n (bandTwo n) x *
                ((shortWeight n) p * wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) x)) := by
          refine sum_congr rfl fun p _ => ?_
          ring
        rw [h1, ← Finset.mul_sum]
      rw [hfact, shiftedPolynomial_eq n (bandTwo n) x]
      simp only [plainPolynomial]
      ring
    · simp [hmem]
  rw [deepIntegral, hfun, intervalIntegral.integral_finsetSum
    (fun p hp => (hint p hp).const_mul ((shortWeight n) p))]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

end Reduction


section Split

open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale

/-- Outside part of one atom's deep-arc integral. -/
def outsideIntegral (n lo hi cap : ℕ) (p : Atom) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x *
      offWave (radius (bigStep n)) (shortStep p) (shortLow n lo p) (shortHigh n hi p) x) t

/-- The outside part of the atom sum. -/
def outsideSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * outsideIntegral n lo hi cap p

/-- Near-window part of one atom's deep-arc integral. -/
def nearIntegral (n lo hi cap : ℕ) (p : Atom) : ℂ :=
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q),
    ∑ m ∈ range (n + 1), (bandTwo n m) * ramanujan q ((m : ℤ) - n) *
      ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
        phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
          wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) t

/-- The near part of the atom sum. -/
def nearSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * nearIntegral n lo hi cap p

/-- Per atom, the deep-arc integral splits into the outside part and the near part. -/
theorem atomIntegral_split (n lo hi cap : ℕ) (p : Atom)
    (hn : 0 < n) (hB : B2cut n ≤ bigStep n)
    (hwidth : 4 * Hcut n * bigStep n ≤ n)
    (hcover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    (hp : p ∈ shortAtoms n lo hi cap) :
    atomIntegral n lo hi cap p = outsideIntegral n lo hi cap p + nearIntegral n lo hi cap p := by
  classical
  obtain ⟨hstep, hg⟩ := shortStep_range hp
  have hR : 1 ≤ cutoffR n ∧ cutoffR n ≤ B2cut n := by
    have h := cutoffs_ordered n hn
    exact ⟨h.1, h.2.1⟩
  have hMpos : 0 < bigStep n := bigStep_pos n (by omega)
  have h := split_shifted_wave n (bigStep n) (B2cut n) (Hcut n) (cutoffR n) (shortStep p)
    (shortLow n lo p) (shortHigh n hi p) (bandTwo n) hn hstep hg hB hwidth hR.1 hR.2 hcover
  exact h

/-- The atom sum splits into its outside and near parts. -/
theorem atomSum_eq (n lo hi cap : ℕ)
    (hn : 0 < n) (hB : B2cut n ≤ bigStep n)
    (hwidth : 4 * Hcut n * bigStep n ≤ n)
    (hcover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n) :
    atomSum n lo hi cap = outsideSum n lo hi cap + nearSum n lo hi cap := by
  classical
  unfold atomSum outsideSum nearSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mul_add]
  congr 1
  exact atomIntegral_split n lo hi cap p hn hB hwidth hcover hp

end Split


section Outside

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4OffWaveMoment DyadicMixedB4YoungIntegral

/-- The combined off-wave polynomial of all short-step atoms. -/
def outsidePolynomial (n lo hi cap : ℕ) (t : ℝ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap,
  (shortWeight n) p * offWave (radius (bigStep n)) (shortStep p) (shortLow n lo p) (shortHigh n hi p) t

/-- The outside part as a single integral against the shifted band-2 polynomial. -/
def outsidePairIntegral (n lo hi cap : ℕ) : ℂ := ∫ t in (0:ℝ)..1,
  ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x * outsidePolynomial n lo hi cap x) t

theorem outsideSum_eq (n lo hi cap : ℕ) :
    outsideSum n lo hi cap = outsidePairIntegral n lo hi cap := by
  classical
  have FContinuous : Continuous (shiftedPolynomial n (bandTwo n)) := shiftedPolynomial_continuous n _
  have WContinuous (p : Atom) :
      Continuous (wave (shortStep p) (shortLow n lo p) (shortHigh n hi p)) := wave_continuous _ _ _
  have sMeasurable : MeasurableSet ((wide n (B2cut n) (Hcut n))ᶜ) :=
    (wide_measurable n (B2cut n) (Hcut n)).compl
  have hoint (p : Atom) : IntervalIntegrable (((wide n (B2cut n) (Hcut n))ᶜ).indicator
      (fun t => shiftedPolynomial n (bandTwo n) t * offWave (radius (bigStep n)) (shortStep p)
        (shortLow n lo p) (shortHigh n hi p) t)) volume 0 1 := by
    let grid := gridNear (radius (bigStep n)) (shortStep p)
    have equivalent : ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun t => shiftedPolynomial n (bandTwo n) t * offWave (radius (bigStep n)) (shortStep p)
          (shortLow n lo p) (shortHigh n hi p) t) =
        (((wide n (B2cut n) (Hcut n))ᶜ) ∩ gridᶜ).indicator
          (fun t => shiftedPolynomial n (bandTwo n) t * wave (shortStep p) (shortLow n lo p)
            (shortHigh n hi p) t) := by
      funext t
      by_cases onGrid : t ∈ grid <;> by_cases onOutside : t ∈ (wide n (B2cut n) (Hcut n))ᶜ <;>
        simp_all only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff,
          Set.mem_compl_iff, not_true_eq_false, not_false_eq_true, and_true, and_false, mul_zero,
          offWave, grid]
    rw [equivalent]
    exact indicator_intervalIntegrable (FContinuous.mul (WContinuous p))
      (sMeasurable.inter (gridNear_measurable _ _).compl)
  have pointwise (t : ℝ) : ((wide n (B2cut n) (Hcut n))ᶜ).indicator
      (fun x => shiftedPolynomial n (bandTwo n) x * outsidePolynomial n lo hi cap x) t =
      ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * (((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => shiftedPolynomial n (bandTwo n) x * offWave (radius (bigStep n)) (shortStep p)
          (shortLow n lo p) (shortHigh n hi p) x) t) := by
    by_cases membership : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem membership, outsidePolynomial, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [membership]
  unfold outsideSum outsidePairIntegral
  simp only [pointwise]
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (hoint p).const_mul ((shortWeight n) p))]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

/-- The outside part is negligible: Young's inequality plus Parseval for the band-2
polynomial plus the weighted off-wave mass bound for the atom combination. -/
theorem norm_outsideSum_le (n lo hi cap : ℕ) (nPositive : 0 < n) {S A W : ℝ} (SPositive : 0 < S)
    (ANonnegative : 0 ≤ A) (WNonnegative : 0 ≤ W)
    (aBound : ∀ m ∈ range (n + 1), ‖bandTwo n m‖ ≤ A)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W) :
    ‖outsideSum n lo hi cap‖ ≤ (1 / 2) * (S * (((n : ℝ) + 1) * A ^ 2) +
      S⁻¹ * (128 * W ^ 2 * (((bigStep n : ℕ) : ℝ) ^ 2 * (1 + Real.log ((n : ℝ) + 2)) ^ 2 +
        (radius (bigStep n))⁻¹ * (1 + Real.log ((bigStep n : ℕ) : ℝ)) ^ 3))) := by
  rw [outsideSum_eq n lo hi cap]
  have MPositive : 0 < bigStep n := bigStep_pos n nPositive
  have MBound : bigStep n ≤ n := bigStep_le n nPositive
  have bPositive : 0 < radius (bigStep n) := by unfold radius; positivity
  have FContinuous : Continuous (shiftedPolynomial n (bandTwo n)) := shiftedPolynomial_continuous n _
  have GMeasurable : Measurable (outsidePolynomial n lo hi cap) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (offWave_measurable _ _ _ _))
  have Fint : IntervalIntegrable (fun t => ‖shiftedPolynomial n (bandTwo n) t‖ ^ 2) volume 0 1 :=
    (FContinuous.norm.pow 2).intervalIntegrable 0 1
  have Gint : IntervalIntegrable (fun t => ‖outsidePolynomial n lo hi cap t‖ ^ 2) volume 0 1 :=
    intervalIntegrable_offWave_norm_sq (shortAtoms n lo hi cap) (radius (bigStep n)) shortStep
      (shortLow n lo) (shortHigh n hi) (shortWeight n)
  have Fbound : (∫ t in (0 : ℝ)..1, ‖shiftedPolynomial n (bandTwo n) t‖ ^ 2)
      ≤ ((n : ℝ) + 1) * A ^ 2 := by
    rw [shiftedPolynomial_parseval]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), A ^ 2 :=
        sum_le_sum fun m member => pow_le_pow_left₀ (norm_nonneg _) (aBound m member) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  have gRange : ∀ p ∈ shortAtoms n lo hi cap, 0 < shortStep p ∧ shortStep p ≤ bigStep n := by
    intro p member
    exact shortStep_range member
  have rRange : ∀ p ∈ shortAtoms n lo hi cap, shortHigh n hi p ≤ n / shortStep p :=
    fun p hp => Data.upper_bound (Atom := Atom) n lo hi cap p hp
  have Gbound := offWave_mass_le_weighted (shortAtoms n lo hi cap) n (bigStep n)
    (radius (bigStep n)) W MPositive MBound bPositive WNonnegative shortStep (shortLow n lo)
    (shortHigh n hi) (shortWeight n) gRange rRange wBound
  have productBound := norm_indicator_product_le SPositive
    (wide_measurable n (B2cut n) (Hcut n)).compl FContinuous.measurable GMeasurable Fint Gint
  refine productBound.trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left Fbound SPositive.le)
      (mul_le_mul_of_nonneg_left Gbound (inv_nonneg.mpr SPositive.le))) (by norm_num)

end Outside


section NearSmooth

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4OffWaveMoment DyadicMixedB4YoungIntegral DyadicMixedB4KernelControl
open DyadicMixedB4NearReplacement

theorem sum_shortWeight_le (n lo hi cap : ℕ) {W : ℝ}
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W) :
    (∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖) ≤ (bigStep n : ℝ) * W := by
  have mapsInto (p : Atom) (member : p ∈ shortAtoms n lo hi cap) :
      shortStep p ∈ Icc 1 (bigStep n) := by
    have r := shortStep_range member
    exact mem_Icc.mpr ⟨by have := r.1; omega, r.2⟩
  calc
    _ = ∑ u ∈ Icc 1 (bigStep n),
        ∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖ :=
      (sum_fiberwise_of_maps_to mapsInto _).symm
    _ ≤ ∑ _ ∈ Icc 1 (bigStep n), W := sum_le_sum wBound
    _ = _ := by simp [nsmul_eq_mul]

/-- One atom's near-window term for a single conductor `q` (integral form). -/
def nearAtom (n lo hi cap : ℕ) (p : Atom) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), bandTwo n m * ramanujan q ((m : ℤ) - n) *
    ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
      phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
        wave (shortStep p) (shortLow n lo p) (shortHigh n hi p) t

/-- The smooth-kernel factor of one atom at conductor `q`: Ramanujan sum times window kernel. -/
def smoothKernelFactor (n lo hi cap : ℕ) (p : Atom) (q m : ℕ) : ℂ :=
  ramanujan q ((m : ℤ) - n) *
    (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow n lo p)
      (shortHigh n hi p) ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℂ)

/-- One atom's near-window term for a single conductor `q` (smoothed kernel form). -/
def smoothedNearAtom (n lo hi cap : ℕ) (p : Atom) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), bandTwo n m * smoothKernelFactor n lo hi cap p q m

/-- The near sum with every window integral replaced by the smooth kernel. -/
def smoothedNearSum (n lo hi cap : ℕ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p *
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), smoothedNearAtom n lo hi cap p q

theorem nearIntegral_eq_sum_nearAtom (n lo hi cap : ℕ) (p : Atom) :
    nearIntegral n lo hi cap p =
      ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), nearAtom n lo hi cap p q := rfl

theorem norm_nearSum_replacement_le (n lo hi cap : ℕ) (nPositive : 0 < n) {A T W : ℝ}
    (ANonnegative : 0 ≤ A) (TNonnegative : 0 ≤ T)
    (aBound : ∀ m ∈ range (n + 1), ‖bandTwo n m‖ ≤ A)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W) :
    ‖nearSum n lo hi cap - smoothedNearSum n lo hi cap‖ ≤
      (A * (2 * Real.pi * (2 * radius (bigStep n))) * T ^ 2 * (2 * (n : ℝ))) *
        ((bigStep n : ℝ) * W) := by
  let radiusError := 2 * Real.pi * (2 * radius (bigStep n))
  let C := A * radiusError * T * (2 * (n : ℝ))
  let moduli (p : Atom) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  have radiusNonnegative : 0 ≤ radiusError := by
    unfold radiusError
    exact mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (DyadicMixedB4WindowKernel.radius_nonnegative _))
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cuts := cutoffs_ordered n nPositive
  have MPositive : 0 < bigStep n := bigStep_pos n nPositive
  have oneLeM : 1 ≤ bigStep n := by have := MPositive; omega
  have individual (p : Atom) (pMember : p ∈ shortAtoms n lo hi cap) (q : ℕ) (qMember : q ∈ moduli p) :
      ‖nearAtom n lo hi cap p q - smoothedNearAtom n lo hi cap p q‖ ≤ C := by
    obtain ⟨gPositive, hg⟩ := shortStep_range pMember
    obtain ⟨divisor, qAbove⟩ := mem_filter.mp qMember
    have qLower := cuts.1.trans_lt qAbove
    letI : NeZero q := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors divisor)⟩
    have qBound := (Nat.le_of_dvd gPositive (Nat.dvd_of_mem_divisors divisor)).trans
      (le_trans hg (bigStep_le n nPositive))
    have stepPositive : (0 : ℝ) < shortStep p := by exact_mod_cast gPositive
    have radiusBound : (shortStep p : ℝ) * radius (bigStep n) ≤ 1 / 2 := by
      have upper := radius_le_product (q := shortStep p) (r := 1) gPositive (by decide) hg oneLeM
      calc
        _ ≤ (shortStep p : ℝ) * (1 / (4 * (shortStep p : ℝ) * 1)) :=
          mul_le_mul_of_nonneg_left upper stepPositive.le
        _ = (1 : ℝ) / 4 := by simp only [mul_one]; field_simp
        _ ≤ _ := by norm_num
    have actual := norm_sum_windowKernel_difference_le n (bigStep n) (B2cut n) (Hcut n) q
      (shortStep p) (shortLow n lo p) (shortHigh n hi p) (bandTwo n) qLower gPositive radiusBound
      aBound ANonnegative
    have normalized : ‖nearAtom n lo hi cap p q - smoothedNearAtom n lo hi cap p q‖ ≤
        (A * radiusError) * ((q.divisors.card : ℝ) * ((n : ℝ) + q)) := by
      unfold nearAtom smoothedNearAtom smoothKernelFactor radiusError
      simpa only [mul_assoc] using actual
    refine normalized.trans ?_
    unfold C
    rw [mul_assoc (A * radiusError) T (2 * (n : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ANonnegative radiusNonnegative)
    refine mul_le_mul (tBound q qBound) ?_ (by positivity) TNonnegative
    have qReal : (q : ℝ) ≤ n := by exact_mod_cast qBound
    linarith only [qReal]
  have inner (p : Atom) (pMember : p ∈ shortAtoms n lo hi cap) :
      ‖∑ q ∈ moduli p, (nearAtom n lo hi cap p q - smoothedNearAtom n lo hi cap p q)‖ ≤ T * C := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ moduli p, C := sum_le_sum (individual p pMember)
      _ ≤ ∑ _ ∈ (shortStep p).divisors, C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => CNonnegative)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (tBound _ ((shortStep_range pMember).2.trans (bigStep_le n nPositive))) CNonnegative
  unfold nearSum smoothedNearSum nearIntegral
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖ * (T * C) := by
      refine sum_le_sum fun p membership => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner p membership) (norm_nonneg _)
    _ = (∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖) * (T * C) := (sum_mul _ _ _).symm
    _ ≤ ((bigStep n : ℝ) * W) * (T * C) :=
      mul_le_mul_of_nonneg_right (sum_shortWeight_le n lo hi cap wBound)
        (mul_nonneg TNonnegative CNonnegative)
    _ = _ := by unfold C radiusError; ring

end NearSmooth


section NearPrimitive

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4KernelControl DyadicMixedB4NearReplacement DyadicMixedB4PrimitiveAt

theorem b2cut_le (n : ℕ) (nPositive : 0 < n) : B2cut n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast nPositive) (by norm_num))

/-- One atom's near-window term with each Ramanujan sum replaced by its primitive
Dirichlet approximation. -/
def primitiveNearAtom (n lo hi cap : ℕ) (p : Atom) (q : ℕ) : ℂ :=
  ∑ a ∈ Ioc (leftLow n) (leftHigh n), (lowMoebiusWeight (Ucut n) a : ℂ) *
    ∑ b ∈ Ioc (Ucut n) (n / a), (ArithmeticFunction.vonMangoldt b : ℂ) *
      (primitiveAt q n a b *
        (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow n lo p)
          (shortHigh n hi p) ((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ) : ℂ))

/-- The near sum with every Ramanujan sum replaced by its primitive approximation. -/
def primitiveNearSum (n lo hi cap : ℕ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p *
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), primitiveNearAtom n lo hi cap p q

theorem smoothedNearAtom_hyperbola (n lo hi cap : ℕ) (p : Atom) (q : ℕ) (nPositive : 0 < n) :
    smoothedNearAtom n lo hi cap p q =
      ∑ a ∈ Ioc (leftLow n) (leftHigh n), (lowMoebiusWeight (Ucut n) a : ℂ) *
        ∑ b ∈ Ioc (Ucut n) (n / a), (ArithmeticFunction.vonMangoldt b : ℂ) *
          smoothKernelFactor n lo hi cap p q (a * b) := by
  have Bbound : B2cut n ≤ n := b2cut_le n nPositive
  exact low_band_hyperbola n (Ucut n) (leftLow n) (leftHigh n) ((Data.leftUpper_le (Atom := Atom) n).trans Bbound)
    (smoothKernelFactor n lo hi cap p q)

theorem norm_smoothedNearAtom_sub_primitive_le (n lo hi cap : ℕ) (p : Atom) (q : ℕ)
    (nPositive : 0 < n) (qLower : 1 < q) (qBound : q ≤ n) {T : ℝ} (TNonnegative : 0 ≤ T)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖smoothedNearAtom n lo hi cap p q - primitiveNearAtom n lo hi cap p q‖ ≤
      (16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) /
        (shortStep p : ℝ) * q := by
  let V : ℝ := 16 / (shortStep p : ℝ)
  let E : ℝ := (V * ((q : ℝ) * (1 + T))) * (T * (Nat.log 2 n : ℝ) * Real.log n)
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast nPositive)
  have VNonnegative : 0 ≤ V := by unfold V; positivity
  have ENonnegative : 0 ≤ E := by unfold E; positivity
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have lowBound : B2cut n ≤ n := b2cut_le n nPositive
  let K (a b : ℕ) := (windowKernel n (bigStep n) (B2cut n) (Hcut n) q
    (shortStep p) (shortLow n lo p) (shortHigh n hi p) (((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ)) : ℂ)
  have boundAt (a : ℕ) : ‖∑ b ∈ Ioc (Ucut n) (n / a), (ArithmeticFunction.vonMangoldt b : ℂ) *
      ((ramanujan q (((a * b : ℕ) : ℤ) - (n : ℤ)) - primitiveAt q n a b) * K a b)‖ ≤ E := by
    have within : Ioc (Ucut n) (n / a) ⊆ Icc 1 n := by
      intro b member
      obtain ⟨lower, upper⟩ := mem_Ioc.mp member
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper.trans (Nat.div_le_self n a)⟩
    have kernelBound (b : ℕ) (_ : b ∈ Ioc (Ucut n) (n / a)) : ‖K a b‖ ≤ V := by
      unfold K V
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_windowKernel_le _ _ _ _ _ _ _ _ _
    have estimate := norm_mangoldt_replacement_le qLower nPositive a _ within (K a) VNonnegative
      kernelBound
    refine estimate.trans ?_
    unfold E
    have rBound : reducedModulus q a ≤ n := (Nat.div_le_self q (a.gcd q)).trans qBound
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_right (tBound n le_rfl) 1) (Nat.cast_nonneg _))
        VNonnegative
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (tBound _ rBound)
        (Nat.cast_nonneg _)) logNonnegative
    · positivity
    · positivity
  rw [smoothedNearAtom_hyperbola n lo hi cap p q nPositive]
  unfold primitiveNearAtom smoothKernelFactor
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioc (leftLow n) (leftHigh n), T * E := by
      refine sum_le_sum fun a member => ?_
      have within := (mem_Ioc.mp member).2.trans ((Data.leftUpper_le (Atom := Atom) n).trans lowBound)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((abs_lowMoebiusWeight_le (Ucut n) a).trans (tBound a within))
        (by simpa only [Int.cast_sub, sub_mul, K] using boundAt a) (norm_nonneg _) TNonnegative
    _ ≤ ∑ _ ∈ Icc 1 (B2cut n), T * E := by
      refine sum_le_sum_of_subset_of_nonneg (fun a member => ?_)
        (fun _ _ _ => mul_nonneg TNonnegative ENonnegative)
      obtain ⟨lower, upper⟩ := mem_Ioc.mp member
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper.trans (Data.leftUpper_le (Atom := Atom) n)⟩
    _ = _ := by unfold E V; rw [sum_const, nsmul_eq_mul]; simp; ring

theorem norm_smoothedNearSum_sub_primitive_le (n lo hi cap : ℕ) (nPositive : 0 < n) {T W : ℝ}
    (TNonnegative : 0 ≤ T) (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W) :
    ‖smoothedNearSum n lo hi cap - primitiveNearSum n lo hi cap‖ ≤
      (16 * (B2cut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
        ((bigStep n : ℝ) * W) := by
  let C : ℝ := 16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n
  let moduli (p : Atom) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cutoffs := cutoffs_ordered n nPositive
  have inner (p : Atom) (membership : p ∈ shortAtoms n lo hi cap) :
      ‖∑ q ∈ moduli p, (smoothedNearAtom n lo hi cap p q - primitiveNearAtom n lo hi cap p q)‖ ≤
        C * T := by
    obtain ⟨positive, upper⟩ := shortStep_range membership
    have within : shortStep p ≤ n := upper.trans (bigStep_le n nPositive)
    have stepPositive : (0 : ℝ) < shortStep p := by exact_mod_cast positive
    have qBound (q : ℕ) (member : q ∈ moduli p) : q ≤ shortStep p :=
      Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors (mem_filter.mp member).1)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ moduli p, C / (shortStep p : ℝ) * (q : ℝ) := by
        exact sum_le_sum fun q member => norm_smoothedNearAtom_sub_primitive_le n lo hi cap p q
          nPositive (cutoffs.1.trans_lt (mem_filter.mp member).2) ((qBound q member).trans within)
          TNonnegative tBound
      _ ≤ ∑ _ ∈ moduli p, C := by
        refine sum_le_sum fun q member => ?_
        calc
          _ ≤ C / (shortStep p : ℝ) * (shortStep p : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast qBound q member) (by positivity)
          _ = _ := div_mul_cancel₀ _ stepPositive.ne'
      _ ≤ ∑ _ ∈ (shortStep p).divisors, C :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => CNonnegative)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_right (tBound _ within) CNonnegative
  unfold smoothedNearSum primitiveNearSum
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖ * (C * T) := by
      refine sum_le_sum fun p member => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner p member) (norm_nonneg _)
    _ = (∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖) * (C * T) := (sum_mul _ _ _).symm
    _ ≤ ((bigStep n : ℝ) * W) * (C * T) :=
      mul_le_mul_of_nonneg_right (sum_shortWeight_le n lo hi cap wBound)
        (mul_nonneg CNonnegative TNonnegative)
    _ = _ := by unfold C; ring

end NearPrimitive


section NearDyad

open Finset DyadicMixedB4Scale DyadicMixedB4ArcGeometry DyadicMixedB4EnergyTail
open DyadicMixedB4TailScale DyadicMixedB4BilinearEnergy DyadicMixedB4ModulusAggregate
open DyadicMixedB4BilinearBlock DyadicMixedB4BlockModulus DyadicMixedB4DyadicPartition
open DyadicMixedB4GcdSeries DyadicMixedB4LowBand

/-- The `a`-indices in the dyadic block `k`. -/
def shortIndicesB (n k : ℕ) : Finset ℕ :=
  (Ioc (leftLow n) (leftHigh n)).filter (fun a => Nat.log 2 a = k)

/-- The primitive near sum restricted to the dyadic `a`-block `k`. -/
def primitiveDyadSum (n lo hi cap k : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p *
    ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q),
      primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow n lo p)
        (shortHigh n hi p) (Ucut n) (shortIndicesB n k) (fun a => (lowMoebiusWeight (Ucut n) a : ℂ))

theorem primitiveNearSum_eq_sum_dyads (n lo hi cap : ℕ) (nPositive : 0 < n) :
    primitiveNearSum n lo hi cap = ∑ k ∈ dyadicIndices n, primitiveDyadSum n lo hi cap k := by
  let Q (p : Atom) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  let F (p : Atom) (q k : ℕ) := primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q
    (shortStep p) (shortLow n lo p) (shortHigh n hi p) (Ucut n) (shortIndicesB n k)
    (fun a => (lowMoebiusWeight (Ucut n) a : ℂ))
  have each (p : Atom) (q : ℕ) :
      primitiveNearAtom n lo hi cap p q = ∑ k ∈ dyadicIndices n, F p q k := by
    unfold primitiveNearAtom F shortIndicesB primitiveBlock
    exact dyadic_sum_partition _ n
      (fun a member => (mem_Ioc.mp member).2.trans ((Data.leftUpper_le (Atom := Atom) n).trans (b2cut_le n nPositive))) _
  calc
    _ = ∑ p ∈ shortAtoms n lo hi cap, (shortWeight n) p * ∑ q ∈ Q p, ∑ k ∈ dyadicIndices n, F p q k := by
      unfold primitiveNearSum
      simp only [each, Q]
    _ = ∑ p ∈ shortAtoms n lo hi cap, ∑ k ∈ dyadicIndices n, (shortWeight n) p * ∑ q ∈ Q p, F p q k := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm, mul_sum]
    _ = _ := sum_comm

set_option maxHeartbeats 900000 in
theorem norm_primitiveDyadSum_le (n lo hi cap k : ℕ) (nLower : 2 ≤ n) {T : ℝ}
    (TNonnegative : 0 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveDyadSum n lo hi cap k‖ ≤
      2048000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 6 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have nPositive : 0 < n := by omega
  have nNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have constantNonnegative : 0 ≤ 2048000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 6 *
      (n : ℝ) ^ (255 / 256 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048000)
      gcdSeriesConstant_nonnegative) (pow_nonneg TNonnegative 4))
      (pow_nonneg BNonnegative 6)) (Real.rpow_nonneg nNonneg _)
  by_cases nonempty : (shortIndicesB n k).Nonempty
  · let A := dyadicBase k
    let U := Ucut n
    let M := bigStep n
    let R := cutoffR n
    let G := Icc 1 (2 * A)
    let D := Icc 1 M
    let energy := blockEnergy n A U
    let w (a : ℕ) := (lowMoebiusWeight U a : ℂ)
    let C := T ^ 2 * (16 + 24 * Real.log ((n : ℝ) + 1))
    let Q (p : Atom) := (shortStep p).divisors.filter (fun q => R < q)
    let cost := conductorCost G D n.divisors energy
    let W := logBudget n
    have aPositive := dyadicBase_positive k
    have CNonnegative : 0 ≤ C :=
      mul_nonneg (sq_nonneg T) (add_nonneg (by norm_num : (0 : ℝ) ≤ 16)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24)
          (Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]))))
    have indicesRange : shortIndicesB n k ⊆ Ico A (2 * A) := by
      intro a member
      obtain ⟨within, equality⟩ := mem_filter.mp member
      exact mem_dyadicInterval ((Nat.zero_le _).trans_lt (mem_Ioc.mp within).1) equality
    have aUpper : A ≤ B2cut n := by
      obtain ⟨a, member⟩ := nonempty
      exact (mem_Ico.mp (indicesRange member)).1.trans ((mem_Ioc.mp (mem_filter.mp member).1).2.trans (Data.leftUpper_le (Atom := Atom) n))
    have uLower : U < 2 * A := by
      obtain ⟨a, member⟩ := nonempty
      have hUL : U ≤ leftLow n := Data.leftLower_ge (Atom := Atom) n
      exact (hUL.trans_lt (mem_Ioc.mp (mem_filter.mp member).1).1).trans
        (mem_Ico.mp (indicesRange member)).2
    have mPositive : 0 < M := bigStep_pos n nPositive
    have mBound : M ≤ n := bigStep_le n nPositive
    have radiusUpper : radius M ≤ 1 := by
      have mReal : (1 : ℝ) ≤ M := by exact_mod_cast mPositive
      have mSqPos : 0 < (M : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast mPositive.ne')
      unfold radius
      exact (div_le_one (mul_pos (by norm_num : (0 : ℝ) < 8) mSqPos)).mpr
        ((one_le_pow₀ mReal).trans (le_mul_of_one_le_left mSqPos.le (by norm_num : (1 : ℝ) ≤ 8)))
    have wBound (a : ℕ) (member : a ∈ shortIndicesB n k) : ‖w a‖ ≤ T := by
      unfold w
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lowMoebiusWeight_le U a).trans
        (divisorBound a ((mem_Ioc.mp (mem_filter.mp member).1).2.trans ((Data.leftUpper_le (Atom := Atom) n).trans (b2cut_le n nPositive))))
    have each (p : Atom) (pMember : p ∈ shortAtoms n lo hi cap) (q : ℕ) (qMember : q ∈ Q p) :
        ‖primitiveBlock n M (B2cut n) (Hcut n) q (shortStep p) (shortLow n lo p) (shortHigh n hi p)
          U (shortIndicesB n k) w‖ ≤ C / (shortStep p : ℝ) * cost q := by
      obtain ⟨divisor, _⟩ := mem_filter.mp qMember
      obtain ⟨positive, bound⟩ := shortStep_range pMember
      exact norm_primitiveBlock_le n M (B2cut n) (Hcut n) q (shortStep p) (shortLow n lo p)
        (shortHigh n hi p) U A nPositive aPositive (Nat.pos_of_mem_divisors divisor)
        ((Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors divisor)).trans bound) mBound
        radiusUpper (shortIndicesB n k) indicesRange w TNonnegative wBound divisorBound
    have WNonnegative : 0 ≤ W := BNonnegative
    have weightBound : ∀ u ∈ Icc 1 M,
        (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W := by
      intro u member
      exact fibreWeight_le n lo hi cap u member
    have mainBound := sum_weighted_moduli_le (shortAtoms n lo hi cap) shortStep
      (fun p => ‖(shortWeight n) p‖) R M mPositive WNonnegative
      (fun _ member => mem_Icc.mpr (shortStep_range member)) weightBound
      G D n.divisors energy (fun _ member => (mem_Icc.mp member).1)
      (fun _ member => (mem_Icc.mp member).1) (fun _ member => Nat.pos_of_mem_divisors member)
      (fun g _ d _ => blockEnergy_nonnegative n A U g d)
    have tailBound := sum_energy_tails_bigStep_le nLower aPositive aUpper uLower TNonnegative
      divisorBound
    have logPlus : Real.log ((n : ℝ) + 1) ≤ logBudget n :=
      (Real.log_le_log (by positivity) (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
    have CBound : C ≤ 40 * T ^ 2 * logBudget n := by
      unfold C
      calc
        _ ≤ T ^ 2 * (40 * logBudget n) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith only [logPlus, one_le_logBudget n]
        _ = _ := by ring
    have mLogNonnegative : 0 ≤ 1 + Real.log (M : ℝ) :=
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast mPositive)))
    let tail := ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ n.divisors, tailWeight R g f d * energy g d
    have tailNonnegative : 0 ≤ tail :=
      sum_nonneg fun g _ => sum_nonneg fun d _ => sum_nonneg fun f _ =>
        mul_nonneg (tailWeight_nonnegative _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _)
    have logStep : 1 + Real.log (M : ℝ) ≤ logBudget n := by
      unfold logBudget
      have mReal : (0 : ℝ) < M := by exact_mod_cast mPositive
      have mUpper : (M : ℝ) ≤ (n : ℝ) + 2 := by
        have := mBound
        exact_mod_cast (by omega : M ≤ n + 2)
      exact add_le_add_right (Real.log_le_log mReal mUpper) 1
    unfold primitiveDyadSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖(shortWeight n) p‖ * ∑ q ∈ Q p, C / (shortStep p : ℝ) * cost q := by
        refine sum_le_sum fun p member => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (each p member)))
          (norm_nonneg _)
      _ = C * (∑ p ∈ shortAtoms n lo hi cap, (‖(shortWeight n) p‖ / (shortStep p : ℝ)) *
            ∑ q ∈ Q p, cost q) := by
        conv_rhs => rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [← mul_sum]
        ring
      _ ≤ C * ((W * (1 + Real.log (M : ℝ))) * tail) :=
        mul_le_mul_of_nonneg_left mainBound CNonnegative
      _ ≤ (40 * T ^ 2 * logBudget n) * ((W * logBudget n) *
          (51200 * gcdSeriesConstant * T ^ 2 * logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ))) := by
        apply mul_le_mul CBound _ (mul_nonneg (mul_nonneg WNonnegative mLogNonnegative)
          tailNonnegative) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left logStep WNonnegative) tailBound
          tailNonnegative (mul_nonneg WNonnegative BNonnegative)
      _ = _ := by unfold W; ring
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [primitiveDyadSum, empty, primitiveBlock, constantNonnegative]

theorem norm_primitiveNearSum_le (n lo hi cap : ℕ) (nLower : 2 ≤ n) {T : ℝ}
    (TNonnegative : 0 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveNearSum n lo hi cap‖ ≤
      10240000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  let C := 2048000 * gcdSeriesConstant * T ^ 4 * logBudget n ^ 6 * (n : ℝ) ^ (255 / 256 : ℝ)
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have nNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have CNonnegative : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048000)
      gcdSeriesConstant_nonnegative) (pow_nonneg TNonnegative 4))
      (pow_nonneg BNonnegative 6)) (Real.rpow_nonneg nNonneg _)
  rw [primitiveNearSum_eq_sum_dyads n lo hi cap (by omega)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ dyadicIndices n, C :=
      sum_le_sum fun k _ => norm_primitiveDyadSum_le n lo hi cap k nLower TNonnegative divisorBound
    _ = ((Nat.log 2 n : ℝ) + 1) * C := by simp [dyadicIndices, nsmul_eq_mul]
    _ ≤ (5 * logBudget n) * C := mul_le_mul_of_nonneg_right (natLog_succ_le nLower le_rfl) CNonnegative
    _ = _ := by unfold C; ring

end NearDyad


section Finish

open Filter Finset DyadicMixedB4Scale DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4LowBand DyadicMixedB4BilinearEnergy DyadicMixedB4GcdSeries
open DyadicMixedB4ArcGeometry

def totalConstantB : ℝ := 753 + 10240000 * gcdSeriesConstant

theorem totalConstantB_nonnegative : 0 ≤ totalConstantB :=
  (add_nonneg (by norm_num) (mul_nonneg (by norm_num) gcdSeriesConstant_nonnegative))

theorem norm_deepIntegral_le (n lo hi cap : ℕ) (nLower : 2 ≤ n) (hn : 65536 ≤ n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (TLower : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖deepIntegral n lo hi cap‖ ≤ totalConstantB * finalScaleB n T := by
  let A := T ^ 2 * logBudget n
  let W := logBudget n
  have nPositive : 0 < n := by omega
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have ANonnegative : 0 ≤ A := mul_nonneg (sq_nonneg _) BNonnegative
  have WNonnegative : 0 ≤ W := BNonnegative
  have aBound (m : ℕ) (membership : m ∈ range (n + 1)) : ‖bandTwo n m‖ ≤ A := by
    have mBound : m ≤ n := Nat.le_of_lt_succ (mem_range.mp membership)
    unfold bandTwo A
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lowBandCoefficient_le (Ucut n) (leftLow n) (leftHigh n) m n mBound nPositive).trans
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (divisorBound m mBound) 2)
        (log_le_logBudget nPositive le_rfl) (Real.log_nonneg (by exact_mod_cast nPositive))
        (sq_nonneg _))
  have wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖(shortWeight n) p‖) ≤ W := by
    intro u member
    exact fibreWeight_le n lo hi cap u member
  have far := (norm_outsideSum_le n lo hi cap nPositive (outsideScaleB_positive n nPositive)
    ANonnegative WNonnegative aBound wBound).trans (outside_budget_le n nPositive hn TLower)
  have smooth := (norm_nearSum_replacement_le n lo hi cap nPositive ANonnegative TNonnegative
    aBound divisorBound wBound).trans (smoothing_budget_le n nPositive hn TLower)
  have primitive := (norm_smoothedNearSum_sub_primitive_le n lo hi cap nPositive TNonnegative
    divisorBound wBound).trans (primitive_replacement_budget_le n nLower hn TLower)
  have main : ‖primitiveNearSum n lo hi cap‖ ≤ (10240000 * gcdSeriesConstant) * finalScaleB n T :=
    (norm_primitiveNearSum_le n lo hi cap nLower TNonnegative divisorBound).trans_eq
      (by unfold finalScaleB; ring)
  have approxNorm (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  rw [deepIntegral_eq_atomSum, atomSum_eq n lo hi cap nPositive (B2cut_le_bigStep n hn) width cover]
  have triangle := norm_add_le (outsideSum n lo hi cap) (nearSum n lo hi cap)
  have first := approxNorm (nearSum n lo hi cap) (smoothedNearSum n lo hi cap)
  have second := approxNorm (smoothedNearSum n lo hi cap) (primitiveNearSum n lo hi cap)
  unfold totalConstantB
  linarith only [triangle, first, second, far, smooth, primitive, main]

theorem deepIntegral_eventually (e : ℝ) (ePositive : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ lo hi cap : ℕ, ‖deepIntegral n lo hi cap‖ ≤ e * (n : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop 65536, eventually_width_bigStep,
    eventually_cover_bigStep, eventually_finalScale_le totalConstantB_nonnegative ePositive]
    with n nLower hn width cover envelope
  obtain ⟨T, TLower, divisorBound, bound⟩ := envelope
  intro lo hi cap
  exact (norm_deepIntegral_le n lo hi cap nLower hn width cover TLower divisorBound).trans bound

end Finish

end
end B12Generic




namespace B12FiniteWaves
open Finset MeasureTheory DyadicMixedB3ShortStep
open DyadicMixedB4LowBand DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4EnergyTail DyadicMixedB4Scale
noncomputable section

variable {Atom : Type}

def pair (n L B : ℕ) (A : Finset Atom) (step lower upper : Atom → ℕ)
    (weight : Atom → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t => plainPolynomial n (fun m => (lowBandCoefficient (Ucut n) L B m : ℂ)) t *
      (∑ p ∈ A, weight p * wave (step p) (lower p) (upper p) t) * phase (-(n : ℝ) * t)) t

def data (n L B : ℕ) (A : Finset Atom) (step lower upper : Atom → ℕ)
    (weight : Atom → ℂ) (W : ℝ) (hW : 0 < W)
    (steps : ∀ p ∈ A, 0 < step p ∧ step p ≤ bigStep n)
    (weights : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ A.filter (fun p => step p = u), ‖weight p‖) ≤ W * logBudget n) :
    B12Generic.Data Atom where
  leftLower k := max (Ucut k) L
  leftUpper k := min (B2cut k) B
  leftLower_ge k := le_max_left _ _
  leftUpper_le k := min_le_left _ _
  atoms k _ _ _ := if k = n then A else ∅
  step := step
  lower _ _ := lower
  upper k _ p := min (upper p) (k / step p)
  weight _ p := weight p / (W : ℂ)
  step_range k lo hi cap p hp := by
    by_cases h : k = n
    · subst k
      exact steps p (by simpa using hp)
    · simpa [h] using hp
  upper_bound k lo hi cap p hp := min_le_right _ _
  fibre_bound k lo hi cap u hu := by
    by_cases h : k = n
    · subst k
      simp only [ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW,
        ← sum_div]
      exact (div_le_iff₀ hW).mpr (by simpa [mul_comm] using weights u hu)
    · simpa [h] using (zero_le_one.trans (one_le_logBudget k))

theorem norm_pair_le (n L B : ℕ) (A : Finset Atom) (step lower upper : Atom → ℕ)
    (weight : Atom → ℂ) (W : ℝ) (hW : 0 < W)
    (nLower : 2 ≤ n) (hn : 65536 ≤ n) (hL : Ucut n ≤ L) (hB : B ≤ B2cut n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    (steps : ∀ p ∈ A, 0 < step p ∧ step p ≤ bigStep n)
    (ends : ∀ p ∈ A, upper p ≤ n / step p)
    (weights : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ A.filter (fun p => step p = u), ‖weight p‖) ≤ W * logBudget n)
    {T : ℝ} (TLower : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖pair n L B A step lower upper weight‖ ≤
      W * B12Generic.totalConstantB * finalScaleB n T := by
  letI D : B12Generic.Data Atom := data n L B A step lower upper weight W hW steps weights
  have estimate := B12Generic.norm_deepIntegral_le n 0 0 0 nLower hn width cover TLower divisorBound
  have heq : B12Generic.deepIntegral n 0 0 0 = pair n L B A step lower upper weight / (W : ℂ) := by
    unfold B12Generic.deepIntegral pair
    have low_eq : B12Generic.leftLow n = L := by
      change max (Ucut n) L = L
      exact max_eq_right hL
    have high_eq : B12Generic.leftHigh n = B := by
      change min (B2cut n) B = B
      exact min_eq_right hB
    have atoms_eq : B12Generic.shortAtoms n 0 0 0 = A := by
      change (if n = n then A else ∅) = A
      simp
    have band_eq : B12Generic.bandTwo n =
        (fun m => (lowBandCoefficient (Ucut n) L B m : ℂ)) := by
      funext m
      simp only [B12Generic.bandTwo, low_eq, high_eq]
    have pointwise (t : ℝ) :
        (wide n (B2cut n) (Hcut n))ᶜ.indicator
          (fun x => plainPolynomial n (B12Generic.bandTwo n) x *
            (∑ p ∈ B12Generic.shortAtoms n 0 0 0,
              B12Generic.shortWeight n p * wave (B12Generic.shortStep p)
                (B12Generic.shortLow n 0 p) (B12Generic.shortHigh n 0 p) x) * phase (-(n : ℝ) * x)) t =
        ((wide n (B2cut n) (Hcut n))ᶜ.indicator
          (fun x => plainPolynomial n (fun m => (lowBandCoefficient (Ucut n) L B m : ℂ)) x *
            (∑ p ∈ A, weight p * wave (step p) (lower p) (upper p) x) * phase (-(n : ℝ) * x)) t) / (W : ℂ) := by
      by_cases ht : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
      · simp only [Set.indicator_of_mem ht, band_eq, atoms_eq]
        have each : (∑ p ∈ A, B12Generic.shortWeight n p * wave (B12Generic.shortStep p)
            (B12Generic.shortLow n 0 p) (B12Generic.shortHigh n 0 p) t) =
            (∑ p ∈ A, weight p * wave (step p) (lower p) (upper p) t) / (W : ℂ) := by
          rw [sum_div]
          apply sum_congr rfl
          intro p hp
          change weight p / (W : ℂ) * wave (step p) (lower p) (min (upper p) (n / step p)) t = _
          rw [min_eq_left (ends p hp)]
          ring
        rw [each]
        ring
      · simp [ht]
    simp_rw [pointwise]
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW] at estimate
  exact (div_le_iff₀ hW).mp estimate |>.trans_eq (by ring)

end
end B12FiniteWaves




namespace B12TypeI
open Finset MeasureTheory ArithmeticFunction
open DyadicMixedB3ShortStep DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4Arithmetic DyadicMixedB4LowBand
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def trunc (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ D then f k else 0, by simp⟩
def mob : ArithmeticFunction ℝ := ArithmeticFunction.moebius
def smallMu (n : ℕ) := trunc mob (Ucut n)
def smallLambda (n : ℕ) := trunc vonMangoldt (Ucut n)
def logPart (n : ℕ) := smallMu n * ArithmeticFunction.log
def shortFactor (n : ℕ) := smallMu n * smallLambda n
def zetaPart (n : ℕ) := shortFactor n * (ζ : ArithmeticFunction ℝ)
def Lpart (n : ℕ) := logPart n - zetaPart n + smallLambda n
def Rpart (n : ℕ) :=
  (mob - smallMu n) * (vonMangoldt - smallLambda n) * (ζ : ArithmeticFunction ℝ)

theorem vaughan_identity (n : ℕ) : Lpart n + Rpart n = vonMangoldt := by
  unfold Lpart Rpart logPart zetaPart shortFactor
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  have inv : mob * (ζ : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (mob * (ζ : ArithmeticFunction ℝ)) * vonMangoldt +
        (1 - mob * (ζ : ArithmeticFunction ℝ)) * smallLambda n := by ring
    _ = _ := by rw [inv]; simp

def band (n lo hi : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ Ucut n < m / a),
    lowMoebiusWeight (Ucut n) a * w (m / a)

theorem band_add (n lo hi : ℕ) (u v : ℕ → ℝ) :
    band n lo hi (fun k => u k + v k) = fun m => band n lo hi u m + band n lo hi v m := by
  funext m
  simp only [band, mul_add, sum_add_distrib]

theorem band_sub (n lo hi : ℕ) (u v : ℕ → ℝ) :
    band n lo hi (fun k => u k - v k) = fun m => band n lo hi u m - band n lo hi v m := by
  funext m
  simp only [band, mul_sub, sum_sub_distrib]

theorem band_Lpart (n lo hi : ℕ) :
    band n lo hi (Lpart n) = fun m =>
      band n lo hi (logPart n) m - band n lo hi (zetaPart n) m := by
  funext m
  unfold band
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  have hb := (mem_filter.mp ha).2.2.2
  change lowMoebiusWeight (Ucut n) a *
    ((logPart n) (m / a) - (zetaPart n) (m / a) +
      (if m / a ≤ Ucut n then vonMangoldt (m / a) else 0)) = _
  rw [if_neg (not_le.mpr hb)]
  ring

theorem band_polynomial (n lo hi : ℕ) (hiBound : hi ≤ n) (w : ℕ → ℝ) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi w m : ℂ)) t =
      ∑ a ∈ Ioc lo hi, (lowMoebiusWeight (Ucut n) a : ℂ) *
        ∑ b ∈ Ioc (Ucut n) (n / a), (w b : ℂ) * phase (((a * b : ℕ) : ℝ) * t) := by
  let term (a b : ℕ) : ℂ := (lowMoebiusWeight (Ucut n) a : ℂ) *
    ((w b : ℂ) * phase (((a * b : ℕ) : ℝ) * t))
  let supported (a b : ℕ) : ℂ := if lo < a ∧ a ≤ hi ∧ Ucut n < b then term a b else 0
  have partition : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  unfold plainPolynomial
  rw [partition, sum_insert (by simp)]
  simp only [band, Nat.divisors_zero, filter_empty, sum_empty, Complex.ofReal_zero, zero_mul, zero_add]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, supported a (m / a) := by
      apply sum_congr rfl
      intro m hm
      rw [Complex.ofReal_sum, sum_mul, sum_filter]
      apply sum_congr rfl
      intro a ha
      by_cases h : lo < a ∧ a ≤ hi ∧ Ucut n < m / a
      · simp only [supported, term, if_pos h, Complex.ofReal_mul,
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
        ring
      · simp [supported, h]
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n / a), supported a b := finite_divisor_hyperbola n supported
    _ = ∑ a ∈ (Icc 1 n).filter (fun a => lo < a ∧ a ≤ hi),
        ∑ b ∈ (Icc 1 (n / a)).filter (fun b => Ucut n < b), term a b := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      by_cases h : lo < a ∧ a ≤ hi
      · rw [if_pos h, sum_filter]
        exact sum_congr rfl fun b _ => by simp [supported, h.1, h.2]
      · rw [if_neg h]
        exact sum_eq_zero fun b _ => if_neg (fun hb => h ⟨hb.1, hb.2.1⟩)
    _ = _ := by
      have outer : (Icc 1 n).filter (fun a => lo < a ∧ a ≤ hi) = Ioc lo hi := by
        ext a; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
      have inner (a : ℕ) : (Icc 1 (n / a)).filter (fun b => Ucut n < b) = Ioc (Ucut n) (n / a) := by
        ext b; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
      simp_rw [outer, inner, term, ← mul_sum]

/- Exact convolution and Abel identities adapted from B13BilateralVaughanReduction, Apache-2.0. -/
theorem zeta_cofactor_sum_eq_waves (n U a S : ℕ) (f : ArithmeticFunction ℝ)
    (truncated : ∀ s, S < s → f s = 0) (t : ℝ) :
    (∑ y ∈ Ioc U (n / a), (((f * (ζ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) y : ℝ) : ℂ) * phase (((a * y : ℕ) : ℝ) * t)) =
      ∑ s ∈ Icc 1 S, (f s : ℂ) * wave (a * s) (U / s) (n / (a * s)) t := by
  let N := n / a
  let term (s k : ℕ) :=
    if U < s * k then (f s : ℂ) * phase (((a * s * k : ℕ) : ℝ) * t) else 0
  let F (s : ℕ) := (f s : ℂ) * wave (a * s) (U / s) (n / (a * s)) t
  have inside : (Icc 1 N).filter (fun y => U < y) = Ioc U N := by
    ext y
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have ordered (s : ℕ) (hs : 0 < s) :
      (Icc 1 (N / s)).filter (fun k => U < s * k) = Ioc (U / s) (n / (a * s)) := by
    unfold N
    rw [Nat.div_div_eq_div_mul]
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc]
    have same : U / s < k ↔ U < s * k := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hs)
    rw [same]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · intro h
      have kPos : 0 < k := Nat.pos_of_ne_zero (fun zero => by simp [zero] at h)
      exact ⟨⟨kPos,h.2⟩,h.1⟩
  calc
    _ = ∑ y ∈ Icc 1 N, ∑ s ∈ y.divisors, term s (y / s) := by
      rw [← inside, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : U < y
      · simp only [h, ite_true, coe_mul_zeta_apply, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun s hs => ?_
        have div : s * (y / s) = y := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)
        have multiplied : a * s * (y / s) = a * y := by rw [Nat.mul_assoc,div]
        simp only [term, div, multiplied, h, ite_true]
      · simp only [h, ite_false]
        symm
        refine sum_eq_zero fun s hs => ?_
        simp [term, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs), h]
    _ = ∑ s ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / s), term s k := finite_divisor_hyperbola N term
    _ = ∑ s ∈ Icc 1 N, F s := by
      refine sum_congr rfl fun s hs => ?_
      unfold F wave
      rw [mul_sum, ← ordered s (mem_Icc.mp hs).1, sum_filter]
    _ = ∑ s ∈ Icc 1 (max N S), F s := by
      refine sum_subset (fun s hs => mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans (le_max_left ..)⟩)
        fun s hs outside => ?_
      have large : N < s := by
        exact lt_of_not_ge (fun hi => outside (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,hi⟩))
      have zero : n / (a*s) = 0 := by
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt large
      simp [F, wave, zero]
    _ = _ := by
      symm
      refine sum_subset (fun s hs => mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans (le_max_right ..)⟩)
        fun s hs outside => ?_
      have large : S < s := lt_of_not_ge (fun hi => outside (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,hi⟩))
      simp [F, truncated s large]

private theorem telescoping_Ico {G : Type*} [AddCommGroup G] {a b : ℕ}
    (ord : a ≤ b) (f : ℕ → G) :
    (∑ j ∈ Ico a b, (f (j + 1) - f j)) = f b - f a := by
  rw [sum_Ico_eq_sum_range]
  have addBack : a + (b - a) = b := Nat.add_sub_of_le ord
  simpa only [Nat.add_assoc, addBack, Nat.add_zero] using sum_range_sub (fun j => f (a + j)) (b - a)


def suffixLogIncrement (l j : ℕ) : ℝ :=
  Real.log (j + 1 : ℕ) - if j = l then 0 else Real.log j

private theorem suffix_log_increment_nonneg {l j : ℕ} (h : l ≤ j) :
    0 ≤ suffixLogIncrement l j := by
  by_cases hEq : j = l
  · simpa [suffixLogIncrement, hEq] using
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le l) : (1 : ℝ) ≤ (l+1 : ℕ))
  · have jPos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [suffixLogIncrement, if_neg hEq]
    exact sub_nonneg.mpr (Real.log_le_log jPos (by exact_mod_cast Nat.le_succ j))

private theorem suffix_log_increment_sum {l k : ℕ} (h : l < k) :
    (∑ j ∈ Ico l k, suffixLogIncrement l j) = Real.log k := by
  rw [← sum_Ico_consecutive _ (Nat.le_succ l) (Nat.succ_le_iff.mpr h), Nat.Ico_succ_singleton, sum_singleton]
  have tail : (∑ j ∈ Ico (l+1) k, suffixLogIncrement l j) =
      Real.log k - Real.log (l+1 : ℕ) := by
    calc
      _ = ∑ j ∈ Ico (l+1) k, (Real.log (j+1 : ℕ) - Real.log j) := by
        refine sum_congr rfl fun j hj => ?_
        exact by simp [suffixLogIncrement, (show j ≠ l by have := (mem_Ico.mp hj).1; omega)]
      _ = _ := telescoping_Ico (Nat.succ_le_iff.mpr h) (fun j => Real.log (j : ℝ))
  rw [tail]
  simp [suffixLogIncrement]

theorem log_wave_suffix_weights_le (l r : ℕ) :
    (∑ j ∈ Ico l r, ‖(suffixLogIncrement l j : ℂ)‖) ≤ Real.log r := by
  by_cases h : l < r
  · have same : (∑ j ∈ Ico l r, ‖(suffixLogIncrement l j : ℂ)‖) =
        ∑ j ∈ Ico l r, suffixLogIncrement l j := by
      refine sum_congr rfl fun j hj => ?_
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (suffix_log_increment_nonneg (mem_Ico.mp hj).1)]
    rw [same, suffix_log_increment_sum h]
  · rw [Ico_eq_empty_of_le (le_of_not_gt h), sum_empty]
    cases r with
    | zero => simp
    | succ r => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))

theorem log_wave_eq_weighted_suffixes (v l r : ℕ) (t : ℝ) :
    (∑ k ∈ Ioc l r, (Real.log k : ℂ) * phase (((v * k : ℕ) : ℝ) * t)) =
      ∑ j ∈ Ico l r, (suffixLogIncrement l j : ℂ) * wave v j r t := by
  let e (k : ℕ) := phase (((v*k : ℕ) : ℝ) * t)
  symm
  calc
    _ = ∑ j ∈ Ico l r, ∑ k ∈ Ioc l r,
        if j < k then (suffixLogIncrement l j : ℂ) * e k else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have same : (Ioc l r).filter (fun k => j < k) = Ioc j r := by
        ext k
        simp only [mem_filter, mem_Ioc]
        have := (mem_Ico.mp hj).1
        omega
      rw [← sum_filter, same]
      unfold wave
      rw [mul_sum]
    _ = ∑ k ∈ Ioc l r, ∑ j ∈ Ico l r,
        if j < k then (suffixLogIncrement l j : ℂ) * e k else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      have same : (Ico l r).filter (fun j => j < k) = Ico l k := by
        ext j
        simp only [mem_filter, mem_Ico]
        have := (mem_Ioc.mp hk).2
        omega
      rw [← sum_filter, same, ← sum_mul, ← Complex.ofReal_sum, suffix_log_increment_sum (mem_Ioc.mp hk).1]
def logarithmicWave (v l r : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc l r, (Real.log k : ℂ) * phase (((v * k : ℕ) : ℝ) * t)

theorem log_cofactor_sum_eq_waves (n U a S : ℕ) (f : ArithmeticFunction ℝ)
    (truncated : ∀ s, S < s → f s = 0) (t : ℝ) :
    (∑ y ∈ Ioc U (n / a), (((f * ArithmeticFunction.log : ArithmeticFunction ℝ) y : ℝ) : ℂ) * phase (((a * y : ℕ) : ℝ) * t)) =
      ∑ s ∈ Icc 1 S, (f s : ℂ) * logarithmicWave (a * s) (U / s) (n / (a * s)) t := by
  let N := n / a
  let term (s k : ℕ) :=
    if U < s * k then (f s : ℂ) * (Real.log k : ℂ) * phase (((a * s * k : ℕ) : ℝ) * t) else 0
  let F (s : ℕ) := (f s : ℂ) * logarithmicWave (a * s) (U / s) (n / (a * s)) t
  have inside : (Icc 1 N).filter (fun y => U < y) = Ioc U N := by
    ext y
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have ordered (s : ℕ) (hs : 0 < s) :
      (Icc 1 (N / s)).filter (fun k => U < s * k) = Ioc (U / s) (n / (a * s)) := by
    unfold N
    rw [Nat.div_div_eq_div_mul]
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc]
    have same : U / s < k ↔ U < s * k := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hs)
    rw [same]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · intro h
      have kPos : 0 < k := Nat.pos_of_ne_zero (fun zero => by simp [zero] at h)
      exact ⟨⟨kPos,h.2⟩,h.1⟩
  have coefficients (y : ℕ) : (f * ArithmeticFunction.log : ArithmeticFunction ℝ) y =
      ∑ s ∈ y.divisors, f s * Real.log (y / s : ℕ) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun s k => f s * ArithmeticFunction.log k)]
    rfl
  calc
    _ = ∑ y ∈ Icc 1 N, ∑ s ∈ y.divisors, term s (y / s) := by
      rw [← inside, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : U < y
      · simp only [h, ite_true, coefficients, Complex.ofReal_sum, sum_mul, Complex.ofReal_mul]
        refine sum_congr rfl fun s hs => ?_
        have div : s * (y / s) = y := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)
        have multiplied : a * s * (y / s) = a * y := by rw [Nat.mul_assoc,div]
        simp only [term, div, multiplied, h, ite_true]
      · simp only [h, ite_false]
        symm
        refine sum_eq_zero fun s hs => ?_
        simp [term, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs), h]
    _ = ∑ s ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / s), term s k := finite_divisor_hyperbola N term
    _ = ∑ s ∈ Icc 1 N, F s := by
      refine sum_congr rfl fun s hs => ?_
      unfold F logarithmicWave
      rw [mul_sum, ← ordered s (mem_Icc.mp hs).1, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hit : U < s * k <;> simp [term, hit, mul_assoc]
    _ = ∑ s ∈ Icc 1 (max N S), F s := by
      refine sum_subset (fun s hs => mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans (le_max_left ..)⟩)
        fun s hs outside => ?_
      have large : N < s := by
        exact lt_of_not_ge (fun hi => outside (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,hi⟩))
      have zero : n / (a*s) = 0 := by
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt large
      simp [F, logarithmicWave, zero]
    _ = _ := by
      symm
      refine sum_subset (fun s hs => mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans (le_max_right ..)⟩)
        fun s hs outside => ?_
      have large : S < s := lt_of_not_ge (fun hi => outside (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,hi⟩))
      simp [truncated s large]


theorem band_zeta_series (n lo hi S : ℕ) (hiBound : hi ≤ n) (f : ArithmeticFunction ℝ)
    (truncated : ∀ s, S < s → f s = 0) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi (fun b => (f * (ζ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) b) m : ℂ)) t =
      ∑ i ∈ (Ioc lo hi) ×ˢ Icc 1 S,
        (lowMoebiusWeight (Ucut n) i.1 : ℂ) * (f i.2 : ℂ) *
          wave (i.1 * i.2) (Ucut n / i.2) (n / (i.1 * i.2)) t := by
  rw [band_polynomial n lo hi hiBound]
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro a ha
  rw [zeta_cofactor_sum_eq_waves n (Ucut n) a S f truncated t, mul_sum]
  exact sum_congr rfl fun s hs => by ring

theorem band_log_series (n lo hi S : ℕ) (hiBound : hi ≤ n) (f : ArithmeticFunction ℝ)
    (truncated : ∀ s, S < s → f s = 0) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi (fun b => (f * ArithmeticFunction.log : ArithmeticFunction ℝ) b) m : ℂ)) t =
      ∑ i ∈ (Ioc lo hi) ×ˢ Icc 1 S,
        (lowMoebiusWeight (Ucut n) i.1 : ℂ) * (f i.2 : ℂ) *
          logarithmicWave (i.1 * i.2) (Ucut n / i.2) (n / (i.1 * i.2)) t := by
  rw [band_polynomial n lo hi hiBound]
  rw [Finset.sum_product]
  apply sum_congr rfl
  intro a ha
  rw [log_cofactor_sum_eq_waves n (Ucut n) a S f truncated t, mul_sum]
  exact sum_congr rfl fun s hs => by ring

abbrev Index := ℕ × ℕ
def items (lo hi S : ℕ) : Finset Index := (Ioc lo hi) ×ˢ Icc 1 S
def step (i : Index) : ℕ := i.1 * i.2
def lower (n : ℕ) (i : Index) := Ucut n / i.2
def upper (n : ℕ) (i : Index) := n / step i
def weight (n : ℕ) (f : ArithmeticFunction ℝ) (i : Index) : ℂ :=
  (lowMoebiusWeight (Ucut n) i.1 : ℂ) * (f i.2 : ℂ)

def logItems (n lo hi S : ℕ) : Finset (Σ _ : Index, ℕ) :=
  (items lo hi S).sigma (fun i => Ico (lower n i) (upper n i))
def logWeight (n : ℕ) (f : ArithmeticFunction ℝ) (i : Σ _ : Index, ℕ) : ℂ :=
  weight n f i.1 * (suffixLogIncrement (lower n i.1) i.2 : ℂ)

theorem logarithmicWave_suffixes (v l r : ℕ) (t : ℝ) :
    logarithmicWave v l r t = ∑ j ∈ Ico l r, (suffixLogIncrement l j : ℂ) * wave v j r t :=
  log_wave_eq_weighted_suffixes v l r t

theorem band_log_suffix_series (n lo hi S : ℕ) (hiBound : hi ≤ n) (f : ArithmeticFunction ℝ)
    (truncated : ∀ s, S < s → f s = 0) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi (fun b => (f * ArithmeticFunction.log : ArithmeticFunction ℝ) b) m : ℂ)) t =
      ∑ i ∈ logItems n lo hi S,
        logWeight n f i * wave (step i.1) i.2 (upper n i.1) t := by
  rw [band_log_series n lo hi S hiBound f truncated t]
  simp only [logItems, sum_sigma, logWeight, weight, step, lower, upper, items,
    logarithmicWave_suffixes, mul_sum, mul_assoc]

theorem norm_weight_le (n : ℕ) (f : ArithmeticFunction ℝ) (T E : ℝ)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (factorBound : ∀ s ≤ n, ‖(f s : ℂ)‖ ≤ E)
    (i : Index) (ha : i.1 ≤ n) (hs : i.2 ≤ n) :
    ‖weight n f i‖ ≤ T * E := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((abs_lowMoebiusWeight_le (Ucut n) i.1).trans (divisorBound i.1 ha))
    (factorBound i.2 hs) (norm_nonneg _) hT

theorem fibre_weight_le (n lo hi S : ℕ) (f : ArithmeticFunction ℝ) (T E : ℝ)
    (hn : 0 < n) (hT : 0 ≤ T) (hE : 0 ≤ E) (hiBound : hi ≤ n) (SBound : S ≤ n)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (factorBound : ∀ s ≤ n, ‖(f s : ℂ)‖ ≤ E)
    (u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (∑ i ∈ (items lo hi S).filter (fun i => step i = u), ‖weight n f i‖) ≤ T ^ 2 * E := by
  let chosen := (items lo hi S).filter (fun i => step i = u)
  have count : chosen.card ≤ u.divisors.card := by
    apply card_le_card_of_injOn (fun i : Index => i.1)
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact Nat.mem_divisors.mpr ⟨⟨i.2, h.symm⟩, hu.ne'⟩
    · intro i hi j hj hij
      have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hi' := mem_product.mp (mem_filter.mp hi).1
      have hp : 0 < i.1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp hi'.1).1
      have hs : i.2 = j.2 := Nat.eq_of_mul_eq_mul_left hp (by simpa [step, hij] using heq)
      exact Prod.ext hij hs
  have countReal : (chosen.card : ℝ) ≤ T :=
    (show (chosen.card : ℝ) ≤ u.divisors.card by exact_mod_cast count).trans (divisorBound u hun)
  calc
    _ ≤ ∑ _ ∈ chosen, T * E := by
      apply sum_le_sum
      intro i hi
      have hm := mem_product.mp (mem_filter.mp hi).1
      exact norm_weight_le n f T E hT hE divisorBound factorBound i
        ((mem_Ioc.mp hm.1).2.trans hiBound) ((mem_Icc.mp hm.2).2.trans SBound)
    _ = (chosen.card : ℝ) * (T * E) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T * (T * E) := mul_le_mul_of_nonneg_right countReal (mul_nonneg hT hE)
    _ = _ := by ring

theorem fibre_log_weight_le (n lo hi S : ℕ) (f : ArithmeticFunction ℝ) (T E : ℝ)
    (hn : 0 < n) (hT : 0 ≤ T) (hE : 0 ≤ E) (hiBound : hi ≤ n) (SBound : S ≤ n)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (factorBound : ∀ s ≤ n, ‖(f s : ℂ)‖ ≤ E)
    (u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (∑ i ∈ (logItems n lo hi S).filter (fun i => step i.1 = u), ‖logWeight n f i‖) ≤
      T ^ 2 * E * DyadicMixedB4EnergyTail.logBudget n := by
  let chosen := (items lo hi S).filter (fun i => step i = u)
  let windows (i : Index) := Ico (lower n i) (upper n i)
  have same : (logItems n lo hi S).filter (fun i => step i.1 = u) = chosen.sigma windows := by
    ext i
    simp only [logItems, chosen, windows, mem_filter, mem_sigma]
    tauto
  have logMass (i : Index) :
      (∑ j ∈ windows i, ‖(suffixLogIncrement (lower n i) j : ℂ)‖) ≤
        DyadicMixedB4EnergyTail.logBudget n := by
    apply (log_wave_suffix_weights_le (lower n i) (upper n i)).trans
    by_cases hz : upper n i = 0
    · simpa [hz] using (zero_le_one.trans (DyadicMixedB4EnergyTail.one_le_logBudget n))
    · exact DyadicMixedB4TailScale.log_le_logBudget (Nat.pos_of_ne_zero hz)
        (Nat.div_le_self n (step i))
  rw [same, sum_sigma]
  simp only [logWeight, norm_mul]
  calc
    _ = ∑ i ∈ chosen, ‖weight n f i‖ *
        ∑ j ∈ windows i, ‖(suffixLogIncrement (lower n i) j : ℂ)‖ := by simp only [mul_sum]
    _ ≤ ∑ i ∈ chosen, ‖weight n f i‖ * DyadicMixedB4EnergyTail.logBudget n :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (logMass i) (norm_nonneg _)
    _ = (∑ i ∈ chosen, ‖weight n f i‖) * DyadicMixedB4EnergyTail.logBudget n := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (fibre_weight_le n lo hi S f T E hn hT hE hiBound SBound divisorBound factorBound u hu hun)
      (zero_le_one.trans (DyadicMixedB4EnergyTail.one_le_logBudget n))

end
end B12TypeI




namespace B12Actual
open Finset ArithmeticFunction
open DyadicMixedB3ShortStep DyadicMixedB4Geometric DyadicMixedB4ArcDecomposition
open DyadicMixedB4LowBand DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
open B12TypeI
noncomputable section

theorem smallMu_short (n s : ℕ) (hs : Ucut n < s) : smallMu n s = 0 := by
  simp [smallMu, trunc, not_le.mpr hs]

theorem shortFactor_short (n s : ℕ) (hs : Ucut n * Ucut n < s) : shortFactor n s = 0 := by
  rw [shortFactor, ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro i hi
  have eq := (Nat.mem_divisorsAntidiagonal.mp hi).1
  by_cases hl : i.1 ≤ Ucut n
  · have hr : ¬ i.2 ≤ Ucut n := by
      intro h
      have prod := Nat.mul_le_mul hl h
      rw [eq] at prod
      omega
    change smallMu n i.1 * smallLambda n i.2 = 0
    simp [smallLambda, trunc, hr]
  · change smallMu n i.1 * smallLambda n i.2 = 0
    simp [smallMu, trunc, hl]

theorem norm_smallMu (n s : ℕ) : ‖(smallMu n s : ℂ)‖ ≤ 1 := by
  by_cases hs : s ≤ Ucut n
  · simpa [smallMu, trunc, mob, hs, Complex.norm_real, Real.norm_eq_abs] using
      (show |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s))
  · simp [smallMu, trunc, hs]

theorem norm_mangoldt (n s : ℕ) (hs : s ≤ n) : ‖(vonMangoldt s : ℂ)‖ ≤ logBudget n := by
  by_cases hz : s = 0
  · simp [hz, zero_le_one.trans (one_le_logBudget n)]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_le_logBudget (Nat.pos_of_ne_zero hz) hs)

theorem norm_shortFactor (n s : ℕ) (hs : s ≤ n) {T : ℝ}
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖(shortFactor n s : ℂ)‖ ≤ T * logBudget n := by
  rw [shortFactor, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => smallMu n a * smallLambda n b), Complex.ofReal_sum]
  calc
    _ ≤ ∑ a ∈ s.divisors, ‖((smallMu n a * smallLambda n (s / a) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ s.divisors, logBudget n := by
      apply sum_le_sum
      intro a ha
      rw [Complex.ofReal_mul, norm_mul]
      have hg : ‖(smallLambda n (s / a) : ℂ)‖ ≤ logBudget n := by
        by_cases h : s / a ≤ Ucut n
        · simpa [smallLambda, trunc, h] using norm_mangoldt n (s / a) ((Nat.div_le_self s a).trans hs)
        · simp [smallLambda, trunc, h, zero_le_one.trans (one_le_logBudget n)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_smallMu n a)).trans hg
    _ = (s.divisors.card : ℝ) * logBudget n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (divisorBound s hs) (zero_le_one.trans (one_le_logBudget n))

abbrev Idx := (Σ _ : B12TypeI.Index, ℕ) ⊕ B12TypeI.Index
def atoms (n lo hi : ℕ) : Finset Idx :=
  (logItems n lo hi (Ucut n)).disjSum (items lo hi (Ucut n * Ucut n))
def step (i : Idx) : ℕ := Sum.elim (fun i => B12TypeI.step i.1) B12TypeI.step i
def lower (n : ℕ) (i : Idx) : ℕ := Sum.elim (fun i => i.2) (B12TypeI.lower n) i
def upper (n : ℕ) (i : Idx) : ℕ := Sum.elim (fun i => B12TypeI.upper n i.1) (B12TypeI.upper n) i
def weight (n : ℕ) (i : Idx) : ℂ :=
  Sum.elim (logWeight n (smallMu n)) (fun i => -B12TypeI.weight n (shortFactor n) i) i

theorem upper_le (n : ℕ) (i : Idx) : upper n i ≤ n / step i := by
  cases i <;> rfl

theorem series (n lo hi : ℕ) (hiBound : hi ≤ n) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi (Lpart n) m : ℂ)) t =
      ∑ i ∈ atoms n lo hi, weight n i * wave (step i) (lower n i) (upper n i) t := by
  rw [band_Lpart]
  have poly_sub (u v : ℕ → ℝ) :
      plainPolynomial n (fun m => ((u m - v m : ℝ) : ℂ)) t =
        plainPolynomial n (fun m => (u m : ℂ)) t - plainPolynomial n (fun m => (v m : ℂ)) t := by
    simp only [plainPolynomial, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  rw [poly_sub]
  rw [show logPart n = smallMu n * ArithmeticFunction.log by rfl,
    show zetaPart n = shortFactor n * (ζ : ArithmeticFunction ℝ) by rfl]
  rw [band_log_suffix_series n lo hi (Ucut n) hiBound (smallMu n) (smallMu_short n) t,
    band_zeta_series n lo hi (Ucut n * Ucut n) hiBound (shortFactor n) (shortFactor_short n) t]
  simp only [atoms, sum_disjSum, weight, step, lower, upper, Sum.elim_inl, Sum.elim_inr,
    neg_mul, sum_neg_distrib, items, B12TypeI.weight, B12TypeI.step, B12TypeI.lower, B12TypeI.upper]
  ring

theorem step_range (n lo hi : ℕ) (hn : 0 < n) (hiBound : hi ≤ B2cut n)
    (cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n) :
    ∀ i ∈ atoms n lo hi, 0 < step i ∧ step i ≤ bigStep n := by
  have up : 0 < Ucut n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  intro i hi
  cases i with
  | inl i =>
    have h := (mem_sigma.mp (inl_mem_disjSum.mp hi)).1
    obtain ⟨ha, hs⟩ := mem_product.mp h
    have ap : 0 < i.1.1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
    have sp := (mem_Icc.mp hs).1
    change 0 < i.1.1 * i.1.2 ∧ i.1.1 * i.1.2 ≤ bigStep n
    refine ⟨Nat.mul_pos ap sp, (Nat.mul_le_mul ((mem_Ioc.mp ha).2.trans hiBound)
      ((mem_Icc.mp hs).2.trans ?_)).trans cap⟩
    simpa using Nat.mul_le_mul_left (Ucut n) (show 1 ≤ Ucut n from up)
  | inr i =>
    obtain ⟨ha, hs⟩ := mem_product.mp (inr_mem_disjSum.mp hi)
    have ap : 0 < i.1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
    change 0 < i.1 * i.2 ∧ i.1 * i.2 ≤ bigStep n
    exact ⟨Nat.mul_pos ap (mem_Icc.mp hs).1,
      (Nat.mul_le_mul ((mem_Ioc.mp ha).2.trans hiBound) (mem_Icc.mp hs).2).trans cap⟩

theorem fibre_bound (n lo hi : ℕ) (hn : 0 < n) (hiBound : hi ≤ n)
    (SBound : Ucut n * Ucut n ≤ n) {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (∑ i ∈ (atoms n lo hi).filter (fun i => step i = u), ‖weight n i‖) ≤
      (2 * T ^ 3) * logBudget n := by
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have L0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have up : 0 < Ucut n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have Ule : Ucut n ≤ Ucut n * Ucut n := by
    simpa using Nat.mul_le_mul_left (Ucut n) (show 1 ≤ Ucut n from up)
  have left := fibre_log_weight_le n lo hi (Ucut n) (smallMu n) T 1 hn T0 zero_le_one
    hiBound (Ule.trans SBound) divisorBound (fun s hs => norm_smallMu n s) u hu hun
  have right := fibre_weight_le n lo hi (Ucut n * Ucut n) (shortFactor n) T (T * logBudget n)
    hn T0 (mul_nonneg T0 L0) hiBound SBound divisorBound
    (fun s hs => norm_shortFactor n s hs divisorBound) u hu hun
  have same : (∑ i ∈ (atoms n lo hi).filter (fun i => step i = u), ‖weight n i‖) =
      (∑ i ∈ (logItems n lo hi (Ucut n)).filter (fun i => B12TypeI.step i.1 = u),
        ‖logWeight n (smallMu n) i‖) +
      (∑ i ∈ (items lo hi (Ucut n * Ucut n)).filter (fun i => B12TypeI.step i = u),
        ‖B12TypeI.weight n (shortFactor n) i‖) := by
    unfold atoms
    rw [sum_filter, sum_disjSum]
    simp only [step, weight, Sum.elim_inl, Sum.elim_inr, norm_neg, sum_filter]
    rfl
  rw [same]
  have hp : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ T1 (by decide)
  have h := add_le_add left right
  nlinarith only [h, mul_le_mul_of_nonneg_right hp L0]

end
end B12Actual




/- Geometric estimates adapted from FrontierType2B3B4; authors and licenses are recorded in the cited source. -/
namespace B12TwoGeometry
section

open Filter Topology

namespace CornerFour

noncomputable section
def cutU (n : ℕ) := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
def cutT (n : ℕ) := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
def cutM (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
def cutB (n : ℕ) := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
def cutH (n : ℕ) := 256 * cutB n * (Nat.log 2 (n+2))^2

end
end CornerFour

end

section

namespace CornerFour
open Finset
noncomputable section

def harmonicBox (M : ℕ) : ℝ := ∑ d ∈ Icc 1 M,(d:ℝ)⁻¹
def invHit (q u : ℕ) : ℝ := if q∣u then (u:ℝ)⁻¹ else 0

theorem invHit_nonneg (q u : ℕ) : 0≤ invHit q u := by unfold invHit; split_ifs <;> positivity
theorem harmonicBox_nonneg (M : ℕ) : 0≤harmonicBox M := sum_nonneg fun _ _ => by positivity

theorem hitHarmonic (M q : ℕ) (hq : 0<q) :
    (∑ u ∈ Icc 1 M,invHit q u) ≤ (q:ℝ)⁻¹*harmonicBox M := by
  let S := Icc 1 (M/q)
  have hs : (Icc 1 M).filter (q∣·) = S.image (fun k => q*k) := by
    ext u
    constructor
    · intro h
      obtain ⟨huk,huq⟩ := mem_filter.mp h
      obtain ⟨k,rfl⟩ := huq
      obtain ⟨h1,h2⟩ := mem_Icc.mp huk
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨by cases k <;> simp_all,
        (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using h2)⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hk1,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hk2⟩,dvd_mul_right _ _⟩
  unfold invHit
  rw [←sum_filter,hs,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  simp only [Nat.cast_mul,mul_inv,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)

theorem gcdHarmonic (M n : ℕ) (hn : 0<n) :
    (∑ q ∈ Icc 1 M, (q.gcd n:ℝ)*(q:ℝ)⁻¹) ≤ n.divisors.card*harmonicBox M := by
  have hb (q : ℕ) (hq : 0<q) :
      (q.gcd n:ℝ)*(q:ℝ)⁻¹ ≤ ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := by
    have hg : q.gcd n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
    have hsingle := single_le_sum (f:=fun d : ℕ => (d:ℝ)*invHit d q)
      (fun d hd => mul_nonneg (Nat.cast_nonneg _) (invHit_nonneg _ _)) hg
    simpa [invHit,Nat.gcd_dvd_left] using hsingle
  calc
    _ ≤ ∑ q ∈ Icc 1 M, ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := sum_le_sum fun _ h => hb _ (mem_Icc.mp h).1
    _ = ∑ d ∈ n.divisors,(d:ℝ)*∑ q ∈ Icc 1 M,invHit d q := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ _ ∈ n.divisors,harmonicBox M := by
      apply sum_le_sum; intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
      calc
        _ ≤ (d:ℝ)*((d:ℝ)⁻¹*harmonicBox M) := mul_le_mul_of_nonneg_left (hitHarmonic M d hd0) (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp

theorem doubleDivisorBound (M : ℕ) (T : ℕ→ℝ) (hT : ∀ q,0≤T q) :
    (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, ((∑ q ∈ (u.gcd v).divisors,T q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹)) ≤
      (∑ q ∈ Icc 1 M,T q*(q:ℝ)⁻¹^2)*(harmonicBox M)^2 := by
  let S := Icc 1 M
  have he (u v : ℕ) (hu : u∈S) (hv : v∈S) :
      (∑ q ∈ (u.gcd v).divisors,T q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹ =
        ∑ q ∈ S,T q*invHit q u*invHit q v := by
    have hu0 := (mem_Icc.mp hu).1
    have hg0 : 0<u.gcd v := Nat.gcd_pos_of_pos_left _ hu0
    have hdiv : (u.gcd v).divisors = S.filter (fun q => q∣u ∧ q∣v) := by
      ext q
      simp only [S,Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff,ne_eq, Nat.ne_of_gt hg0,not_false_eq_true,and_true]
      constructor
      · intro h; exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hu0,(Nat.le_of_dvd hu0 h.1).trans (mem_Icc.mp hu).2⟩,h⟩
      · exact And.right
    rw [hdiv,sum_filter,sum_mul,sum_mul]
    apply sum_congr rfl
    intro q hq
    by_cases ha : q∣u <;> by_cases hb : q∣v <;> simp [invHit,ha,hb]
  calc
    _ = ∑ u ∈ S,∑ v ∈ S,∑ q ∈ S,T q*invHit q u*invHit q v := by
      exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => he u v hu hv
    _ = ∑ q ∈ S,T q*(∑ u ∈ S,invHit q u)^2 := by
      trans ∑ u ∈ S, ∑ q ∈ S,∑ v ∈ S,T q*invHit q u*invHit q v
      · exact sum_congr rfl fun _ _ => sum_comm
      · rw [sum_comm]
        apply sum_congr rfl; intro q hq
        simp only [sq,←mul_sum,←sum_mul]
        ring
    _ ≤ ∑ q ∈ S, T q*((q:ℝ)⁻¹*harmonicBox M)^2 := by
      apply sum_le_sum; intro q hq
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun u _ => invHit_nonneg q u)
        (hitHarmonic M q (mem_Icc.mp hq).1) 2) (hT q)
    _ = _ := by rw [sum_mul]; apply sum_congr rfl; intro q _; ring

end
end CornerFour

end

section

namespace CornerFour
open Finset
noncomputable section

def cornerLog (n : ℕ) : ℝ := 1+Real.log ((n:ℝ)+2)
def cornerCost (n M B H u v : ℕ) : ℝ :=
  (cornerLog n)^2 + (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) +
  (n:ℝ)/((u:ℝ)*v) *
    ((∑ q ∈ (u.gcd v).divisors.filter (·≤B),(q.gcd n:ℝ)*q/H) +
     ∑ q ∈ (u.gcd v).divisors.filter (B<·),(q.gcd n:ℝ))
theorem cornerCost_nonneg (n M B H u v : ℕ) : 0≤cornerCost n M B H u v := by
  unfold cornerCost; positivity

set_option maxHeartbeats 1000000 in
theorem cornerCost_sum (n M B H : ℕ) (hn : 0<n) (hB : 0<B) (hH : B≤H) :
    (∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,cornerCost n M B H u v) ≤
     (M:ℝ)^2*(cornerLog n)^2 + (M:ℝ)^2*(harmonicBox M)^2 +
      ((n:ℝ)/B)*n.divisors.card*(harmonicBox M)^3 := by
  let X := Icc 1 M
  let D := fun (f : ℕ→ℝ) (u v : ℕ) => (∑ q ∈ (u.gcd v).divisors,f q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹
  let f := fun q : ℕ => (q:ℝ)^2
  let t := fun q : ℕ => (q.gcd n:ℝ)*q
  have hbR : 0<(B:ℝ) := by exact_mod_cast hB
  have hHH : (B:ℝ)≤H := by exact_mod_cast hH
  have HA (u v : ℕ) (hu : u∈X) :
      cornerCost n M B H u v ≤ (cornerLog n)^2+(M:ℝ)*D f u v + ((n:ℝ)/B)*D t u v := by
    have hg : 0<u.gcd v := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hu).1
    let s := (u.gcd v).divisors
    have hl : (u.gcd v:ℝ)^2 ≤ ∑ q ∈ s,f q := by
      exact single_le_sum (f:=f) (fun _ _ => sq_nonneg _) (Nat.mem_divisors.mpr ⟨dvd_rfl,hg.ne'⟩)
    have hk : (∑ q ∈ s.filter (·≤B),(q.gcd n:ℝ)*q/H)+(∑ q ∈ s.filter (B<·),(q.gcd n:ℝ)) ≤
        (∑ q ∈ s,t q)/B := by
      rw [sum_filter,sum_filter,←sum_add_distrib,sum_div]
      apply sum_le_sum
      intro q hq
      by_cases hqB : q≤B
      · simp only [hqB,not_lt.mpr hqB,ite_true,ite_false,add_zero,t]
        exact div_le_div_of_nonneg_left (by positivity) hbR hHH
      · simp only [hqB,lt_of_not_ge hqB,ite_true,ite_false,zero_add,t]
        apply (le_div_iff₀ hbR).mpr
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show B≤q by omega)) (by positivity)
    unfold cornerCost
    change (cornerLog n)^2+_+((n:ℝ)/_)* _ ≤ _
    have hl' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (inv_nonneg.mpr (Nat.cast_nonneg u))) (inv_nonneg.mpr (Nat.cast_nonneg v))) (Nat.cast_nonneg M)
    have hk' := mul_le_mul_of_nonneg_left hk (by positivity : 0≤(n:ℝ)/((u:ℝ)*v))
    have hmiddle : (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) ≤ (M:ℝ)*D f u v := by
      simpa only [D,s,div_eq_mul_inv,mul_inv,mul_assoc] using hl'
    calc
      _ ≤ (cornerLog n)^2+(M:ℝ)*D f u v + ((n:ℝ)/((u:ℝ)*v))*((∑ q ∈ s,t q)/B) :=
        by exact add_le_add (add_le_add le_rfl hmiddle) hk'
      _ = _ := by simp only [D,s,div_eq_mul_inv,mul_inv]; ring
  have hf := doubleDivisorBound M f (fun q => sq_nonneg _)
  have ht := doubleDivisorBound M t (fun q => by dsimp only [t]; positivity)
  have hF : (∑ q ∈ X,f q * (q:ℝ)⁻¹^2)=(M:ℝ) := by
    calc
      _ = ∑ _ ∈ X,(1:ℝ) := by
        apply sum_congr rfl; intro q hq; dsimp only [f]
        have hx : (q:ℝ)≠0 := by exact_mod_cast (show 0<q from (mem_Icc.mp hq).1).ne'
        field_simp
      _ = _ := by simp [X]
  have hT : (∑ q ∈ X,t q * (q:ℝ)⁻¹^2)≤n.divisors.card*harmonicBox M := by
    apply le_trans _ (gcdHarmonic M n hn)
    apply sum_le_sum; intro q hq; dsimp only [t]
    have hx : (q:ℝ)≠0 := by exact_mod_cast (show 0<q from (mem_Icc.mp hq).1).ne'
    exact le_of_eq (by field_simp)
  change _ ≤ (∑ q ∈ X,f q*_) * _ at hf
  rw [hF] at hf
  change _ ≤ (∑ q ∈ X,t q*_) * _ at ht
  have hτ := ht.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
  calc
    _ ≤ ∑ u ∈ X,∑ v ∈ X,((cornerLog n)^2+(M:ℝ)*D f u v+((n:ℝ)/B)*D t u v) :=
      sum_le_sum fun u hu => sum_le_sum fun v _ => HA u v hu
    _ = (M:ℝ)^2*(cornerLog n)^2+(M:ℝ)*(∑ u ∈ X,∑ v ∈ X,D f u v)+
          ((n:ℝ)/B)*(∑ u ∈ X,∑ v ∈ X,D t u v) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,X,Nat.card_Icc,Nat.add_sub_cancel]
      ring
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg M)
      have hb := mul_le_mul_of_nonneg_left hτ (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg B))
      change (M:ℝ)*(∑ u ∈ X,∑ v ∈ X,D f u v) ≤ _ at ha
      change ((n:ℝ)/B)*(∑ u ∈ X,∑ v ∈ X,D t u v) ≤ _ at hb
      linarith

end
end CornerFour

end

section

namespace CornerFour
open Finset Filter
noncomputable section

theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end
end CornerFour

end

section

namespace CornerFour
open Finset Filter
noncomputable section

def cornerBudget (n M B H : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,
    (u.divisors.card:ℝ)*v.divisors.card*(cornerLog n)^2*cornerCost n M B H u v

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def wave (u l r : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ Ioc l r, phase ((u*h:ℕ)*t)
def near (M g : ℕ) : Set ℝ :=
  {t | ∃ j : ℕ, j ≤ g ∧ |t-(j:ℝ)/g| ≤ 1/(4*(M:ℝ)*g)}
def wide (n B H : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)}
def osc (n u v l r k s : ℕ) (t : ℝ) : ℂ :=
  wave u l r t * wave v k s t * phase (-(n:ℝ)*t)
def annulus (n M g B H q : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 1/(4*(M:ℝ)*g) ∧ (B < q ∨ (H:ℝ)/(q*n) < |x|)

end
end CornerFour

end

section

/-!
The Vaughan estimate and its supporting development are adapted from OpenAI,
openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
lean/OAI/NumberTheory/EgyptianFractions (Apache License 2.0).
This version selects the declarations supporting the final estimate and adapts them
to version 4.36.0 of the proof assistant and its pinned Mathlib. Section comments identify upstream files.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
-/

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanIdentity

namespace OAI
/-!
# Vaughan's identity with finite cutoffs

This file supplies an unconditional algebraic input to the analytic three-prime
route. Multiplication of arithmetic functions below is Dirichlet convolution.
No estimate for exponential sums over primes is assumed or asserted here.
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace Problem337.Vaughan

lemma abs_real_moebius_le_one (n : ℕ) :
    |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  change |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola

namespace OAI
/-!
# Finite hyperbola reindexing for Vaughan sums

An exact finite change of variables from `n = a*b` to pairs of positive
integers below a hyperbola. The arbitrary weight version is suitable for
both rational additive characters and real-frequency exponential sums.
-/

noncomputable section
open scoped BigOperators

namespace Problem337.Vaughan

/-- Positive lattice points below the multiplicative hyperbola `a*b ≤ N`. -/
def hyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter (fun ab => ab.1 * ab.2 ≤ N)

@[simp] lemma mem_hyperbola {N a b : ℕ} :
    (a, b) ∈ hyperbola N ↔ 1 ≤ a ∧ 1 ≤ b ∧ a * b ≤ N := by
  change ((a, b) ∈ ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter
    (fun ab => ab.1 * ab.2 ≤ N)) ↔ _
  rw [Finset.mem_filter]
  have hm : (a, b) ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) ↔
      a ∈ Finset.Icc 1 N ∧ b ∈ Finset.Icc 1 N := Finset.mem_product
  rw [hm]
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hp⟩
    exact ⟨ha, hb, hp⟩
  · rintro ⟨ha, hb, hp⟩
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp
    have hbN : b ≤ N := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hp
    exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hp⟩

/-- The divisor-antidiagonal fibers partition the positive hyperbola exactly.
The summand may also depend on the product index `n`. -/
theorem sum_divisor_fibers {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, F n ab.1 ab.2) =
      ∑ ab ∈ hyperbola N, F (ab.1 * ab.2) ab.1 ab.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun x : Sigma (fun _n : ℕ => ℕ × ℕ) => x.2)
    (fun ab : ℕ × ℕ => (⟨ab.1 * ab.2, ab⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)))
  · rintro ⟨n, a, b⟩ hx
    obtain ⟨hn, hab⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    apply mem_hyperbola.mpr
    change a * b = n at hprod
    change n ≠ 0 at hn0
    have hab0 : a * b ≠ 0 := by rw [hprod]; exact hn0
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hab0),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hab0), by rw [hprod]; exact hnN⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb, hp⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change (⟨a * b, (a, b)⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)) = ⟨n, (a, b)⟩
    rw [hprod]
  · intro ab hab
    rfl
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change F n a b = F (a * b) a b
    rw [hprod]

/-- The hyperbola sum as ordinary nested integer intervals. The inner endpoint
is the natural-number quotient `N / a`; the outer interval excludes zero. -/
theorem sum_hyperbola_eq_nested {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ ab ∈ hyperbola N, F ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), F a b := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun ab : ℕ × ℕ => (⟨ab.1, ab.2⟩ : Sigma (fun _a : ℕ => ℕ)))
    (fun x : Sigma (fun _a : ℕ => ℕ) => (x.1, x.2))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨ha,
        (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp⟩
    · apply Finset.mem_Icc.mpr
      exact ⟨hb, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by simpa [mul_comm] using hp)⟩
  · rintro ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb
    change 1 ≤ a at ha1
    change 1 ≤ b at hb1
    change b ≤ N / a at hbN
    apply mem_hyperbola.mpr
    refine ⟨ha1, hb1, ?_⟩
    have hp := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbN
    simpa [mul_comm] using hp
  · intro ab hab
    rfl
  · intro x hx
    rfl
  · intro ab hab
    rfl

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GeometricCharacterBound

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

/-- Geometric cancellation on the complex unit circle. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- The elementary peak bound for a geometric kernel. -/
theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- The chord distance for a phase of period one. -/
theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Geometric cancellation expressed directly in terms of the phase sine. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp

/-- Uniform lower bound for the sine away from both ends of a period. -/
theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hx0 : 0 ≤ x := le_trans hδ.le hleft
  have hx1 : 0 ≤ 1 - x := by linarith
  by_cases hx : x ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hs
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le hx1)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at hs
    linarith

end Problem337

end

end OAI

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

@[simp] theorem norm_phase' (x : ℝ) : ‖phase x‖=1 := by simp [phase, Complex.norm_exp]

theorem wave_cap (u l r : ℕ) (x : ℝ) : ‖wave u l r x‖ ≤ r := by
  unfold wave
  calc
    _ ≤ ∑ h∈Ioc l r,‖phase ((u*h:ℕ)*x)‖ := norm_sum_le _ _
    _ ≤ (r:ℝ) := by simp

theorem wave_sin (u l r : ℕ) (x : ℝ) (hs : Real.sin (Real.pi*(u*x))≠0) :
    ‖wave u l r x‖ ≤ 1/|Real.sin (Real.pi*(u*x))| := by
  let z := Complex.exp (Complex.I*((2*Real.pi*((u:ℝ)*x):ℝ):ℂ))
  have hz : ‖z‖=1 := Complex.norm_exp_I_mul_ofReal _
  have heq : wave u l r x = z^(l+1)*∑ j∈range (r-l),z^j := by
    have hs' : Ioc l r = Ico (l+1) (r+1) := by ext h; simp only [mem_Ioc,mem_Ico]; omega
    rw [wave,hs',sum_Ico_eq_sum_range,Nat.add_sub_add_right,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← pow_add]
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  rw [heq,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact OAI.Problem337.norm_geometric_phase_sum_le hs _

theorem wave_local (u l r : ℕ) (x : ℝ) (hu : 0<u) (hx : x≠0)
    (hs : (u:ℝ)*|x|≤1/2) : ‖wave u l r x‖ ≤ 1/((u:ℝ)*|x|) := by
  have hpos : 0<(u:ℝ)*|x| := mul_pos (by exact_mod_cast hu) (abs_pos.mpr hx)
  have hsin := OAI.Problem337.sin_pi_mul_lower_on_middle hpos (le_refl _) (by linarith)
  have heq : |Real.sin (Real.pi*((u:ℝ)*x))| = Real.sin (Real.pi*((u:ℝ)*|x|)) := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
      rw [abs_of_nonneg]
      rw [abs_of_nonneg h] at hsin hpos
      linarith
    · rw [abs_of_neg h] at hsin hpos ⊢
      simp only [mul_neg,Real.sin_neg] at hsin ⊢
      rw [abs_of_nonpos (by linarith)]
  have hsin' : (u:ℝ)*|x| ≤ |Real.sin (Real.pi*((u:ℝ)*x))| := by rw [heq]; linarith
  exact (wave_sin u l r x (abs_pos.mp (hpos.trans_le hsin'))).trans
    (one_div_le_one_div_of_le hpos hsin')

private theorem norm_osc_mul (n u v l r k s : ℕ) (x : ℝ) :
    ‖osc n u v l r k s x‖ = ‖wave u l r x‖*‖wave v k s x‖ := by simp [osc]

theorem annulus_budget (n M g B H q u v l r k s : ℕ)
    (hn : 0<n) (hH : 0<H) (hq : 0<q) (hg : 0<g) (hu : 0<u) (hv : 0<v)
    (huM : u≤M) (hvM : v≤M) (hru : r≤n/u) (hsv : s≤n/v) :
    ‖∫ x in (-(1:ℝ)/(4*(M:ℝ)*g))..(1/(4*(M:ℝ)*g)),
      {x:ℝ|annulus n M g B H q x}.indicator (osc n u v l r k s) x‖ ≤
      (2*Real.pi)*((n:ℝ)/((u:ℝ)*v))*(if q≤B then (q:ℝ)/H else 1) := by
  let W : ℝ := 1/(4*(M:ℝ)*g)
  let c : ℝ := if q≤B then (H:ℝ)/(q*n) else 1/n
  have hcp : 0<c := by dsimp [c]; split <;> positivity
  have hMp : 0<M := hu.trans_le huM
  have hWp : 0<W := by dsimp [W]; positivity
  have hu' : (0:ℝ)<u := by exact_mod_cast hu
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ (n:ℝ)/u := (le_div_iff₀ hu').mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hu).mp hru)
  have hs' : (s:ℝ) ≤ (n:ℝ)/v := (le_div_iff₀ hv').mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hv).mp hsv)
  let D : ℝ := 2/((u:ℝ)*v)
  have hD : 0<D := by dsimp [D]; positivity
  have point (x : ℝ) : ‖{x:ℝ|annulus n M g B H q x}.indicator (osc n u v l r k s) x‖ ≤ D*(c^2+x^2)⁻¹ := by
    by_cases hx : annulus n M g B H q x
    · rw [Set.indicator_of_mem (show x∈{x:ℝ|annulus n M g B H q x} from hx),norm_osc_mul]
      obtain ⟨hW,hax⟩ := hx
      change |x|≤W at hW
      have hscale (a : ℕ) (ha : a≤M) : (a:ℝ)*|x|≤1/2 := by
        have hh := (le_div_iff₀ (show 0<4*(M:ℝ)*g by positivity)).mp hW
        have hg' : (1:ℝ)≤g := by exact_mod_cast hg
        have ha' : (a:ℝ)≤M := by exact_mod_cast ha
        have hm : |x| *a ≤ |x| *M := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left hg' (mul_nonneg (abs_nonneg x) (Nat.cast_nonneg M))]
      have hcx : c≤|x| ∨ (q>B ∧ |x|≤c) := by
        by_cases hqB : q≤B
        · exact Or.inl (by simpa [c,hqB] using (hax.resolve_left (by omega)).le)
        · exact (le_total c |x|).imp_right fun h=>⟨by omega,h⟩
      have hden : 0 < c^2+x^2 := by positivity
      rw [← div_eq_mul_inv,le_div_iff₀ hden]
      rcases hcx with hcx|⟨hbig,hxc⟩
      · have hx0 := abs_pos.mp (hcp.trans_le hcx)
        have hu1 := wave_local u l r x hu hx0 (hscale u huM)
        have hv1 := wave_local v k s x hv hx0 (hscale v hvM)
        have h2 : c^2+x^2 ≤ 2*|x| ^2 := by nlinarith [sq_le_sq' (by linarith : -|x|≤c) hcx,sq_abs x]
        calc
          _ ≤ (1/((u:ℝ)*|x|))*(1/((v:ℝ)*|x|))*(2*|x| ^2) := by gcongr
          _ = D := by dsimp [D]; field_simp
      · have hc : c=1/(n:ℝ) := by simp [c,show ¬q≤B by omega]
        have hu1 := (wave_cap u l r x).trans hr'
        have hv1 := (wave_cap v k s x).trans hs'
        have h2 : c^2+x^2 ≤ 2*c^2 := by nlinarith [sq_le_sq' (by linarith [abs_nonneg x] : -c≤|x|) hxc,sq_abs x]
        calc
          _ ≤ ((n:ℝ)/u)*(n/v)*(2*c^2) := by gcongr
          _ = D := by rw [hc]; dsimp [D]; field_simp
    · rw [Set.indicator_of_notMem (show x∉{x:ℝ|annulus n M g B H q x} from hx),norm_zero]
      positivity
  have ic : Continuous (fun x:ℝ=>D*(c^2+x^2)⁻¹) := by fun_prop (disch:=intro x; positivity)
  rw [neg_div]
  apply (intervalIntegral.norm_integral_le_of_norm_le (show -W≤W by linarith)
    (Filter.Eventually.of_forall (fun x _ => point x)) (ic.intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul,integral_inv_sq_add_sq hcp.ne']
  have ht : Real.arctan (W/c)-Real.arctan (-W/c) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (W/c),Real.neg_pi_div_two_lt_arctan (-W/c)]
  calc
    _ ≤ D*(c⁻¹*Real.pi) := by gcongr
    _ = _ := by dsimp [D,c]; split <;> field_simp <;> ring
end
end CornerFour

end

section

namespace CornerFour
open Finset OAI.Problem337.Vaughan ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def muR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ)

def tau4 (U B m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => B<a ∧ U < m / a),
    (∑ d ∈ a.divisors.filter (fun d => U<d), muR d)*vonMangoldt (m/a)

private theorem mu_complement (U a : ℕ) (ha : 1<a) :
    (∑ d∈a.divisors.filter (fun d=>U<d),muR d) =
    -(∑ d∈a.divisors.filter (fun d=>d≤U),muR d) := by
  have hz : (∑ d∈a.divisors,muR d)=0 := by
    change (∑ d∈a.divisors, (μ : ArithmeticFunction ℝ) d)=0
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne (by omega)]
  have h := sum_filter_add_sum_filter_not a.divisors (fun d=>U<d) muR
  simpa only [not_lt, hz, add_eq_zero_iff_eq_neg] using h

private theorem nested {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ→ℕ→A) :
    (∑ n∈Icc 1 N, ∑ a∈n.divisors, f a (n/a)) =
    ∑ a∈Icc 1 N, ∑ b∈Icc 1 (N/a),f a b := by
  calc
    _ = ∑ n∈Icc 1 N, ∑ ab∈n.divisorsAntidiagonal, f ab.1 ab.2 :=
      sum_congr rfl (fun n _=> (Nat.sum_divisorsAntidiagonal f).symm)
    _ = _ := (sum_divisor_fibers N (fun _ a b=> f a b)).trans (sum_hyperbola_eq_nested N f)

private theorem nestedR {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ→ℕ→A) :
    (∑ n∈Icc 1 N, ∑ a∈n.divisors, f a (n/a)) =
    ∑ b∈Icc 1 N, ∑ a∈Icc 1 (N/b),f a b := by
  calc
    _ = ∑ n∈Icc 1 N, ∑ ab∈n.divisorsAntidiagonal, f ab.1 ab.2 :=
      sum_congr rfl (fun n _=> (Nat.sum_divisorsAntidiagonal f).symm)
    _ = ∑ n∈Icc 1 N, ∑ b∈n.divisors, f (n/b) b :=
      sum_congr rfl (fun n _=> Nat.sum_divisorsAntidiagonal' f)
    _ = _ := nested N (fun b a=>f a b)

theorem expansion (n U B : ℕ) (hB : 1≤B) (w : ℕ→ℂ) :
    (∑ m∈range (n+1),(tau4 U B m:ℂ)*w m) =
    -(∑ b∈Ioc U (n/(B+1)), ∑ d∈Icc 1 U,
        ((muR d*vonMangoldt b:ℝ):ℂ)*∑ h∈Ioc (B/d) (n/(b*d)), w (b*d*h)) := by
  classical
  have hs : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  rw [hs,sum_insert (by simp)]
  simp only [tau4,Nat.divisors_zero,Finset.filter_empty,Finset.sum_empty,Complex.ofReal_zero,zero_mul,zero_add]
  let f (a b : ℕ) : ℂ := if B<a ∧ U<b then
    ((∑ d∈a.divisors.filter (fun d=>d≤U), (muR d*vonMangoldt b:ℝ)):ℝ)*w (a*b) else 0
  have h1 : ∀ m∈Icc 1 n,
      ((∑ a∈m.divisors.filter (fun a=>B<a ∧ U < m / a),
      (∑ d∈a.divisors.filter (fun d=>U<d),muR d)*vonMangoldt (m/a):ℝ):ℂ)*w m =
      -(∑ a∈m.divisors,f a (m/a)) := by
    intro m hm
    rw [Complex.ofReal_sum,sum_mul,← sum_neg_distrib,sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases h : B<a ∧ U < m / a
    · simp only [h,f,mu_complement U a (by omega),sum_mul,neg_mul,Complex.ofReal_neg]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp
    · simp [f,h]
  rw [sum_congr rfl h1,sum_neg_distrib,nestedR]
  congr 1
  have hsub : Ioc U (n/(B+1)) ⊆ Icc 1 n := by
    intro b hb
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact mem_Icc.mpr ⟨by omega,hr.trans (Nat.div_le_self ..)⟩
  rw [← sum_subset hsub (f:=fun b=> ∑ a∈Icc 1 (n/b),f a b) (by
    intro b hb hno
    apply sum_eq_zero
    intro a ha
    obtain ⟨hb1,_⟩ := mem_Icc.mp hb
    obtain ⟨_,ha2⟩ := mem_Icc.mp ha
    have hab := (Nat.le_div_iff_mul_le hb1).mp ha2
    have hm : ¬(B<a ∧ U<b) := by
      rintro ⟨ha,hu⟩
      exact hno (mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le (by omega)).mpr
        (by simpa [mul_comm] using (Nat.mul_le_mul_right b ha).trans hab)⟩)
    simp [f,hm])]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hUb,hBn⟩ := mem_Ioc.mp hb
  have hb1 : 0<b := by omega
  let term (d h : ℕ) : ℂ := if B<d*h ∧ d≤U then
    ((muR d*vonMangoldt b:ℝ):ℂ)*w (b*d*h) else 0
  have inner (a : ℕ) : f a b = ∑ d∈a.divisors,term d (a/d) := by
    dsimp [f]
    by_cases hBa : B<a
    · simp only [hUb,hBa,and_self,ite_true,Complex.ofReal_sum,sum_mul,sum_filter]
      apply sum_congr rfl
      intro d hd
      have had := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
      dsimp [term]
      rw [had]
      by_cases hdU : d≤U
      · simp [hBa,hdU, mul_comm a b, mul_assoc b,had]
      · simp [hBa,hdU]
    · simp only [hBa,false_and,ite_false]
      apply Eq.symm
      apply sum_eq_zero
      intro d hd
      simp [term,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),hBa]
  simp_rw [inner]
  rw [nested]
  have dterm (d : ℕ) (hd : 0<d) :
      (∑ h∈Icc 1 (n/b/d),term d h) =
        if d≤U then ((muR d*vonMangoldt b:ℝ):ℂ)*∑ h∈Ioc (B/d) (n/(b*d)), w (b*d*h)
        else 0 := by
    by_cases hU : d≤U
    · simp only [hU,ite_true,mul_sum]
      have eqs : Ioc (B/d) (n/(b*d)) = (Icc 1 (n/b/d)).filter (fun h=>B<d*h) := by
        ext h
        simp only [mem_Ioc,mem_filter,mem_Icc,Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul hd]
        constructor
        · rintro ⟨h1,h2⟩
          exact ⟨⟨by by_contra!; simp_all,h2⟩,by simpa [mul_comm] using h1⟩
        · rintro ⟨⟨_,h2⟩,h1⟩
          exact ⟨by simpa [mul_comm] using h1,h2⟩
      simp [eqs,sum_filter,term,hU]
    · simp [hU,term]
  rw [sum_congr rfl (fun d hd=>dterm d (mem_Icc.mp hd).1)]
  rw [← sum_filter]
  apply sum_subset_zero_on_sdiff
  · intro d hd
    obtain ⟨hmem,hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1,hle⟩
  · intro d hmem
    obtain ⟨hd,hno⟩ := mem_sdiff.mp hmem
    obtain ⟨hd1,hdU⟩ := mem_Icc.mp hd
    have hlarge : n / b < d := by
      by_contra! hh
      exact hno (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,hh⟩,hdU⟩)
    have he : n/(b*d)=0 := by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlarge
    simp [he]
  · intro d hd
    rfl
end
end CornerFour

end

section

namespace CornerFour
open Finset OAI.Problem337.Vaughan MeasureTheory
noncomputable section

theorem wideMeas' (n B H : ℕ) : MeasurableSet (wide n B H) := by
  unfold wide
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q
  · rcases h with ⟨h1,h2,h3,h4⟩
    simp only [h1,h2,h3,true_and]
    have he : {x : ℝ | a.Coprime q ∧ |x-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} =
        {x : ℝ | |x-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} := by
      ext x; exact ⟨And.right,And.intro h4⟩
    rw [he]
    exact measurableSet_le (f:=fun t : ℝ => |t-(a:ℝ)/q|) (g:=fun _ : ℝ => (H:ℝ)/((q:ℝ)*n)) (by fun_prop) measurable_const
  · have he : {t : ℝ | 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} = ∅ := by
      ext t; simp; tauto
    rw [he]; exact MeasurableSet.empty

def freq4 (n U T : ℕ) (t : ℝ) : ℂ :=
  ∑ m∈range (n+1), (tau4 U T m:ℂ)*phase ((m:ℝ)*t)
def J4 (n U T B H : ℕ) : ℂ := ∫ t in (0:ℝ)..1, (wide n B H)ᶜ.indicator
  (fun x=>freq4 n U T x * freq4 n U T x * phase (-(n:ℝ)*x)) t
def atom (n B H u v l r k s : ℕ) : ℂ := ∫ t in (0:ℝ)..1,
  (wide n B H)ᶜ.indicator (osc n u v l r k s) t
def pairs (n U T : ℕ) := (Ioc U (n/(T+1))) ×ˢ (Icc 1 U)
def step (i : ℕ×ℕ) := i.1*i.2
def cf (i : ℕ×ℕ) : ℂ := ((muR i.2*ArithmeticFunction.vonMangoldt i.1:ℝ):ℂ)

theorem pairs_le_fibers (n U T M : ℕ) (hm : n/(T+1)*U ≤ M)
    (f : ℕ→ℝ) (hf : ∀ m, 0≤f m) :
    ∑ i∈pairs n U T,f (step i) ≤ ∑ m∈Icc 1 M, (m.divisors.card:ℝ)*f m := by
  have hsub : pairs n U T ⊆ hyperbola M := by
    rintro ⟨b,d⟩ hi
    obtain ⟨hb,hd⟩ := mem_product.mp hi
    obtain ⟨hu,hbn⟩ := mem_Ioc.mp hb
    obtain ⟨hd1,hdU⟩ := mem_Icc.mp hd
    exact mem_hyperbola.mpr ⟨by omega,hd1,(Nat.mul_le_mul hbn hdU).trans hm⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun i=>f (step i)) hsub (fun i _ _=>hf _)).trans_eq
  change (∑ ab∈hyperbola M,f (ab.1*ab.2))=_
  rw [←sum_divisor_fibers M (fun m _ _=>f m)]
  apply sum_congr rfl
  intro m _
  rw [Nat.sum_divisorsAntidiagonal (fun _ _=>f m)]
  simp

theorem cf_bound (n U T : ℕ) {i : ℕ×ℕ} (hi : i∈pairs n U T) :
    ‖cf i‖ ≤ 1+Real.log ((n:ℝ)+2) := by
  have hb := mem_Ioc.mp (mem_product.mp hi).1
  have hbn := hb.2.trans (Nat.div_le_self ..)
  have hlog := Real.log_le_log (show 0<(i.1:ℝ) by exact_mod_cast (show 0 < i.1 by omega))
    (show (i.1:ℝ)≤(n:ℝ)+2 by exact_mod_cast (by omega : i.1≤n+2))
  have hm : |muR i.2|≤1 := abs_real_moebius_le_one _
  rw [cf,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1*ArithmeticFunction.vonMangoldt i.1 := by gcongr
    _ ≤ _ := by linarith [ArithmeticFunction.vonMangoldt_le_log (n:=i.1)]

end
end CornerFour

end

section

/-!
# An explicit lower bound for the Ramanujan-weighted major-arc model

The arithmetic and kernel estimates below are extracted from DFQDZZ's
goldbach-proofs PR #316 (commit e4ab24712555ae8c2c926adf19d368a9fb392c35,
Apache-2.0). The CRT and prime-power computations are credited below.
The estimate applies to every positive even target.
-/

open Finset Filter MeasureTheory

namespace GoldbachExplicitModeledMajor
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

end
end GoldbachExplicitModeledMajor

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachExplicitModeledMajor.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachExplicitModeledMajor.RamanujanCRT
namespace GoldbachExplicitModeledMajor.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachExplicitModeledMajor.RamanujanPower

namespace GoldbachExplicitModeledMajor

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

end
end GoldbachExplicitModeledMajor


end

section

namespace CornerFour
open Finset GoldbachExplicitModeledMajor
open scoped ComplexConjugate
noncomputable section

def peakRam (n q : ℕ) : ℂ := ∑ a∈(range q).filter (fun a => a.Coprime q),
  CornerFour.phase (-(n:ℝ)*((a:ℝ)/q))

private theorem peakRam_conj (n q : ℕ) : peakRam n q = conj (GoldbachExplicitModeledMajor.ram q n) := by
  unfold peakRam ram
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  unfold CornerFour.phase GoldbachExplicitModeledMajor.phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem peakRam_le (n q : ℕ) : ‖peakRam n q‖ ≤ (q.gcd n:ℝ) := by
  rw [peakRam_conj,Complex.norm_conj]
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ j =>
      rw [ram_primePower _ _ _ hp]
      by_cases h : p^(j+1) ∣ n
      · have hd : p^j ∣ n := (pow_dvd_pow p (by omega : j≤j+1)).trans h
        rw [if_pos h,if_pos hd,Nat.gcd_eq_left h]
        have hle : p^j ≤ p^(j+1) := Nat.pow_le_pow_right hp.pos (by omega)
        rw [← Nat.cast_sub hle,Complex.norm_natCast]
        exact_mod_cast Nat.sub_le _ _
      · rw [if_neg h,zero_sub,norm_neg]
        by_cases hd : p^j∣n
        · rw [if_pos hd,Complex.norm_natCast]
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (pow_pos hp.pos _))
            (Nat.dvd_gcd (pow_dvd_pow p (by omega : j≤j+1)) hd)
        · simp [hd]
  | coprime q r hq hr hc iq ir =>
    rw [ram_mul (by omega) (by omega) hc, norm_mul, Nat.gcd_comm (q*r) n,
      Nat.Coprime.gcd_mul n hc,Nat.cast_mul,Nat.gcd_comm n q,Nat.gcd_comm n r]
    exact mul_le_mul iq ir (norm_nonneg _) (by positivity)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

theorem nearMeas' (M g : ℕ) : MeasurableSet (near M g) := by
  unfold near
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j≤g
  · simp only [hj,true_and]
    exact measurableSet_le (f:=fun t:ℝ=>|t-(j:ℝ)/g|) (g:=fun _=>1/(4*(M:ℝ)*g)) (by fun_prop) measurable_const
  · simp [hj]

theorem assemble_atom (n M B H u v l r k s : ℕ) (hn : 0<n) (hH : 0<H) (hu : 0<u)
    (hv : 0<v) (huM : u≤M) (hvM : v≤M) (hru : r≤n/u) (hsv : s≤n/v)
    (C : ℝ) (hC : 0≤C)
    (away : (∫ t in (0:ℝ)..1, (near M (u.gcd v))ᶜ.indicator
          (fun x=>‖wave u l r x*wave v k s x‖) t) ≤
          C*((cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)))
    (peak : (∫ t in (0:ℝ)..1, (near M (u.gcd v) ∩ (wide n B H)ᶜ).indicator
          (osc n u v l r k s) t) = ∑ q∈(u.gcd v).divisors, peakRam n q*
          ∫ x in (-(1:ℝ)/(4*(M:ℝ)*(u.gcd v)))..(1/(4*(M:ℝ)*(u.gcd v))),
            {x:ℝ|annulus n M (u.gcd v) B H q x}.indicator (osc n u v l r k s) x) :
    ‖atom n B H u v l r k s‖ ≤ (C+2*Real.pi)*cornerCost n M B H u v := by
  classical
  let g := u.gcd v
  let N := near M g
  let D := (wide n B H)ᶜ
  let P := osc n u v l r k s
  let W := 1/(4*(M:ℝ)*g)
  let E (q : ℕ) := ∫ x in (-W)..W, {x:ℝ|annulus n M g B H q x}.indicator P x
  let f (q : ℕ) := if q≤B then (q.gcd n:ℝ)*q/H else (q.gcd n:ℝ)
  let R := (n:ℝ)/((u:ℝ)*v)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hu
  have hN : MeasurableSet N := nearMeas' ..
  have hD : MeasurableSet D := (wideMeas' ..).compl
  have contP : Continuous P := by unfold P osc wave phase; fun_prop
  have hint (S : Set ℝ) (hs : MeasurableSet S) : IntervalIntegrable (S.indicator P) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (contP.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hs
  have splitP : atom n B H u v l r k s = (∫ t in (0:ℝ)..1, (N∩D).indicator P t)+
        ∫ t in (0:ℝ)..1,(Nᶜ∩D).indicator P t := by
    rw [←intervalIntegral.integral_add (hint _ (hN.inter hD)) (hint _ (hN.compl.inter hD))]
    apply intervalIntegral.integral_congr; intro x _
    change D.indicator P x = _
    by_cases ha:x∈N <;> by_cases hb:x∈D <;> simp [ha,hb]
  have far : ‖∫ t in (0:ℝ)..1,(Nᶜ∩D).indicator P t‖ ≤
      C*((cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)) := by
    apply LE.le.trans _ away
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · apply Filter.Eventually.of_forall
      intro x _
      change ‖(Nᶜ∩D).indicator P x‖ ≤ Nᶜ.indicator _ x
      by_cases ha:x∈N <;> by_cases hb:x∈D <;> simp [ha,hb,P,osc] <;> positivity
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hc : Continuous (fun x=>‖wave u l r x*wave v k s x‖) := by unfold wave phase; fun_prop
      exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hN.compl
  have area (q : ℕ) (hq : q∈g.divisors) : ‖peakRam n q*E q‖ ≤ (2*Real.pi*R)*f q := by
    have ha := annulus_budget n M g B H q u v l r k s hn hH (Nat.pos_of_mem_divisors hq) hg hu hv huM hvM hru hsv
    rw [neg_div] at ha
    change ‖E q‖≤_*R*_ at ha
    rw [norm_mul]
    apply (mul_le_mul (peakRam_le n q) ha (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
    dsimp [f]
    split <;> ring
  have sumnear : ‖∫ t in (0:ℝ)..1,(N∩D).indicator P t‖≤(2*Real.pi*R)*∑ q∈g.divisors,f q := by
    change (∫ t in (0:ℝ)..1,(N∩D).indicator P t)=_ at peak
    rw [neg_div] at peak
    rw [peak,mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum area)
  have hadd : ∑ q∈g.divisors, f q =
      (∑ q∈g.divisors.filter (·≤B),(q.gcd n:ℝ)*q/H) +
        ∑ q∈g.divisors.filter (B<·),(q.gcd n:ℝ) := by
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl; intro q _
    by_cases h:q≤B <;> simp [f,h,show B<q ↔ ¬q≤B by omega]
  have hsum : 0≤∑ q∈g.divisors,f q := by
    apply sum_nonneg; intro q _; dsimp [f]; split <;> positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hbase : 0≤(cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) := by positivity
  rw [splitP]
  apply (norm_add_le ..).trans
  apply (add_le_add sumnear far).trans
  unfold cornerCost
  change _ ≤ (C+2*Real.pi)*(_+R*_)
  rw [← hadd]
  nlinarith only [mul_nonneg hC (mul_nonneg hR hsum),mul_nonneg Real.pi_pos.le hbase]

end
end CornerFour

end

section

/- The elementary rational separation and reduced-fraction uniqueness arguments adapt
ChiyodaMomo01 (PR #1923, b0820ebb68754bebd52ee5512cbdf2ebd85677dd) and wzhxzkk
(93d33090fdfc93fb272dde08cb463f3bff3c64ce), goldbach-proofs, Apache-2.0. -/
namespace CornerFour
open Finset MeasureTheory
noncomputable section

def peakR (M g : ℕ) : ℝ := 1/(4*(M:ℝ)*g)
def nearCell (n M g B H q a : ℕ) : Set ℝ :=
  {t | annulus n M g B H q (t-(a:ℝ)/q)}
def numSet (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)

private theorem centerSep {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : a*r ≠ b*q) : 1/((q:ℝ)*r) ≤ |(a:ℝ)/q-b/r| := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [show (a:ℝ)/q-b/r = (a*r-b*q)/(q*r) by field_simp, abs_div,
    abs_of_pos (mul_pos hq' hr')]
  apply (div_le_div_iff_of_pos_right (mul_pos hq' hr')).mpr
  rcases lt_or_gt_of_ne h with hab | hba
  · have hgap : (a:ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [neg_le_abs ((a:ℝ)*r-b*q)]
  · have hgap : (b:ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
    linarith [le_abs_self ((a:ℝ)*r-b*q)]

private theorem centerEq {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hb : b.Coprime r) (he : a*r=b*q) : q=r ∧ a=b := by
  have h₁ : q ∣ a*r := he ▸ Nat.dvd_mul_left q b
  have h₂ : r ∣ b*q := he.symm ▸ Nat.dvd_mul_left r a
  have eq := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left h₁) (hb.symm.dvd_of_dvd_mul_left h₂)
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

private theorem centerOfGrid (j g : ℕ) (hg : 0<g) (hj : j≤g) :
    ∃ q ∈ g.divisors, ∃ a ∈ numSet q, (j:ℝ)/g=(a:ℝ)/q := by
  let z := j.gcd g
  have hz : 0 < z := Nat.gcd_pos_of_pos_right j hg
  have hd : z ∣ g := Nat.gcd_dvd_right j g
  have hjd : z ∣ j := Nat.gcd_dvd_left j g
  have hq : 0 < g/z := Nat.div_pos (Nat.le_of_dvd hg hd) hz
  refine ⟨g/z,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hg.ne'⟩,j/z,?_,?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj)),
      Nat.coprime_div_gcd_div_gcd hz⟩
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show j*(g/z)=(j/z)*g from calc
      j*(g/z) = ((j/z)*z)*(g/z) := by rw [Nat.div_mul_cancel hjd]
      _ = (j/z)*((g/z)*z) := by ring
      _ = (j/z)*g := by rw [Nat.div_mul_cancel hd])

private theorem gridOfCenter {g q a : ℕ} (hq : q ∈ g.divisors) (ha : a ∈ numSet q) :
    ∃ j ≤ g, (j:ℝ)/g=(a:ℝ)/q := by
  obtain ⟨hd,hg⟩ := Nat.mem_divisors.mp hq
  have hqp := Nat.pos_of_mem_divisors hq
  have hap : a ≤ q := by have := mem_range.mp (mem_filter.mp ha).1; omega
  refine ⟨a*(g/q), ?_, ?_⟩
  · calc _ ≤ q*(g/q) := Nat.mul_le_mul_right _ hap
         _ = g := Nat.mul_div_cancel' hd
  · apply (div_eq_div_iff (by exact_mod_cast hg) (by exact_mod_cast hqp.ne')).mpr
    exact_mod_cast (show a*(g/q)*q=a*g by rw [mul_assoc,Nat.div_mul_cancel hd])

private theorem twoCenters {a b q r g M : ℕ} {t W : ℝ}
    (hq : 0<q) (hr : 0<r) (hqg : q≤g) (hrM : r≤M)
    (hrW : W ≤ 1/(4*(r:ℝ)*g)) (h₁ : |t-(a:ℝ)/q| ≤ peakR M g)
    (h₂ : |t-(b:ℝ)/r| ≤ W) : a*r=b*q := by
  by_contra h
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs : 1/(4*(r:ℝ)*g) ≤ 1/(4*(r:ℝ)*q) := by
    apply one_div_le_one_div_of_le (by positivity); gcongr
  have hs' : peakR M g ≤ 1/(4*(r:ℝ)*q) := by
    apply one_div_le_one_div_of_le (by positivity); gcongr <;> assumption_mod_cast
  have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) t] at ht
  have he : 1/((q:ℝ)*r) = 4*(1/(4*(r:ℝ)*q)) := by field_simp
  have hh := centerSep hq hr h
  rw [he] at hh
  linarith [show 0 < 1/(4*(r:ℝ)*q) by positivity]

private theorem wide_at_peak {a q n M g B H : ℕ} {t : ℝ} (hn : 0<n) (hg : 0<g)
    (hq : q ∈ g.divisors) (ha : a∈numSet q) (hBM : B≤M) (hH : 4*H*g≤n)
    (ht : |t-(a:ℝ)/q|≤peakR M g) :
    t ∈ wide n B H ↔ q≤B ∧ |t-(a:ℝ)/q| ≤ (H:ℝ)/(q*n) := by
  have hqp := Nat.pos_of_mem_divisors hq
  obtain ⟨har,hac⟩ := mem_filter.mp ha
  constructor
  · rintro ⟨r,b,hr,hrB,hbr,hbc,hx⟩
    have hr' : 0<(r:ℝ) := by exact_mod_cast hr
    have hw : (H:ℝ)/(r*n) ≤ 1/(4*(r:ℝ)*g) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : 4*(H:ℝ)*g≤n := by exact_mod_cast hH
      nlinarith [mul_le_mul_of_nonneg_left hh hr'.le]
    obtain ⟨rfl,rfl⟩ := centerEq hqp hr hac hbc
      (twoCenters hqp hr (Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1) (hrB.trans hBM) hw ht hx)
    exact ⟨hrB,hx⟩
  · rintro ⟨hqB,hx⟩
    exact ⟨q,a,hqp,hqB,by have := mem_range.mp har; omega,hac,hx⟩

private theorem mem_peak (n M g B H : ℕ) (hn : 0<n) (hg : 0<g)
    (hBM : B≤M) (hH : 4*H*g≤n) (t : ℝ) :
    t ∈ near M g ∩ (wide n B H)ᶜ ↔
       ∃ q ∈ g.divisors, ∃ a∈numSet q, t ∈ nearCell n M g B H q a := by
  constructor
  · rintro ⟨⟨j,hj,ht⟩,hw⟩
    obtain ⟨q,hq,a,ha,hc⟩ := centerOfGrid j g hg hj
    rw [hc] at ht
    refine ⟨q,hq,a,ha,ht,?_⟩
    have hh := (wide_at_peak hn hg hq ha hBM hH ht).not.mp hw
    simpa only [not_and_or,not_le] using hh
  · rintro ⟨q,hq,a,ha,ht⟩
    obtain ⟨j,hj,hc⟩ := gridOfCenter hq ha
    refine ⟨⟨j,hj,hc.symm ▸ ht.1⟩,?_⟩
    apply (wide_at_peak hn hg hq ha hBM hH ht.1).not.mpr
    simpa only [not_and_or,not_le] using ht.2

private theorem unique_peak {n M g B H q r a b : ℕ} {t : ℝ} (hg : 0<g) (hgM : g≤M)
    (hq : q ∈ g.divisors) (hr : r ∈ g.divisors)
    (ha : a∈numSet q) (hb : b∈numSet r) (hx : t∈ nearCell n M g B H q a)
    (hy : t∈nearCell n M g B H r b) : q=r ∧ a=b := by
  have hrM := (Nat.le_of_dvd hg (Nat.mem_divisors.mp hr).1).trans hgM
  have hrp := Nat.pos_of_mem_divisors hr
  apply centerEq (Nat.pos_of_mem_divisors hq) hrp (mem_filter.mp ha).2 (mem_filter.mp hb).2
  apply twoCenters (Nat.pos_of_mem_divisors hq) hrp (Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1)
    hrM (W:=peakR M g) _ hx.1 hy.1
  apply one_div_le_one_div_of_le (by positivity); gcongr

theorem peak_indicator (f : ℝ→ℂ) (n M g B H : ℕ) (hn : 0<n) (hg : 0<g) (hgM : g≤M)
    (hBM : B≤M) (hH : 4*H*g≤n) (t : ℝ) :
    (near M g ∩ (wide n B H)ᶜ).indicator f t =
    ∑ q ∈ g.divisors, ∑ a∈numSet q, (nearCell n M g B H q a).indicator f t := by
  classical
  by_cases ht : t ∈ near M g ∩ (wide n B H)ᶜ
  · obtain ⟨q,hq,a,ha,hm⟩ := (mem_peak n M g B H hn hg hBM hH t).mp ht
    rw [Set.indicator_of_mem ht, sum_eq_single_of_mem q hq]
    · rw [sum_eq_single_of_mem a ha,Set.indicator_of_mem hm]
      intro b hb hba
      exact Set.indicator_of_notMem (fun h => hba (unique_peak hg hgM hq hq hb ha h hm).2) _
    · intro r hr hrq
      apply sum_eq_zero
      intro b hb
      exact Set.indicator_of_notMem (fun h => hrq (unique_peak hg hgM hr hq hb ha h hm).1) _
  · rw [Set.indicator_of_notMem ht]
    symm; apply sum_eq_zero; intro q hq; apply sum_eq_zero; intro a ha
    apply Set.indicator_of_notMem; intro h
    exact ht ((mem_peak n M g B H hn hg hBM hH t).mpr ⟨q,hq,a,ha,h⟩)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

private theorem phase_addC (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast; congr 1; ring

private theorem phase_intC (m : ℤ) : phase m = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast; ring

private theorem wave_center {q u : ℕ} (hq : 0<q) (hd : q∣u) (l r a : ℕ) (x : ℝ) :
    wave u l r ((a:ℝ)/q+x) = wave u l r x := by
  obtain ⟨k,rfl⟩ := hd
  unfold wave
  apply sum_congr rfl
  intro h _
  rw [mul_add,phase_addC, show ((q*k*h:ℕ):ℝ)*((a:ℝ)/q) = ((k*h*a:ℕ):ℝ) by
    push_cast; field_simp]
  rw [show phase ((k*h*a:ℕ):ℝ)=1 by exact_mod_cast phase_intC ((k*h*a:ℕ):ℤ)]
  simp

private theorem osc_center {q u v : ℕ} (hq : 0<q) (hu : q∣u) (hv : q∣v)
    (n l r k s a : ℕ) (x : ℝ) : osc n u v l r k s ((a:ℝ)/q+x) =
    phase (-(n:ℝ)*((a:ℝ)/q)) * osc n u v l r k s x := by
  unfold osc
  rw [wave_center hq hu,wave_center hq hv,mul_add,phase_addC]
  ring

def peakWindow (n M g B H q : ℕ) : Set ℝ := {x | annulus n M g B H q x}

theorem window_meas (n M g B H q : ℕ) : MeasurableSet (peakWindow n M g B H q) := by
  change MeasurableSet ({x : ℝ | |x|≤peakR M g} ∩ ({_x : ℝ | B < q} ∪ {x : ℝ | (H:ℝ)/(q*n) < |x|}))
  exact (isClosed_le (f:=fun x:ℝ => |x|) (g:=fun _ => peakR M g) continuous_abs continuous_const).measurableSet.inter
    ((MeasurableSet.const (B<q)).union (isOpen_lt (f:=fun _:ℝ => (H:ℝ)/(q*n)) (g:=fun x:ℝ => |x|) continuous_const continuous_abs).measurableSet)

private theorem cell_meas (n M g B H q a : ℕ) : MeasurableSet (nearCell n M g B H q a) := by
  exact (window_meas n M g B H q).preimage (measurable_id.sub measurable_const)

private theorem osc_cont (n u v l r k s : ℕ) : Continuous (osc n u v l r k s) := by
  unfold osc wave phase
  fun_prop

set_option maxHeartbeats 850000 in
theorem peak_integral_cells (n M g B H : ℕ) (hn : 0<n) (hg : 0<g) (hgM : g≤M)
    (hBM : B≤M) (hH : 4*H*g≤n) (f : ℝ→ℂ) (hc : Continuous f) :
    (∫ t in (0:ℝ)..1, (near M g ∩ (wide n B H)ᶜ).indicator f t) =
    ∑ q ∈ g.divisors, ∑ a∈numSet q, ∫ t in (0:ℝ)..1, (nearCell n M g B H q a).indicator f t := by
  have hi (q a : ℕ) : IntervalIntegrable ((nearCell n M g B H q a).indicator f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hc.integrableOn_Icc.indicator (cell_meas n M g B H q a))
  let F (q a : ℕ) := (nearCell n M g B H q a).indicator f
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ q∈g.divisors, ∑ a∈numSet q,F q a t :=
      intervalIntegral.integral_congr (fun t _ => peak_indicator f n M g B H hn hg hgM hBM hH t)
    _ = ∑ q∈g.divisors, ∫ t in (0:ℝ)..1, ∑ a∈numSet q,F q a t :=
      intervalIntegral.integral_finsetSum (fun q _ => by
        simpa only [F, ← Finset.sum_apply] using IntervalIntegrable.sum (numSet q) (fun a _ => hi q a))
    _ = _ := sum_congr rfl fun q _ => intervalIntegral.integral_finsetSum (fun a _ => hi q a)

theorem centered_cell {q u v : ℕ} (hq : 0<q) (hu : q∣u) (hv : q∣v)
    (n M g B H l r k s a : ℕ) :
    (∫ t in (0:ℝ)..1, (nearCell n M g B H q a).indicator (osc n u v l r k s) t) =
    phase (-(n:ℝ)*((a:ℝ)/q)) * ∫ x in (-(a:ℝ)/q)..(1-(a:ℝ)/q),
      (peakWindow n M g B H q).indicator (osc n u v l r k s) x := by
  let c : ℝ := (a:ℝ)/q
  have ht (t : ℝ) :
      (nearCell n M g B H q a).indicator (osc n u v l r k s) t =
      phase (-(n:ℝ)*c) * (peakWindow n M g B H q).indicator (osc n u v l r k s) (t-c) := by
    by_cases hh : t-c∈peakWindow n M g B H q
    · rw [Set.indicator_of_mem (show t∈nearCell n M g B H q a from hh),Set.indicator_of_mem hh]
      simpa [c] using osc_center hq hu hv n l r k s a (t-c)
    · rw [Set.indicator_of_notMem (show t∉nearCell n M g B H q a from hh),Set.indicator_of_notMem hh,mul_zero]
  simp_rw [ht]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
  simp only [c,zero_sub,neg_div]

private theorem support_bounds {f : ℝ→ℂ} {D : Set ℝ} (hm : MeasurableSet D)
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (he : ∀ x∈D, (a≤x ∧ x≤b) ↔ (c≤x ∧ x≤d)) :
    (∫ t in a..b,D.indicator f t) = ∫ t in c..d,D.indicator f t := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,setIntegral_indicator hm,
    setIntegral_indicator hm]
  have hset : Set.Icc a b ∩ D = Set.Icc c d ∩ D := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).mp h.1,h.2⟩,fun h => ⟨(he x h.2).mpr h.1,h.2⟩⟩
  rw [hset]

private theorem peakR_le {M g q : ℕ} (hg : 0<g) (hM : 0<M) (hq : q∈g.divisors) :
    peakR M g ≤ 1/(q:ℝ) := by
  apply one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_mem_divisors hq)
  have hgq : (q:ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [mul_le_mul_of_nonneg_right hM' (show (0:ℝ) ≤ g by positivity)]

private theorem sum_centered {q u v : ℕ} (hu : 0<u) (hv : 0<v)
    (n M B H l r k s : ℕ) (hM : 0<M) (hq : q∈(u.gcd v).divisors) :
    (∑ a∈numSet q, ∫ t in (0:ℝ)..1,
      (nearCell n M (u.gcd v) B H q a).indicator (osc n u v l r k s) t) =
    peakRam n q * ∫ x in (-peakR M (u.gcd v))..(peakR M (u.gcd v)),
      (peakWindow n M (u.gcd v) B H q).indicator (osc n u v l r k s) x := by
  let g := u.gcd v
  let R := peakR M g
  let D := peakWindow n M g B H q
  let f := osc n u v l r k s
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hq' := Nat.pos_of_mem_divisors hq
  have hqu := (Nat.mem_divisors.mp hq).1.trans (Nat.gcd_dvd_left u v)
  have hqv := (Nat.mem_divisors.mp hq).1.trans (Nat.gcd_dvd_right u v)
  have hm : MeasurableSet D := window_meas ..
  have hr0 : 0≤R := by dsimp [R,peakR]; positivity
  have hrq : R≤1/(q:ℝ) := peakR_le hg hM hq
  have bound (x : ℝ) (hx : x∈D) : -R≤x ∧ x≤R := abs_le.mp hx.1
  simp_rw [centered_cell hq' hqu hqv]
  change (∑ a∈numSet q, phase (-(n:ℝ)*((a:ℝ)/q)) *
    ∫ x in (-(a:ℝ)/q)..(1-(a:ℝ)/q),D.indicator f x) =
    peakRam n q * ∫ x in -R..R,D.indicator f x
  by_cases h1 : q=1
  · subst q
    have hR : R≤1 := by simpa using hrq
    have hzero : (∫ t in (0:ℝ)..1,D.indicator f t) = ∫ t in (0:ℝ)..R,D.indicator f t := by
      apply support_bounds hm (by norm_num) hr0
      intro x hx; have hh := bound x hx; grind
    have hone : (∫ t in (-1:ℝ)..0,D.indicator f t) = ∫ t in -R..0,D.indicator f t := by
      apply support_bounds hm (by norm_num) (by linarith)
      intro x hx; have hh := bound x hx; grind
    have hint (a b : ℝ) (hab : a≤b) : IntervalIntegrable (D.indicator f) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((osc_cont n u v l r k s).integrableOn_Icc.indicator hm)
    have hp : phase (-(n:ℝ))=1 := by simpa using phase_intC (-(n:ℤ))
    have hp0 : phase 0 = 1 := by simp [phase]
    have hnum : numSet 1={0,1} := by decide
    have hr1 : peakRam n 1=1 := by simp [peakRam,phase]
    rw [hr1,hnum]
    simp only [Finset.sum_insert (show (0:ℕ) ∉ ({1}:Finset ℕ) by decide),Finset.sum_singleton,
      Nat.cast_one,Nat.cast_zero,div_one,mul_zero,neg_zero,sub_zero,hp0,mul_one,hp,one_mul,
      sub_self,hzero,hone]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hint _ _ (by linarith)) (hint _ _ hr0)]
  · have har (a : ℕ) (ha : a∈numSet q) : 0<a ∧ a<q := by
      obtain ⟨har,hac⟩ := mem_filter.mp ha
      have har' := mem_range.mp har
      constructor
      · by_contra! hz; have he : a=0 := by omega
        simpa [he,h1] using hac
      · by_contra! h; have he : a=q := by omega
        simpa [he,Nat.Coprime,h1] using hac
    have hnum : numSet q = (range q).filter (fun a=>a.Coprime q) := by
      ext a
      constructor
      · intro h
        exact mem_filter.mpr ⟨mem_range.mpr (har a h).2,(mem_filter.mp h).2⟩
      · intro h
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp h).1;omega),(mem_filter.mp h).2⟩
    rw [peakRam,← hnum,sum_mul]
    apply sum_congr rfl
    intro a ha
    congr 1
    obtain ⟨ha0,haq⟩ := har a ha
    have hqR : (0:ℝ)<q := by exact_mod_cast hq'
    have hlow : R ≤ (a:ℝ)/q := hrq.trans ((div_le_div_iff_of_pos_right hqR).mpr (by exact_mod_cast ha0))
    have hhigh : R ≤ 1-(a:ℝ)/q := by
      apply hrq.trans
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hqR,one_mul]
      exact_mod_cast (by omega : 1+a≤q)
    simp only [neg_div]
    apply support_bounds hm (by linarith) (by linarith)
    intro x hx
    have hh := bound x hx
    constructor <;> intro _ <;> constructor <;> linarith

theorem common_peak (n M B H u v l r k s : ℕ) (hn : 0<n) (hu : 0<u) (hv : 0<v)
    (huM : u≤M) (hBM : B≤M) (hH : 4*H*(u.gcd v)≤n) :
    (∫ t in (0:ℝ)..1, (near M (u.gcd v) ∩ (wide n B H)ᶜ).indicator (osc n u v l r k s) t) =
    ∑ q∈(u.gcd v).divisors,peakRam n q *
      (∫ x in (-(1:ℝ)/(4*(M:ℝ)*(u.gcd v)))..(1/(4*(M:ℝ)*(u.gcd v))),
       {x : ℝ | annulus n M (u.gcd v) B H q x}.indicator (osc n u v l r k s) x) := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  rw [peak_integral_cells n M (u.gcd v) B H hn hg ((Nat.gcd_le_left v hu).trans huM)
    hBM hH _ (osc_cont ..)]
  apply sum_congr rfl
  intro q hq
  simpa only [peakR,neg_div,peakWindow] using sum_centered hu hv n M B H l r k s (hu.trans_le huM) hq

end
end CornerFour

end

open DyadicMixedB4Geometric (centers sep smoothKernel nearestCenter waveBound commonCenter spacingSum coincidentCount nonneg_smoothKernel cont_smoothKernel integral_smoothKernel integral_smoothKernel_sq distinct_kernel)

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

def pairEnv (a b : ℝ) (u v : ℕ) (z : ℕ×ℕ) (t : ℝ) : ℝ :=
  let x := (z.1:ℝ)/u
  let y := (z.2:ℝ)/v
  if sep u v z=0 then (16/((u:ℝ)*v))*(smoothKernel b x t)^2 else
    (4/((u:ℝ)*v))*(sep u v z)⁻¹*(smoothKernel a x t+smoothKernel a y t)

theorem pair_nonneg (a b : ℝ) (ha : 0≤a) (u v : ℕ) (z : ℕ×ℕ) (t : ℝ) :
    0≤pairEnv a b u v z t := by
  unfold pairEnv;split_ifs
  · positivity
  · exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (abs_nonneg _))) (add_nonneg (nonneg_smoothKernel ha) (nonneg_smoothKernel ha))

theorem pair_cont (a b : ℝ) (ha : 0<a) (hb : 0<b) (u v : ℕ) (z : ℕ×ℕ) :
    Continuous (pairEnv a b u v z) := by
  unfold pairEnv
  split_ifs
  · exact continuous_const.mul ((cont_smoothKernel hb).pow 2)
  · exact continuous_const.mul ((cont_smoothKernel ha).add (cont_smoothKernel ha))

theorem awayPoint (n M u v l r k s : ℕ) (hu : 0<u) (hv : 0<v) (hM : 0<M)
    (hr : r≤n/u) (hs : s≤n/v) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (near M (u.gcd v))ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖) t ≤
      ∑ z ∈ centers u v, pairEnv (1/((n:ℝ)+1)) (1/(4*(M:ℝ)*(u.gcd v:ℝ))) u v z t := by
  classical
  let a : ℝ := 1/((n:ℝ)+1)
  let b : ℝ := 1/(4*(M:ℝ)*(u.gcd v:ℝ))
  have ha : 0<a := by dsimp [a]; positivity
  have hg : 0<u.gcd v := Nat.gcd_pos_of_pos_left v hu
  have hb : 0<b := by dsimp [b]; positivity
  by_cases hm : t∈(near M (u.gcd v))ᶜ
  · rw [Set.indicator_of_mem hm,norm_mul]
    obtain ⟨i,hi,hi'⟩ := nearestCenter u t ht.1 ht.2
    obtain ⟨j,hj,hj'⟩ := nearestCenter v t ht.1 ht.2
    let x := (i:ℝ)/u
    let y := (j:ℝ)/v
    have hby := mul_le_mul (waveBound (l:=l) hu hr hi') (waveBound (l:=k) hv hs hj') (norm_nonneg _) (mul_nonneg (by positivity) (nonneg_smoothKernel ha.le))
    change _≤(2/(u:ℝ)*smoothKernel a x t)*(2/(v:ℝ)*smoothKernel a y t) at hby
    have hpre : ‖wave u l r t‖*‖wave v k s t‖≤4/((u:ℝ)*v)*(smoothKernel a x t*smoothKernel a y t) := by
      refine hby.trans_eq ?_;ring
    refine le_trans ?_ (single_le_sum (f:=fun z=>pairEnv a b u v z t) (fun z _=>pair_nonneg a b ha.le u v z t) (show (i,j)∈centers u v from mem_product.mpr ⟨hi,hj⟩))
    change _≤pairEnv a b u v (i,j) t
    unfold pairEnv
    by_cases he : x=y
    · have hsep : sep u v (i,j)=0 := by change |x-y|=0;rw [he];simp
      rw [if_pos hsep]
      obtain ⟨h,hh,heh⟩ := commonCenter u v i j hu hv (Nat.le_of_lt_succ (mem_range.mp hi)) he
      have hdist : b < |t-x| := by
        by_contra! hsmall
        apply hm;exact ⟨h,hh,by change |t-(h:ℝ)/(u.gcd v:ℝ)|≤b;rw [←heh];exact hsmall⟩
      have hk : smoothKernel a x t≤2*smoothKernel b x t := by
        unfold smoothKernel
        have hp : 0<a+|t-x| := by positivity
        have hp' : 0<b+|t-x| := by positivity
        rw [mul_one_div]
        apply (div_le_div_iff₀ hp hp').mpr
        linarith
      rw [←he] at hpre
      calc
        _ ≤ _ := hpre
        _ ≤ 4/((u:ℝ)*v)*((2*smoothKernel b x t)*(2*smoothKernel b x t)) :=
          mul_le_mul_of_nonneg_left (mul_self_le_mul_self (nonneg_smoothKernel ha.le) hk) (by positivity)
        _ = _ := by dsimp [x];ring
    · have hsep : sep u v (i,j)≠0 := abs_ne_zero.mpr (sub_ne_zero.mpr he)
      rw [if_neg hsep]
      exact hpre.trans ((mul_le_mul_of_nonneg_left (distinct_kernel ha he) (by positivity : 0≤4/((u:ℝ)*v))).trans_eq (by change _=4/((u:ℝ)*v)*|x-y|⁻¹*_;ring))
  · rw [Set.indicator_of_notMem hm]
    exact sum_nonneg (fun z _=>pair_nonneg a b ha.le u v z t)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

theorem nearMeasAway (M g : ℕ) : MeasurableSet (near M g) := by
  unfold near
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases h : j≤g
  · simp only [h,true_and]
    exact measurableSet_le (f:= fun t:ℝ => |t-(j:ℝ)/g|) (g:=fun _=>1/(4*(M:ℝ)*g)) (by fun_prop) measurable_const
  · simp [h]

private theorem pair_integral (n : ℕ) (b : ℝ) (hb : 0<b) (u v : ℕ) (hu : 0<u) (hv : 0<v)
    (z : ℕ×ℕ) (hz : z∈centers u v) :
    (∫ t in (0:ℝ)..1,pairEnv (1/((n:ℝ)+1)) b u v z t) ≤
    (32/((u:ℝ)*v*b))*(if sep u v z=0 then 1 else 0)+
      (16*Real.log ((n:ℝ)+2)/((u:ℝ)*v))*(sep u v z)⁻¹ := by
  let a : ℝ := 1/((n:ℝ)+1)
  have ha : 0<a := by dsimp [a]; positivity
  let x := (z.1:ℝ)/u
  let y := (z.2:ℝ)/v
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hcX : x≤1 := (div_le_one (by exact_mod_cast hu)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
  have hcY : y≤1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))
  have hlog : (1+a)/a=(n:ℝ)+2 := by dsimp [a];field_simp;ring
  by_cases h : sep u v z=0
  · simp only [pairEnv,h,ite_true,inv_zero,mul_zero,add_zero,mul_one]
    rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ (16/((u:ℝ)*v))*(2/b) := mul_le_mul_of_nonneg_left (integral_smoothKernel_sq hb (by dsimp [x];positivity) hcX) (by positivity)
      _ = _ := by ring
  · simp only [pairEnv,h,ite_false,mul_zero,zero_add]
    have hi := integral_smoothKernel ha (by dsimp [x];positivity) hcX
    have hj := integral_smoothKernel ha (by dsimp [y];positivity) hcY
    rw [hlog] at hi hj
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((cont_smoothKernel ha).intervalIntegrable _ _)
      ((cont_smoothKernel ha).intervalIntegrable _ _)]
    calc
      _ ≤ (4/((u:ℝ)*v))*(sep u v z)⁻¹*(4*Real.log ((n:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (inv_nonneg.mpr (abs_nonneg _)))
      _ = _ := by ring

theorem awayBound : ∃ C : ℝ, 0<C ∧ ∀ (n M u v l r k s : ℕ), 1≤u → 1≤v → u≤M → v≤M → M≤n →
    r≤n/u → s≤n/v →
    (∫ t in (0:ℝ)..1, (near M (u.gcd v))ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖) t) ≤
      C * ((1+Real.log ((n:ℝ)+2))^2 + (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)) := by
  refine ⟨512,by norm_num,?_⟩
  intro n M u v l r k s hu hv hum hvm hmn hr hs
  let g := u.gcd v
  let a : ℝ := 1/((n:ℝ)+1)
  let b : ℝ := 1/(4*(M:ℝ)*g)
  let W : ℝ := Real.log ((n:ℝ)+2)
  have hm : 0<M := hu.trans hum
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have ha : 0<a := by dsimp [a];positivity
  have hb : 0<b := by dsimp [b];positivity
  have hw : 0≤W := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hI : IntervalIntegrable ((near M g)ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (fun x=>‖wave u l r x * wave v k s x‖) := by unfold wave phase;fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (nearMeasAway M g).compl
  have hJ (z : ℕ×ℕ) := (pair_cont a b ha hb u v z).intervalIntegrable (μ:=volume) 0 1
  have hbound := intervalIntegral.integral_mono_on zero_le_one hI (IntervalIntegrable.sum (centers u v) (fun z _ => hJ z))
    (fun t ht => by simpa only [Finset.sum_apply] using awayPoint n M u v l r k s hu hv hm hr hs t ht)
  simp only [Finset.sum_apply] at hbound
  rw [intervalIntegral.integral_finsetSum (fun z _ => hJ z)] at hbound
  have hx := hbound.trans (sum_le_sum (s:=centers u v) (fun z hz => pair_integral n b hb u v hu hv z hz))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hx
  have hco : 0≤16*W/((u:ℝ)*v) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (coincidentCount u v hu hv) (show 0≤32/((u:ℝ)*v*b) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (spacingSum n u v hu hv (hum.trans hmn) (hvm.trans hmn)) hco
  have hc : (32/((u:ℝ)*v*b))*(4*(u.gcd v:ℝ))=512*((M:ℝ)*g^2/((u:ℝ)*v)) := by
    dsimp [b,g];field_simp;ring
  rw [hc] at h1
  have hd : (16*W/((u:ℝ)*v))*(8*((u:ℝ)*v)*(1+W))=128*W*(1+W) := by field_simp;ring
  change _ ≤ (16*W/((u:ℝ)*v))*(8*((u:ℝ)*v)*(1+W)) at h2
  rw [hd] at h2
  change _ ≤ 512*((1+W)^2+(M:ℝ)*g^2/((u:ℝ)*v))
  have hlin : 128*W*(1+W) ≤ 512*(1+W)^2 := by nlinarith [sq_nonneg W]
  exact hx.trans (by linarith only [h1,h2,hlin])
end
end CornerFour

end



end B12TwoGeometry



namespace B12TwoWaves
open Finset MeasureTheory DyadicMixedB3ShortStep
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4EnergyTail DyadicMixedB4Scale DyadicMixedB4TailScale
noncomputable section

def C : ℝ := Classical.choose B12TwoGeometry.CornerFour.awayBound
def K : ℝ := C + 2 * Real.pi
theorem Cpos : 0 < C := (Classical.choose_spec B12TwoGeometry.CornerFour.awayBound).1
theorem Kpos : 0 < K := add_pos Cpos (by positivity)

theorem sum_weighted_fibres {ι : Type} (A : Finset ι) (step : ι → ℕ) (w : ι → ℂ)
    (M : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (steps : ∀ i ∈ A, step i ∈ Icc 1 M)
    (weights : ∀ u ∈ Icc 1 M, (∑ i ∈ A.filter (fun i => step i = u), ‖w i‖) ≤ W)
    (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (∑ i ∈ A, ‖w i‖ * g (step i)) ≤ W * ∑ u ∈ Icc 1 M, g u := by
  classical
  rw [← sum_fiberwise_of_maps_to steps]
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  have same : (∑ i ∈ A.filter (fun i => step i = u), ‖w i‖ * g (step i)) =
      (∑ i ∈ A.filter (fun i => step i = u), ‖w i‖) * g u := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [same]
  exact mul_le_mul_of_nonneg_right (weights u hu) (hg u)

theorem atom_bound (n u v l r k s : ℕ) (hn : 65536 ≤ n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (hu : 0 < u) (hv : 0 < v) (hum : u ≤ bigStep n) (hvm : v ≤ bigStep n)
    (hr : r ≤ n / u) (hs : s ≤ n / v) :
    ‖B12TwoGeometry.CornerFour.atom n (B2cut n) (Hcut n) u v l r k s‖ ≤
      K * B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n) u v := by
  have np : 0 < n := by omega
  have hp : 0 < Hcut n := by
    have bp : 0 < B2cut n := Nat.floor_pos.mpr
      (Real.one_le_rpow (by exact_mod_cast np) (by norm_num))
    have lp : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by decide) bp) (pow_pos lp _)
  apply B12TwoGeometry.CornerFour.assemble_atom n (bigStep n) (B2cut n) (Hcut n) u v l r k s
    np hp hu hv hum hvm hr hs C Cpos.le
  · exact (Classical.choose_spec B12TwoGeometry.CornerFour.awayBound).2 n (bigStep n) u v l r k s hu hv hum hvm
      (bigStep_le n np) hr hs
  · exact B12TwoGeometry.CornerFour.common_peak n (bigStep n) (B2cut n) (Hcut n) u v l r k s np hu hv hum
      (B2cut_le_bigStep n hn)
      ((Nat.mul_le_mul_left (4 * Hcut n) ((Nat.gcd_le_left v hu).trans hum)).trans width)

def pair {ι κ : Type} (n : ℕ) (A : Finset ι) (B : Finset κ)
    (u l r : ι → ℕ) (v k s : κ → ℕ) (a : ι → ℂ) (b : κ → ℂ) : ℂ :=
  ∑ i ∈ A, ∑ j ∈ B, (a i * b j) * B12TwoGeometry.CornerFour.atom n (B2cut n) (Hcut n)
    (u i) (v j) (l i) (r i) (k j) (s j)

theorem norm_pair_le {ι κ : Type} (n : ℕ) (A : Finset ι) (B : Finset κ)
    (u l r : ι → ℕ) (v k s : κ → ℕ) (a : ι → ℂ) (b : κ → ℂ)
    (W1 W2 : ℝ) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2)
    (hn : 65536 ≤ n) (width : 4 * Hcut n * bigStep n ≤ n)
    (uRange : ∀ i ∈ A, u i ∈ Icc 1 (bigStep n))
    (vRange : ∀ j ∈ B, v j ∈ Icc 1 (bigStep n))
    (rRange : ∀ i ∈ A, r i ≤ n / u i) (sRange : ∀ j ∈ B, s j ≤ n / v j)
    (weights1 : ∀ t ∈ Icc 1 (bigStep n), (∑ i ∈ A.filter (fun i => u i = t), ‖a i‖) ≤ W1)
    (weights2 : ∀ t ∈ Icc 1 (bigStep n), (∑ j ∈ B.filter (fun j => v j = t), ‖b j‖) ≤ W2) :
    ‖pair n A B u l r v k s a b‖ ≤ K * W1 * W2 *
      (∑ t ∈ Icc 1 (bigStep n), ∑ z ∈ Icc 1 (bigStep n),
        B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n) t z) := by
  let cost := B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n)
  have nonneg (t z : ℕ) : 0 ≤ cost t z := B12TwoGeometry.CornerFour.cornerCost_nonneg ..
  have inner (i : ι) : (∑ j ∈ B, ‖b j‖ * cost (u i) (v j)) ≤
      W2 * ∑ z ∈ Icc 1 (bigStep n), cost (u i) z :=
    sum_weighted_fibres B v b (bigStep n) W2 hW2 vRange weights2 (cost (u i)) (nonneg (u i))
  have outer := sum_weighted_fibres A u a (bigStep n) W1 hW1 uRange weights1
    (fun t => ∑ z ∈ Icc 1 (bigStep n), cost t z) (fun t => sum_nonneg fun z _ => nonneg t z)
  unfold pair
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, ‖(a i * b j) * B12TwoGeometry.CornerFour.atom n (B2cut n) (Hcut n)
        (u i) (v j) (l i) (r i) (k j) (s j)‖ :=
      (norm_sum_le ..).trans (sum_le_sum fun i _ => norm_sum_le ..)
    _ ≤ K * ∑ i ∈ A, ‖a i‖ * ∑ j ∈ B, ‖b j‖ * cost (u i) (v j) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [norm_mul, norm_mul]
      have h := atom_bound n (u i) (v j) (l i) (r i) (k j) (s j) hn width
        (mem_Icc.mp (uRange i hi)).1 (mem_Icc.mp (vRange j hj)).1
        (mem_Icc.mp (uRange i hi)).2 (mem_Icc.mp (vRange j hj)).2 (rRange i hi) (sRange j hj)
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ ≤ K * (W2 * (W1 * ∑ t ∈ Icc 1 (bigStep n), ∑ z ∈ Icc 1 (bigStep n), cost t z)) := by
      apply mul_le_mul_of_nonneg_left _ Kpos.le
      calc
        _ ≤ ∑ i ∈ A, ‖a i‖ * (W2 * ∑ z ∈ Icc 1 (bigStep n), cost (u i) z) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inner i) (norm_nonneg _)
        _ = W2 * ∑ i ∈ A, ‖a i‖ * ∑ z ∈ Icc 1 (bigStep n), cost (u i) z := by
          simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left outer hW2
    _ = _ := by ring

end
end B12TwoWaves




namespace B12TwoBudget
open Finset DyadicMixedB3ShortStep DyadicMixedB4Scale
open DyadicMixedB4EnergyTail DyadicMixedB4TailScale
noncomputable section

theorem cost_sum_le (n : ℕ) (hn : 65536 ≤ n) {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ u ∈ Icc 1 (bigStep n), ∑ v ∈ Icc 1 (bigStep n),
      B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n) u v) ≤
      4 * T * logBudget n ^ 3 * (n : ℝ) ^ (127 / 128 : ℝ) := by
  let M := bigStep n
  let L := logBudget n
  let X := (n : ℝ) ^ (127 / 128 : ℝ)
  have np : 0 < n := by omega
  have nr : 0 < (n : ℝ) := by exact_mod_cast np
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast np
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have L1 : 1 ≤ L := one_le_logBudget n
  have L0 : 0 ≤ L := zero_le_one.trans L1
  have Mp : 0 < M := bigStep_pos n np
  have Mn : M ≤ n := bigStep_le n np
  have Bp : 0 < B2cut n := Nat.floor_pos.mpr (Real.one_le_rpow n1 (by norm_num))
  have BH : B2cut n ≤ Hcut n := by
    have lp : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
    have hp : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := one_le_pow₀ lp
    unfold Hcut
    nlinarith [Nat.mul_le_mul_left (256 * B2cut n) hp]
  have harmonic : B12TwoGeometry.CornerFour.harmonicBox M ≤ L := by
    have h := harmonic_le_one_add_log M
    have hbox : B12TwoGeometry.CornerFour.harmonicBox M ≤ 1 + Real.log (M : ℝ) := by
      simpa only [B12TwoGeometry.CornerFour.harmonicBox, harmonic_eq_sum_Icc,
        Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
    exact hbox.trans (by
      exact add_le_add_right (Real.log_le_log (by exact_mod_cast Mp)
        (by exact_mod_cast (Mn.trans (Nat.le_add_right n 2)))) 1)
  have M2 : (M : ℝ) ^ 2 ≤ X := by
    calc
      _ ≤ ((n : ℝ) ^ (127 / 256 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (bigStep_upper n np) 2
      _ = X := by dsimp [X]; rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le]; norm_num
  have NB : (n : ℝ) / B2cut n ≤ 2 * X := by
    have hf : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (B2cut n : ℝ) :=
      floor_half_le (Real.one_le_rpow n1 (by norm_num))
    have hc : (n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (B2cut n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) by positivity)
      have eq : 2 * (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) / 2) = n := by
        calc
          _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
          _ = n := by rw [← Real.rpow_add nr]; norm_num
      rw [eq] at h
      exact h
    apply (div_le_iff₀ (by exact_mod_cast Bp)).mpr
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num :
        (2 / 3 : ℝ) ≤ 127 / 128)) (by norm_num)) (Nat.cast_nonneg _))
  have L2 : L ^ 2 ≤ T * L ^ 3 := by
    have h := pow_le_pow_right₀ L1 (by decide : 2 ≤ 3)
    exact h.trans (le_mul_of_one_le_left (pow_nonneg L0 3) T1)
  have tail := B12TwoGeometry.CornerFour.cornerCost_sum n M (B2cut n) (Hcut n) np Bp BH
  have hH0 : 0 ≤ B12TwoGeometry.CornerFour.harmonicBox M :=
    B12TwoGeometry.CornerFour.harmonicBox_nonneg M
  have h1 : (M : ℝ) ^ 2 * B12TwoGeometry.CornerFour.cornerLog n ^ 2 ≤ X * (T * L ^ 3) := by
    change (M : ℝ) ^ 2 * L ^ 2 ≤ _
    exact mul_le_mul M2 L2 (sq_nonneg _) (Real.rpow_nonneg nr.le _)
  have h2 : (M : ℝ) ^ 2 * B12TwoGeometry.CornerFour.harmonicBox M ^ 2 ≤ X * (T * L ^ 3) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 harmonic 2) (sq_nonneg _)).trans h1
  have h3 : ((n : ℝ) / B2cut n) * (n.divisors.card : ℝ) *
      B12TwoGeometry.CornerFour.harmonicBox M ^ 3 ≤ 2 * X * T * L ^ 3 := by
    exact mul_le_mul (mul_le_mul NB (divisorBound n le_rfl) (Nat.cast_nonneg _)
      (by positivity)) (pow_le_pow_left₀ hH0 harmonic 3) (by positivity) (by positivity)
  exact tail.trans (by nlinarith only [h1, h2, h3])

end
end B12TwoBudget




namespace B12Estimates
open Finset MeasureTheory ArithmeticFunction
open DyadicMixedB3ShortStep DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
open DyadicMixedB4ArcDecomposition DyadicMixedB4LowBand
open DyadicMixedB4EnergyTail DyadicMixedB4Scale
open B12TypeI
noncomputable section

def J (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t => plainPolynomial n (fun m => (u m : ℂ)) t *
      plainPolynomial n (fun m => (v m : ℂ)) t * phase (-(n : ℝ) * t)) t

theorem J_integrable (n : ℕ) (u v : ℕ → ℝ) :
    IntervalIntegrable ((wide n (B2cut n) (Hcut n))ᶜ.indicator
      (fun t => plainPolynomial n (fun m => (u m : ℂ)) t *
        plainPolynomial n (fun m => (v m : ℂ)) t * phase (-(n : ℝ) * t))) volume 0 1 := by
  apply indicator_intervalIntegrable _ (wide_measurable n (B2cut n) (Hcut n)).compl
  unfold plainPolynomial phase
  fun_prop

theorem J_comm (n : ℕ) (u v : ℕ → ℝ) : J n u v = J n v u := by
  unfold J
  congr 1
  funext t
  by_cases ht : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
  · simp only [Set.indicator_of_mem ht]
    ring
  · simp [ht]

theorem J_sub_left (n : ℕ) (u v w : ℕ → ℝ) :
    J n (fun m => u m - v m) w = J n u w - J n v w := by
  unfold J
  rw [← intervalIntegral.integral_sub (J_integrable n u w) (J_integrable n v w)]
  apply intervalIntegral.integral_congr
  intro t ht
  by_cases h : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
  · simp only [Set.indicator_of_mem h, plainPolynomial, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  · simp [h]

theorem band_Rpart (n lo hi : ℕ) :
    band n lo hi (Rpart n) = fun m =>
      band n lo hi vonMangoldt m - band n lo hi (Lpart n) m := by
  have h (k : ℕ) : Rpart n k = vonMangoldt k - Lpart n k := by
    have hv := congrArg (fun f : ArithmeticFunction ℝ => f k) (vaughan_identity n)
    change Lpart n k + Rpart n k = vonMangoldt k at hv
    linarith
  have same : (fun k => Rpart n k) = (fun k => vonMangoldt k - Lpart n k) := funext h
  change band n lo hi (fun k => Rpart n k) = _
  rw [same, band_sub]

def F (n : ℕ) : ℂ :=
  J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt) +
  J n (band n (Ucut n) (B1cut n) (Rpart n)) (band n (B1cut n) (B2cut n) (Lpart n))

theorem F_eq (n : ℕ) : F n =
    J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt) +
    J n (band n (Ucut n) (B1cut n) vonMangoldt) (band n (B1cut n) (B2cut n) (Lpart n)) -
    J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) (Lpart n)) := by
  rw [F, band_Rpart, J_sub_left]
  ring

theorem norm_single_le (n L B lo hi : ℕ) (hn : 65536 ≤ n)
    (hL : Ucut n ≤ L) (hB : B ≤ B2cut n) (hiBound : hi ≤ B2cut n)
    (SBound : Ucut n * Ucut n ≤ n)
    (cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (T1 : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖J n (band n L B vonMangoldt) (band n lo hi (Lpart n))‖ ≤
      (2 * T ^ 3) * B12Generic.totalConstantB * finalScaleB n T := by
  have np : 0 < n := by omega
  have Bn : B2cut n ≤ n := b2cut_le n np
  have hp : 0 < 2 * T ^ 3 := by positivity
  have steps := B12Actual.step_range n lo hi np hiBound cap
  have weights (u : ℕ) (hu : u ∈ Icc 1 (bigStep n)) :
      (∑ i ∈ (B12Actual.atoms n lo hi).filter (fun i => B12Actual.step i = u),
        ‖B12Actual.weight n i‖) ≤ (2 * T ^ 3) * logBudget n :=
    B12Actual.fibre_bound n lo hi np (hiBound.trans Bn) SBound T1 divisorBound u
      (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans (bigStep_le n np))
  have h := B12FiniteWaves.norm_pair_le n L B (B12Actual.atoms n lo hi)
    B12Actual.step (B12Actual.lower n) (B12Actual.upper n) (B12Actual.weight n)
    (2 * T ^ 3) hp (by omega) hn hL hB width cover steps
    (fun i _ => B12Actual.upper_le n i) weights T1 divisorBound
  have eq : J n (band n L B vonMangoldt) (band n lo hi (Lpart n)) =
      B12FiniteWaves.pair n L B (B12Actual.atoms n lo hi) B12Actual.step
        (B12Actual.lower n) (B12Actual.upper n) (B12Actual.weight n) := by
    unfold J B12FiniteWaves.pair
    congr 1
    funext t
    by_cases ht : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem ht]
      rw [B12Actual.series n lo hi (hiBound.trans Bn) t]
      rfl
    · simp [ht]
  rw [eq]
  exact h

set_option maxHeartbeats 1000000 in
theorem waves_integral_eq_pair {ι κ : Type} (n : ℕ) (A : Finset ι) (B : Finset κ)
    (u l r : ι → ℕ) (v k s : κ → ℕ) (a : ι → ℂ) (b : κ → ℂ) :
    (∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
      (fun t => (∑ i ∈ A, a i * wave (u i) (l i) (r i) t) *
        (∑ j ∈ B, b j * wave (v j) (k j) (s j) t) * phase (-(n : ℝ) * t)) t) =
      B12TwoWaves.pair n A B u l r v k s a b := by
  classical
  let D := (wide n (B2cut n) (Hcut n))ᶜ
  let osc (i : ι) (j : κ) (t : ℝ) :=
    wave (u i) (l i) (r i) t * wave (v j) (k j) (s j) t * phase (-(n : ℝ) * t)
  have hint (i : ι) (j : κ) : IntervalIntegrable (D.indicator (osc i j)) volume 0 1 := by
    apply indicator_intervalIntegrable _ (wide_measurable n (B2cut n) (Hcut n)).compl
    unfold osc wave phase
    fun_prop
  have hf (t : ℝ) : D.indicator
      (fun t => (∑ i ∈ A, a i * wave (u i) (l i) (r i) t) *
        (∑ j ∈ B, b j * wave (v j) (k j) (s j) t) * phase (-(n : ℝ) * t)) t =
      ∑ i ∈ A, ∑ j ∈ B, (a i * b j) * D.indicator (osc i j) t := by
    by_cases ht : t ∈ D
    · simp only [Set.indicator_of_mem ht, sum_mul, mul_sum, osc]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    · simp [ht]
  change (∫ t in (0 : ℝ)..1, D.indicator _ t) = _
  simp_rw [hf]
  have outerInt (i : ι) : IntervalIntegrable
      (fun t => ∑ j ∈ B, (a i * b j) * D.indicator (osc i j) t) volume 0 1 := by
    convert (IntervalIntegrable.sum B (fun j _ => (hint i j).const_mul (a i * b j))) using 1
    ext t
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun i _ => outerInt i)]
  unfold B12TwoWaves.pair
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hint i j).const_mul (a i * b j))]
  apply sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem norm_both_le (n lo hi lo' hi' : ℕ) (hn : 65536 ≤ n)
    (hiBound : hi ≤ B2cut n) (hiBound' : hi' ≤ B2cut n)
    (SBound : Ucut n * Ucut n ≤ n)
    (cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    {T : ℝ} (T1 : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖J n (band n lo hi (Lpart n)) (band n lo' hi' (Lpart n))‖ ≤
      (16 * B12TwoWaves.K) * T ^ 7 * logBudget n ^ 5 * (n : ℝ) ^ (127 / 128 : ℝ) := by
  have np : 0 < n := by omega
  have Bn : B2cut n ≤ n := b2cut_le n np
  let A := B12Actual.atoms n lo hi
  let B := B12Actual.atoms n lo' hi'
  let w := B12Actual.weight n
  let W := (2 * T ^ 3) * logBudget n
  have W0 : 0 ≤ W := mul_nonneg (by positivity) (zero_le_one.trans (one_le_logBudget n))
  have stepA : ∀ i ∈ A, B12Actual.step i ∈ Icc 1 (bigStep n) :=
    fun i hmem => mem_Icc.mpr (B12Actual.step_range n lo hi np hiBound cap i hmem)
  have stepB : ∀ i ∈ B, B12Actual.step i ∈ Icc 1 (bigStep n) :=
    fun i hi => mem_Icc.mpr (B12Actual.step_range n lo' hi' np hiBound' cap i hi)
  have weightA (u : ℕ) (hu : u ∈ Icc 1 (bigStep n)) :
      (∑ i ∈ A.filter (fun i => B12Actual.step i = u), ‖w i‖) ≤ W :=
    B12Actual.fibre_bound n lo hi np (hiBound.trans Bn) SBound T1 divisorBound u
      (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans (bigStep_le n np))
  have weightB (u : ℕ) (hu : u ∈ Icc 1 (bigStep n)) :
      (∑ i ∈ B.filter (fun i => B12Actual.step i = u), ‖w i‖) ≤ W :=
    B12Actual.fibre_bound n lo' hi' np (hiBound'.trans Bn) SBound T1 divisorBound u
      (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans (bigStep_le n np))
  have eq : J n (band n lo hi (Lpart n)) (band n lo' hi' (Lpart n)) =
      B12TwoWaves.pair n A B B12Actual.step (B12Actual.lower n) (B12Actual.upper n)
        B12Actual.step (B12Actual.lower n) (B12Actual.upper n) w w := by
    unfold J
    have f (t : ℝ) := B12Actual.series n lo hi (hiBound.trans Bn) t
    have g (t : ℝ) := B12Actual.series n lo' hi' (hiBound'.trans Bn) t
    simp_rw [f, g]
    exact waves_integral_eq_pair ..
  rw [eq]
  have key := B12TwoWaves.norm_pair_le n A B B12Actual.step (B12Actual.lower n)
    (B12Actual.upper n) B12Actual.step (B12Actual.lower n) (B12Actual.upper n) w w
    W W W0 W0 hn width stepA stepB
    (fun i _ => B12Actual.upper_le n i) (fun i _ => B12Actual.upper_le n i) weightA weightB
  have cost := B12TwoBudget.cost_sum_le n hn T1 divisorBound
  exact key.trans ((mul_le_mul_of_nonneg_left cost
    (mul_nonneg (mul_nonneg B12TwoWaves.Kpos.le W0) W0)).trans_eq
    (by dsimp [W]; ring))

def totalConstant : ℝ := 4 * B12Generic.totalConstantB + 16 * B12TwoWaves.K
theorem totalConstant_nonneg : 0 ≤ totalConstant :=
  show _ from add_nonneg (mul_nonneg (by norm_num) B12Generic.totalConstantB_nonnegative)
    (mul_nonneg (by norm_num) B12TwoWaves.Kpos.le)

theorem norm_F_le (n : ℕ) (hn : 65536 ≤ n)
    (SBound : Ucut n * Ucut n ≤ n)
    (cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (T1 : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖F n‖ ≤ totalConstant * T ^ 7 * logBudget n ^ 7 * (n : ℝ) ^ (255/256 : ℝ) := by
  have np : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast np
  have cuts : Ucut n ≤ B1cut n ∧ B1cut n ≤ B2cut n := by
    exact ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/16 : ℝ) ≤ 1/4)),
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/4 : ℝ) ≤ 1/3))⟩
  let x := J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt)
  let y := J n (band n (Ucut n) (B1cut n) vonMangoldt) (band n (B1cut n) (B2cut n) (Lpart n))
  let z := J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) (Lpart n))
  let Y := T ^ 7 * logBudget n ^ 7 * (n : ℝ) ^ (255/256 : ℝ)
  have hx : ‖x‖ ≤ (2 * B12Generic.totalConstantB) * Y := by
    dsimp [x]
    rw [J_comm]
    exact (norm_single_le n (B1cut n) (B2cut n) (Ucut n) (B1cut n) hn cuts.1 le_rfl
      cuts.2 SBound cap width cover T1 divisorBound).trans_eq (by unfold finalScaleB; dsimp [Y]; ring)
  have hy : ‖y‖ ≤ (2 * B12Generic.totalConstantB) * Y :=
    (norm_single_le n (Ucut n) (B1cut n) (B1cut n) (B2cut n) hn le_rfl cuts.2
      le_rfl SBound cap width cover T1 divisorBound).trans_eq (by unfold finalScaleB; dsimp [Y]; ring)
  have hz : ‖z‖ ≤ (16 * B12TwoWaves.K) * Y := by
    have h := norm_both_le n (Ucut n) (B1cut n) (B1cut n) (B2cut n) hn cuts.2 le_rfl
      SBound cap width T1 divisorBound
    apply h.trans
    have L1 := one_le_logBudget n
    have L0 := zero_le_one.trans L1
    have T0 := zero_le_one.trans T1
    have p1 : logBudget n ^ 5 ≤ logBudget n ^ 7 := pow_le_pow_right₀ L1 (by decide)
    have p2 : (n : ℝ) ^ (127/128 : ℝ) ≤ (n : ℝ) ^ (255/256 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    dsimp [Y]
    have pos : 0 ≤ (16 * B12TwoWaves.K) * T ^ 7 :=
      mul_nonneg (mul_nonneg (by norm_num) B12TwoWaves.Kpos.le) (pow_nonneg T0 7)
    calc
      _ ≤ ((16 * B12TwoWaves.K) * T ^ 7) * (logBudget n ^ 7 * (n : ℝ) ^ (255/256 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul p1 p2 (Real.rpow_nonneg nr.le _) (pow_nonneg L0 7)) pos
      _ = _ := by ring
  have eq : F n = x + y - z := F_eq n
  rw [eq]
  have tri : ‖x + y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_sub_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  calc
    _ ≤ totalConstant * Y := by
      unfold totalConstant
      linarith only [tri, hx, hy, hz]
    _ = _ := by dsimp [Y]; ring

end
end B12Estimates




namespace B12Scales
open Finset Filter Topology DyadicMixedB3ShortStep
open DyadicMixedB4DivisorGrowth DyadicMixedB4EnergyTail DyadicMixedB4TailScale DyadicMixedB4Scale
noncomputable section

/- Divisor and logarithm envelopes adapted from BlueType2B2B3RootStep, Apache-2.0. -/
theorem divisor_envelope : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 4096 : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower 4096 (by decide)
  let p : ℝ := 1 / 4096
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by norm_num [p]), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 4096) standard
      (show 0 ≤ p by norm_num [p])
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    norm_num [p] at powered ⊢
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

theorem eventually_log_budget_le :
    ∀ᶠ n : ℕ in atTop, logBudget n ≤ (n : ℝ) ^ (1 / 4096 : ℝ) := by
  have limit : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 4096 : ℝ)) atTop (𝓝 0) := by
    have realLimit := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (show (0 : ℝ) < 1 / 4096 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Nat.cast_one, Function.comp_def] using
      realLimit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)]
    with n hn small
  have nLower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nPositive : (0 : ℝ) < n := by linarith only [nLower]
  have logTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) nLower
  have big : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [nLower])
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logSquare := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) big
  rw [Real.log_pow] at logSquare
  norm_num at logSquare
  have logBound : logBudget n ≤ 4 * Real.log n := by
    unfold logBudget
    linarith only [logSquare, logTwo, Real.log_two_gt_d9]
  have divided := (div_lt_iff₀ (Real.rpow_pos_of_pos nPositive _)).mp small
  exact logBound.trans (by linarith only [divided])


theorem cut_order (n : ℕ) (hn : 0 < n) : Ucut n ≤ B1cut n ∧ B1cut n ≤ B2cut n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/16 : ℝ) ≤ 1/4)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/4 : ℝ) ≤ 1/3))⟩

theorem square_cut_le (n : ℕ) (hn : 0 < n) : Ucut n * Ucut n ≤ n := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : (Ucut n : ℝ) ≤ (n : ℝ) ^ (1/16 : ℝ) := Nat.floor_le (by positivity)
  have h : (Ucut n : ℝ) * Ucut n ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1/16 : ℝ) * (n : ℝ) ^ (1/16 : ℝ) := mul_le_mul hu hu (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (1/8 : ℝ) := by rw [← Real.rpow_add nr]; norm_num
      _ ≤ n := Real.rpow_le_self_of_one_le n1 (by norm_num)
  exact_mod_cast h

theorem eventually_factor_steps :
    ∀ᶠ n : ℕ in atTop, B2cut n * (Ucut n * Ucut n) ≤ bigStep n := by
  have lim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 29/768)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 65536, lim.eventually_ge_atTop 4] with n hn h4
  change 4 ≤ (n : ℝ) ^ (29/768 : ℝ) at h4
  have np : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  have hb : (B2cut n : ℝ) ≤ (n : ℝ) ^ (1/3 : ℝ) := Nat.floor_le (by positivity)
  have hu : (Ucut n : ℝ) ≤ (n : ℝ) ^ (1/16 : ℝ) := Nat.floor_le (by positivity)
  have upper : ((B2cut n * (Ucut n * Ucut n) : ℕ) : ℝ) ≤ (n : ℝ) ^ (11/24 : ℝ) := by
    push_cast
    calc
      _ ≤ (n : ℝ) ^ (1/3 : ℝ) * ((n : ℝ) ^ (1/16 : ℝ) * (n : ℝ) ^ (1/16 : ℝ)) := by gcongr
      _ = _ := by rw [← Real.rpow_add nr, ← Real.rpow_add nr]; norm_num
  have eq : (n : ℝ) ^ (11/24 : ℝ) * (n : ℝ) ^ (29/768 : ℝ) = (n : ℝ) ^ (127/256 : ℝ) := by
    rw [← Real.rpow_add nr]; norm_num
  have h := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg nr.le (11/24 : ℝ))
  rw [eq] at h
  have bound : ((B2cut n * (Ucut n * Ucut n) : ℕ) : ℝ) ≤ bigStep n :=
    upper.trans ((by linarith only [h] : (n : ℝ) ^ (11/24 : ℝ) ≤
      (n : ℝ) ^ (127/256 : ℝ) / 4).trans (bigStep_lower n hn))
  exact_mod_cast bound

theorem eventually_budget (C e : ℝ) (hC : 0 ≤ C) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧
      (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      C * T ^ 7 * logBudget n ^ 7 * (n : ℝ) ^ (255/256 : ℝ) ≤ e * n := by
  obtain ⟨D, D1, divs⟩ := divisor_envelope
  have D0 : 0 ≤ D := zero_le_one.trans D1
  have lim : Tendsto (fun n : ℕ => (C * D ^ 7) * (n : ℝ) ^ (-(1/2048) : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2048)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.mul h
  filter_upwards [eventually_ge_atTop 2, eventually_log_budget_le, lim.eventually_lt_const he]
    with n hn hlog small
  have np : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast np
  let X := (n : ℝ) ^ (1/4096 : ℝ)
  let T := D * X
  have X1 : 1 ≤ X := Real.one_le_rpow n1 (by norm_num)
  have X0 : 0 ≤ X := zero_le_one.trans X1
  have T1 : 1 ≤ T := D1.trans (le_mul_of_one_le_right D0 X1)
  refine ⟨T, T1, divs n, ?_⟩
  have powEq : X ^ 14 * (n : ℝ) ^ (255/256 : ℝ) =
      (n : ℝ) ^ (-(1/2048) : ℝ) * n := by
    unfold X
    rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le, ← Real.rpow_add nr]
    calc
      _ = (n : ℝ) ^ (-(1/2048) + 1 : ℝ) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add nr, Real.rpow_one]
  calc
    _ ≤ C * T ^ 7 * X ^ 7 * (n : ℝ) ^ (255/256 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n)) hlog 7)
        (mul_nonneg hC (pow_nonneg (zero_le_one.trans T1) 7))) (Real.rpow_nonneg nr.le _)
    _ = (C * D ^ 7) * (X ^ 14 * (n : ℝ) ^ (255/256 : ℝ)) := by dsimp [T]; ring
    _ = ((C * D ^ 7) * (n : ℝ) ^ (-(1/2048) : ℝ)) * n := by rw [powEq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le nr.le

end
end B12Scales




namespace B12Final
open Filter DyadicMixedB3ShortStep DyadicMixedB4Scale DyadicMixedB4ArcGeometry

theorem saving : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N,
    ‖B12Estimates.F n‖ ≤ e * (n : ℝ) := by
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 65536, eventually_width_bigStep,
    eventually_cover_bigStep, B12Scales.eventually_factor_steps,
    B12Scales.eventually_budget B12Estimates.totalConstant e B12Estimates.totalConstant_nonneg he]
    with n hn width cover cap budget
  obtain ⟨T, T1, divs, small⟩ := budget
  exact (B12Estimates.norm_F_le n hn (B12Scales.square_cut_le n (by omega))
    cap width cover T1 divs).trans small

end B12Final

theorem Conjectures.Goldbach.B12SecondaryVaughanMixed : (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (L n)) (coeff n (B₁ n) (B₂ n) Λ) +
      J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (L n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  classical
  dsimp only
  intro e he
  obtain ⟨N, h⟩ := B12Final.saving e he
  refine ⟨N, fun n hn _ => ?_⟩
  simpa [B12Estimates.F, B12Estimates.J, B12TypeI.band, B12TypeI.Lpart, B12TypeI.Rpart,
    B12TypeI.logPart, B12TypeI.zetaPart, B12TypeI.shortFactor, B12TypeI.smallMu,
    B12TypeI.smallLambda, B12TypeI.trunc, B12TypeI.mob,
    DyadicMixedB3ShortStep.Ucut, DyadicMixedB3ShortStep.B1cut,
    DyadicMixedB3ShortStep.B2cut, DyadicMixedB3ShortStep.Hcut,
    DyadicMixedB4LowBand.lowMoebiusWeight, DyadicMixedB4ArcGeometry.wide,
    DyadicMixedB4ArcDecomposition.plainPolynomial, DyadicMixedB4Geometric.phase] using h n hn

