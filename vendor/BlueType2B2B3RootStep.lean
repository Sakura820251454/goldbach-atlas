import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4

/-!
# Root-step estimate for the Type-II (2,3)-band circle coefficient

Task `L-goldbach-blue-type2-b2-b3-root-step`: the deep-arc integral of `S(P) * S(R) * E(-n x)` is
`o(n)` uniformly in `lo`, `hi`, `cap`, where the step `d * b` of the truncated band-3 coefficient
`R` is capped by `min cap (floor (sqrt n / log (n + 2) ^ 64))`.

The decomposition into short-step atoms, the outside and near split, the smoothing of the window
integrals and the replacement by primitive characters follow the verified short-step module
`Conjectures.Goldbach.FrontierType2B2B3ShortStep` (mtrya), re-stated here for the new cap; the
analytic input is `Conjectures.Goldbach.FrontierType2B2B4`. The sections on atoms, reduction,
fibre weights, splitting, smoothing and primitive replacement are adapted from the first module,
and four block and tail lemmas are adapted from the second one (both carry their own source
notes, Apache-2.0).

At this cap the power saving of the verified proof is gone and only a power of the logarithm is
left, so three estimates are redone:
* the outside part uses the mean square of the band-2 coefficients (second moment of the divisor
  function) in the Parseval step;
* the bilinear block uses the mean square of the Mobius weights on each gcd fibre and the bound
  `r / phi(r) ≤ 1 + log_2 r`;
* the modulus tail keeps the least common multiple of `g` and `f` and the cut
  `d * lcm(g, f) ≤ M`, which removes the dependence on the divisors of `n` in the only term
  without a power saving.
-/

namespace BT2

open Finset

noncomputable section

/-! ### Band parameters -/

/-- `U(n) = floor(n^(1/16))`, the small Mobius cutoff. -/
def Ucut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊

/-- `B1(n) = floor(n^(1/4))`, the lower edge of band 2. -/
def B1cut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- `B2(n) = floor(n^(1/3))`, the upper edge of band 2 and the wide-arc radius. -/
def B2cut (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- Wide-arc width parameter `H(n)`. -/
def Hcut (n : ℕ) : ℕ := 256 * B2cut n * (Nat.log 2 (n + 2)) ^ 2

/-- The raw cap of the statement: `floor(sqrt n / log(n+2)^64)`. -/
def rawStep (n : ℕ) : ℕ := ⌊Real.sqrt n / (Real.log ((n : ℝ) + 2))^64⌋₊

/-- Working cap: the raw cap, lifted to be at least one. -/
def bigStep (n : ℕ) : ℕ := max 1 (rawStep n)

/-- Mobius as a real number, matching the frozen statement's `μ`. -/
def muReal (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The truncated band-3 coefficient `R`. -/
def shortCoeff (n lo hi cap m : ℕ) : ℂ :=
  ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
    ∑ d ∈ (Nat.divisors a).filter
        (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi),
      (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)

/-- The frozen coefficient, with the raw cap. -/
def rawCoeff (n lo hi cap m : ℕ) : ℂ :=
  ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
    ∑ d ∈ (Nat.divisors a).filter
        (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (rawStep n) ∧ a ≤ hi),
      (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)

theorem rawCoeff_eq (n lo hi cap : ℕ) (h : 1 ≤ rawStep n) :
    rawCoeff n lo hi cap = shortCoeff n lo hi cap := by
  funext m
  unfold rawCoeff shortCoeff bigStep
  rw [max_eq_right h]

/-- Each Mobius value has complex norm at most one. -/
theorem norm_muReal_le_one (d : ℕ) : ‖(-(muReal d : ℂ))‖ ≤ 1 := by
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  simp only [muReal]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

/-! ### Hyperbola expansion into short-step atoms -/

/-- Vaughan-style hyperbola expansion of the truncated band-3 coefficient into
short-step atoms: `b` carries the von Mangoldt weight, `d` the Mobius factor and
`k` the remaining cofactor, with the step `d * b` capped by `min cap (M n)`. -/
theorem shortCoeff_hyperbola (n lo hi cap : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ range (n + 1), shortCoeff n lo hi cap m * f m)
      = ∑ b ∈ Ioc (Ucut n) n,
          ∑ d ∈ Icc 1 (min (Ucut n) (n / b)),
            ∑ k ∈ Ioc (lo / d) (n / (d * b)),
              (if d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi
                then (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
                      * f (d * b * k)
                else 0) := by
  classical
  have partition : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [partition, sum_insert (by simp)]
  have zeroCoeff : shortCoeff n lo hi cap 0 = 0 := by
    simp only [shortCoeff, Nat.divisors_zero, filter_empty, sum_empty]
  simp only [zeroCoeff, zero_mul, zero_add]
  have expand : ∀ m : ℕ, shortCoeff n lo hi cap m * f m
      = ∑ a ∈ Nat.divisors m,
          if lo < a ∧ Ucut n < m / a then
            ∑ d ∈ Nat.divisors a,
              if d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi then
                (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ) * f m
              else 0
          else 0 := by
    intro m
    simp only [shortCoeff, Finset.sum_mul]
    simp only [Finset.sum_filter]
  simp only [expand]
  have key := DyadicMixedB4Arithmetic.finite_divisor_triples n (Ucut n) lo n (le_refl n)
    (fun a b hlo hab => by
      have ha1 : 1 ≤ a := by omega
      have h1 : b * 1 ≤ b * a := Nat.mul_le_mul_left b ha1
      rw [mul_one, mul_comm b a] at h1
      exact le_trans h1 hab)
    (fun d b k => if d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi then
        (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) * f (d * b * k)
      else 0)
  refine Eq.trans ?_ key
  refine sum_congr rfl fun m _ => ?_
  refine sum_congr rfl fun a aMem => ?_
  have ham : a ∣ m := Nat.dvd_of_mem_divisors aMem
  by_cases hpa : lo < a ∧ Ucut n < m / a
  · simp [hpa]
    refine sum_congr rfl fun d dMem => ?_
    have hdm : d ∣ a := Nat.dvd_of_mem_divisors dMem
    have hac : d * (a / d) = a := Nat.mul_div_cancel' hdm
    have hmc : d * (m / a) * (a / d) = m := by
      calc d * (m / a) * (a / d) = (m / a) * (d * (a / d)) := by
            rw [mul_comm d (m / a), mul_assoc]
        _ = (m / a) * a := by rw [hac]
        _ = m := by rw [mul_comm (m / a) a]; exact Nat.mul_div_cancel' ham
    simp only [hac, hmc]
    by_cases h1 : d ≤ Ucut n <;> by_cases h2 : d * (m / a) ≤ min cap (bigStep n) <;>
      by_cases h3 : a ≤ hi <;> simp [h1, h2, h3]
  · simp [hpa]

/-! ### Short-step atoms and the wave decomposition -/

section ShortAtoms

open DyadicMixedB4Geometric

theorem one_le_log_add_two (n : ℕ) (hn : 0 < n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  linarith

theorem logPow_exists (n : ℕ) : ∃ y : ℝ, y = (Real.log ((n : ℝ) + 2)) ^ 64 := ⟨_, rfl⟩

/-- The 64th power of `log (n + 2)`, placed behind a choice so that it is never unfolded. -/
def logPow (n : ℕ) : ℝ := Classical.choose (logPow_exists n)

theorem logPow_def (n : ℕ) : logPow n = (Real.log ((n : ℝ) + 2)) ^ 64 :=
  Classical.choose_spec (logPow_exists n)

theorem one_le_logPow (n : ℕ) (hn : 0 < n) : 1 ≤ logPow n := by
  rw [logPow_def]
  exact one_le_pow₀ (one_le_log_add_two n hn)

theorem logPow_pos (n : ℕ) (hn : 0 < n) : 0 < logPow n :=
  lt_of_lt_of_le one_pos (one_le_logPow n hn)

theorem logPow_nonneg (n : ℕ) : 0 ≤ logPow n := by
  rw [logPow_def]
  positivity

theorem rawStep_eq (n : ℕ) : rawStep n = ⌊Real.sqrt n / logPow n⌋₊ := by
  unfold rawStep
  rw [logPow_def]

theorem rawStep_le (n : ℕ) : rawStep n ≤ n := by
  unfold rawStep
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have hpow : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 64 := one_le_pow₀ (one_le_log_add_two n h)
    have hsqrt : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hn1]
    apply Nat.floor_le_of_le
    calc Real.sqrt n / (Real.log ((n : ℝ) + 2)) ^ 64
        ≤ Real.sqrt n := div_le_self (Real.sqrt_nonneg _) hpow
      _ ≤ n := hsqrt

/-- The working cap never exceeds `n`. -/
theorem bigStep_le (n : ℕ) (hn : 0 < n) : bigStep n ≤ n :=
  max_le hn (rawStep_le n)

/-- The working cap is positive. -/
theorem bigStep_pos (n : ℕ) (_hn : 0 < n) : 0 < bigStep n :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem bigStep_eq (n : ℕ) (h : 1 ≤ rawStep n) : bigStep n = rawStep n := max_eq_right h

/-- Short-step atoms, indexed by the von Mangoldt variable `b` (first projection)
and the Mobius variable `d` (second projection), restricted by the short-step cap
`d * b ≤ min cap (M n)`. -/
def shortAtoms (n lo hi cap : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc (Ucut n) n) ×ˢ (Icc 1 (Ucut n))).filter
    (fun p => p.2 * p.1 ≤ min cap (bigStep n))

/-- Mobius-von Mangoldt weight of a short-step atom. -/
def shortWeight (p : ℕ × ℕ) : ℂ :=
  (-(muReal p.2 : ℂ)) * ((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ)

/-- Step of a short-step atom. -/
def shortStep (p : ℕ × ℕ) : ℕ := p.1 * p.2

/-- Lower edge of the short cofactor range of an atom. -/
def shortLow (lo : ℕ) (p : ℕ × ℕ) : ℕ := lo / p.2

/-- Upper edge of the short cofactor range: the hyperbola bound and the `hi`
truncation combine into a minimum. -/
def shortHigh (n hi : ℕ) (p : ℕ × ℕ) : ℕ := min (n / shortStep p) (hi / p.2)

theorem Ioc_filter_mul_le (d hi a b : ℕ) (hd : 0 < d) :
    (Ioc a b).filter (fun k => d * k ≤ hi) = Ioc a (min b (hi / d)) := by
  ext k
  have key : d * k ≤ hi ↔ k ≤ hi / d := by
    rw [Nat.mul_comm d k, Nat.le_div_iff_mul_le hd]
  simp only [mem_filter, mem_Ioc, key, le_min_iff, and_assoc]

/-- The truncated band-3 coefficient is a weighted sum of short-step waves: this
is the atom decomposition that feeds the outside/near split of
`DyadicMixedB4ArcDecomposition.split_shifted_wave`. -/
theorem shortPolynomial_eq (n lo hi cap : ℕ) (x : ℝ) :
    (∑ m ∈ range (n + 1), shortCoeff n lo hi cap m * phase ((m : ℝ) * x))
      = ∑ p ∈ shortAtoms n lo hi cap,
          shortWeight p * wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x := by
  classical
  have key := shortCoeff_hyperbola n lo hi cap (fun m => phase ((m : ℝ) * x))
  have innerPos : ∀ b d : ℕ, 0 < d → d * b ≤ min cap (bigStep n) →
      (∑ k ∈ Ioc (lo / d) (n / (d * b)),
          (if d * k ≤ hi
            then (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
                * phase (((d * b * k : ℕ) : ℝ) * x)
            else 0))
        = shortWeight (b, d) * wave (shortStep (b, d)) (shortLow lo (b, d))
            (shortHigh n hi (b, d)) x := by
    intro b d hd hcap
    rw [← Finset.sum_filter, Ioc_filter_mul_le d hi (lo / d) (n / (d * b)) hd]
    simp only [shortWeight, shortStep, shortLow, shortHigh, wave, Nat.mul_comm b d]
    rw [← Finset.mul_sum]
  have perB : ∀ b ∈ Ioc (Ucut n) n,
      (∑ d ∈ Icc 1 (min (Ucut n) (n / b)),
          ∑ k ∈ Ioc (lo / d) (n / (d * b)),
            (if d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi
              then (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
                  * phase (((d * b * k : ℕ) : ℝ) * x)
              else 0))
        = ∑ d ∈ Icc 1 (Ucut n),
            (if d * b ≤ min cap (bigStep n)
              then shortWeight (b, d) * wave (shortStep (b, d)) (shortLow lo (b, d))
                  (shortHigh n hi (b, d)) x
              else 0) := by
    intro b bMem
    have bpos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp bMem).1
    have hn : 0 < n := lt_of_lt_of_le bpos (mem_Ioc.mp bMem).2
    have hIcc : Icc 1 (min (Ucut n) (n / b))
        = (Icc 1 (Ucut n)).filter (fun d => d * b ≤ n) := by
      ext d
      have hdiv : d ≤ n / b ↔ d * b ≤ n := by
        rw [Nat.le_div_iff_mul_le bpos, Nat.mul_comm d b]
      simp only [mem_Icc, mem_filter, le_min_iff, hdiv, and_assoc]
    have step : ∀ d ∈ Icc 1 (Ucut n),
        (∑ k ∈ Ioc (lo / d) (n / (d * b)),
            (if d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi
              then (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
                  * phase (((d * b * k : ℕ) : ℝ) * x)
              else 0))
          = (if d * b ≤ min cap (bigStep n)
              then shortWeight (b, d) * wave (shortStep (b, d)) (shortLow lo (b, d))
                  (shortHigh n hi (b, d)) x
              else 0) := by
      intro d dMem
      have hd : 0 < d := lt_of_lt_of_le zero_lt_one (mem_Icc.mp dMem).1
      by_cases hcap : d * b ≤ min cap (bigStep n)
      · rw [if_pos hcap]
        have hs : ∀ k : ℕ, (d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi) ↔ (d * k ≤ hi) := by
          intro k; simp [hcap]
        simp_rw [hs]
        exact innerPos b d hd hcap
      · rw [if_neg hcap]
        refine sum_eq_zero fun k _ => ?_
        simp [hcap]
    calc (∑ d ∈ Icc 1 (min (Ucut n) (n / b)),
            ∑ k ∈ Ioc (lo / d) (n / (d * b)),
              (if d * b ≤ min cap (bigStep n) ∧ d * k ≤ hi
                then (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
                    * phase (((d * b * k : ℕ) : ℝ) * x)
                else 0))
        = ∑ d ∈ (Icc 1 (Ucut n)).filter (fun d => d * b ≤ n),
            (if d * b ≤ min cap (bigStep n)
              then shortWeight (b, d) * wave (shortStep (b, d)) (shortLow lo (b, d))
                  (shortHigh n hi (b, d)) x
              else 0) := by
          rw [hIcc]
          refine sum_congr rfl fun d hMem => ?_
          exact step d ((Finset.mem_filter.mp hMem).1)
      _ = ∑ d ∈ Icc 1 (Ucut n),
            (if d * b ≤ min cap (bigStep n)
              then shortWeight (b, d) * wave (shortStep (b, d)) (shortLow lo (b, d))
                  (shortHigh n hi (b, d)) x
              else 0) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro d hdMem hdNot
          have hnb : ¬ (d * b ≤ n) := fun h =>
            hdNot (Finset.mem_filter.mpr ⟨hdMem, h⟩)
          have hncap : ¬ (d * b ≤ min cap (bigStep n)) := fun hc =>
            hnb (le_trans hc (le_trans (min_le_right _ _) (bigStep_le n hn)))
          simp [hncap]
  rw [key, shortAtoms, Finset.sum_filter, Finset.sum_product]
  refine sum_congr rfl fun b bMem => ?_
  exact perB b bMem

end ShortAtoms

/-! ### Reduction of the frozen deep-arc integral to short-step atoms -/

section Reduction

open MeasureTheory
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4Scale DyadicMixedB4LowBand

/-- Band-2 coefficient, complex-valued: matches the frozen statement's `P`. -/
def bandTwo (n m : ℕ) : ℂ := ((lowBandCoefficient (Ucut n) (B1cut n) (B2cut n) m : ℝ) : ℂ)

/-- The deep-arc (minor-arc) integral in the frozen form. -/
def deepIntegral (n lo hi cap : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => plainPolynomial n (bandTwo n) x *
      plainPolynomial n (shortCoeff n lo hi cap) x * phase (-(n : ℝ) * x)) t

/-- Integral of the band-2 shifted polynomial against one atom's wave. -/
def atomIntegral (n lo hi cap : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x *
      wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x) t

/-- The reduced target: weighted sum of per-atom integrals. -/
def atomSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, shortWeight p * atomIntegral n lo hi cap p

theorem deepIntegral_eq_atomSum (n lo hi cap : ℕ) :
    deepIntegral n lo hi cap = atomSum n lo hi cap := by
  classical
  have hint : ∀ p ∈ shortAtoms n lo hi cap,
      IntervalIntegrable (fun t => ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => shiftedPolynomial n (bandTwo n) x *
          wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x) t) volume (0:ℝ) 1 := by
    intro p _
    refine indicator_intervalIntegrable ?_ (wide_measurable n (B2cut n) (Hcut n)).compl
    exact (shiftedPolynomial_continuous n (bandTwo n)).mul
      (DyadicMixedB4OffWaveMoment.wave_continuous _ _ _)
  have hfun : ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => plainPolynomial n (bandTwo n) x *
          plainPolynomial n (shortCoeff n lo hi cap) x * phase (-(n : ℝ) * x))
      = fun t => ∑ p ∈ shortAtoms n lo hi cap,
          shortWeight p * (((wide n (B2cut n) (Hcut n))ᶜ).indicator
            (fun x => shiftedPolynomial n (bandTwo n) x *
              wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x) t) := by
    funext x
    by_cases hmem : x ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem hmem]
      have hfact : (∑ p ∈ shortAtoms n lo hi cap,
              shortWeight p * (shiftedPolynomial n (bandTwo n) x *
                wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x))
          = shiftedPolynomial n (bandTwo n) x * (∑ p ∈ shortAtoms n lo hi cap,
              shortWeight p * wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x) := by
        have h1 : (∑ p ∈ shortAtoms n lo hi cap,
                shortWeight p * (shiftedPolynomial n (bandTwo n) x *
                  wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x))
            = (∑ p ∈ shortAtoms n lo hi cap,
              shiftedPolynomial n (bandTwo n) x *
                (shortWeight p * wave (shortStep p) (shortLow lo p) (shortHigh n hi p) x)) := by
          refine sum_congr rfl fun p _ => ?_
          ring
        rw [h1, ← Finset.mul_sum]
      rw [hfact, ← shortPolynomial_eq n lo hi cap x, shiftedPolynomial_eq n (bandTwo n) x]
      simp only [plainPolynomial]
      ring
    · simp [hmem]
  rw [deepIntegral, hfun, intervalIntegral.integral_finsetSum
    (fun p hp => (hint p hp).const_mul (shortWeight p))]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

/-- The deep-arc integral with the raw cap: this is the frozen expression. -/
def rawIntegral (n lo hi cap : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => plainPolynomial n (bandTwo n) x *
      plainPolynomial n (rawCoeff n lo hi cap) x * phase (-(n : ℝ) * x)) t

theorem rawIntegral_eq (n lo hi cap : ℕ) (h : 1 ≤ rawStep n) :
    rawIntegral n lo hi cap = deepIntegral n lo hi cap := by
  unfold rawIntegral deepIntegral
  rw [rawCoeff_eq n lo hi cap h]

end Reduction

/-! ### Uniform fibre weight bound for the off-wave mass -/

section Fibre

open DyadicMixedB4Scale

theorem mem_shortAtoms {n lo hi cap : ℕ} {p : ℕ × ℕ} (hp : p ∈ shortAtoms n lo hi cap) :
    p.2 ∈ Icc 1 (Ucut n) ∧ p.1 ∈ Ioc (Ucut n) n ∧ p.2 * p.1 ≤ min cap (bigStep n) := by
  rw [shortAtoms, Finset.mem_filter] at hp
  have hprod := Finset.mem_product.mp hp.1
  exact ⟨hprod.2, hprod.1, hp.2⟩

theorem norm_shortWeight_le (p : ℕ × ℕ) :
    ‖shortWeight p‖ ≤ ArithmeticFunction.vonMangoldt p.1 := by
  have h2 : ‖((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ)‖
      = ArithmeticFunction.vonMangoldt p.1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have h1 : ‖(-(muReal p.2 : ℂ))‖ ≤ 1 := norm_muReal_le_one p.2
  refine (norm_mul_le _ _).trans ?_
  rw [h2]
  calc ‖(-(muReal p.2 : ℂ))‖ * ArithmeticFunction.vonMangoldt p.1
      ≤ 1 * ArithmeticFunction.vonMangoldt p.1 :=
        mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt p.1 := by rw [one_mul]

/-- The total weight of short-step atoms with a fixed step `u` is at most `log u`:
the fibre injects into the divisors of `u`, and `∑_{e | u} Λ e = log u`. -/
theorem fibreWeight_le (n lo hi cap : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖)
      ≤ Real.log u := by
  classical
  set F := (shortAtoms n lo hi cap).filter (fun p => shortStep p = u) with hFdef
  have hInF : ∀ p ∈ F, p ∈ shortAtoms n lo hi cap ∧ p.1 * p.2 = u := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact ⟨h.1, h.2⟩
  have hdpos : ∀ p ∈ F, 0 < p.2 := by
    intro p hp
    have h1 := (mem_shortAtoms (hInF p hp).1).1
    have h2 := Finset.mem_Icc.mp h1
    omega
  have hp1pos : ∀ p ∈ F, 0 < p.1 := by
    intro p hp
    have h1 := (mem_shortAtoms (hInF p hp).1).2.1
    have h2 := Finset.mem_Ioc.mp h1 |>.1
    omega
  have h1 : (∑ p ∈ F, ‖shortWeight p‖)
      ≤ (∑ p ∈ F, ArithmeticFunction.vonMangoldt p.1) :=
    sum_le_sum fun p hp => norm_shortWeight_le p
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑F := by
    intro p hp q hq hEq
    have hEq1 : p.1 = q.1 := hEq
    have hq1 : 0 < q.1 := hp1pos q hq
    have hEq3 : p.2 = q.2 := by
      have hpu : q.1 * p.2 = u := by rw [← hEq1]; exact (hInF p hp).2
      have h4 : q.1 * p.2 = q.1 * q.2 := by rw [hpu, (hInF q hq).2]
      exact Nat.mul_left_cancel hq1 h4
    exact Prod.ext hEq1 hEq3
  have h2 : (∑ p ∈ F, ArithmeticFunction.vonMangoldt p.1)
      = (∑ d ∈ F.image (fun p : ℕ × ℕ => p.1), ArithmeticFunction.vonMangoldt d) := by
    rw [Finset.sum_image]
    intro p hp q hq hEq
    exact hinj (by rw [hFdef] at hp; exact hp) (by rw [hFdef] at hq; exact hq) hEq
  have h3 : (∑ d ∈ F.image (fun p : ℕ × ℕ => p.1), ArithmeticFunction.vonMangoldt d)
      ≤ (∑ d ∈ Nat.divisors u, ArithmeticFunction.vonMangoldt d) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hpu : p.1 * p.2 = u := (hInF p hp).2
    have hunz : u ≠ 0 := by omega
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hpu.symm⟩, hunz⟩
  calc ∑ p ∈ F, ‖shortWeight p‖
      ≤ ∑ p ∈ F, ArithmeticFunction.vonMangoldt p.1 := h1
    _ = ∑ d ∈ F.image (fun p : ℕ × ℕ => p.1), ArithmeticFunction.vonMangoldt d := h2
    _ ≤ ∑ d ∈ Nat.divisors u, ArithmeticFunction.vonMangoldt d := h3
    _ = Real.log u := ArithmeticFunction.vonMangoldt_sum

end Fibre

/-! ### Splitting the atom sum into outside and near parts -/

section Split

open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale

/-- Outside part of one atom's deep-arc integral. -/
def outsideIntegral (n lo hi cap : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x *
      offWave (radius (bigStep n)) (shortStep p) (shortLow lo p) (shortHigh n hi p) x) t

/-- The outside part of the atom sum. -/
def outsideSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, shortWeight p * outsideIntegral n lo hi cap p

/-- Near-window part of one atom's deep-arc integral. -/
def nearIntegral (n lo hi cap : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q),
    ∑ m ∈ range (n + 1), (bandTwo n m) * ramanujan q ((m : ℤ) - n) *
      ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
        phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
          wave (shortStep p) (shortLow lo p) (shortHigh n hi p) t

/-- The near part of the atom sum. -/
def nearSum (n lo hi cap : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, shortWeight p * nearIntegral n lo hi cap p

/-- Per atom, the deep-arc integral splits into the outside part and the near part. -/
theorem atomIntegral_split (n lo hi cap : ℕ) (p : ℕ × ℕ)
    (hn : 0 < n) (hB : B2cut n ≤ bigStep n)
    (hwidth : 4 * Hcut n * bigStep n ≤ n)
    (hcover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    (hp : p ∈ shortAtoms n lo hi cap) :
    atomIntegral n lo hi cap p = outsideIntegral n lo hi cap p + nearIntegral n lo hi cap p := by
  classical
  have atoms := mem_shortAtoms hp
  have hstep : 0 < shortStep p := by
    have h1 := Finset.mem_Ioc.mp atoms.2.1
    have h2 := Finset.mem_Icc.mp atoms.1
    have hp1 : 0 < p.1 := by omega
    have hp2 : 0 < p.2 := by omega
    exact Nat.mul_pos hp1 hp2
  have hg : shortStep p ≤ bigStep n := by
    have hcap := atoms.2.2
    have hcomm : p.1 * p.2 ≤ min cap (bigStep n) := by rw [Nat.mul_comm]; exact hcap
    exact le_trans hcomm (min_le_right _ _)
  have hR : 1 ≤ cutoffR n ∧ cutoffR n ≤ B2cut n := by
    have h := cutoffs_ordered n hn
    exact ⟨h.1, h.2.1⟩
  have hMpos : 0 < bigStep n := bigStep_pos n (by omega)
  have h := split_shifted_wave n (bigStep n) (B2cut n) (Hcut n) (cutoffR n) (shortStep p)
    (shortLow lo p) (shortHigh n hi p) (bandTwo n) hn hstep hg hB hwidth hR.1 hR.2 hcover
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

/-! ### Outside bound for the atom sum -/

section Outside

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4OffWaveMoment DyadicMixedB4YoungIntegral

/-- The combined off-wave polynomial of all short-step atoms. -/
def outsidePolynomial (n lo hi cap : ℕ) (t : ℝ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap,
  shortWeight p * offWave (radius (bigStep n)) (shortStep p) (shortLow lo p) (shortHigh n hi p) t

/-- The outside part as a single integral against the shifted band-2 polynomial. -/
def outsidePairIntegral (n lo hi cap : ℕ) : ℂ := ∫ t in (0:ℝ)..1,
  ((wide n (B2cut n) (Hcut n))ᶜ).indicator
    (fun x => shiftedPolynomial n (bandTwo n) x * outsidePolynomial n lo hi cap x) t

theorem outsideSum_eq (n lo hi cap : ℕ) :
    outsideSum n lo hi cap = outsidePairIntegral n lo hi cap := by
  classical
  have FContinuous : Continuous (shiftedPolynomial n (bandTwo n)) := shiftedPolynomial_continuous n _
  have WContinuous (p : ℕ × ℕ) :
      Continuous (wave (shortStep p) (shortLow lo p) (shortHigh n hi p)) := wave_continuous _ _ _
  have sMeasurable : MeasurableSet ((wide n (B2cut n) (Hcut n))ᶜ) :=
    (wide_measurable n (B2cut n) (Hcut n)).compl
  have hoint (p : ℕ × ℕ) : IntervalIntegrable (((wide n (B2cut n) (Hcut n))ᶜ).indicator
      (fun t => shiftedPolynomial n (bandTwo n) t * offWave (radius (bigStep n)) (shortStep p)
        (shortLow lo p) (shortHigh n hi p) t)) volume 0 1 := by
    let grid := gridNear (radius (bigStep n)) (shortStep p)
    have equivalent : ((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun t => shiftedPolynomial n (bandTwo n) t * offWave (radius (bigStep n)) (shortStep p)
          (shortLow lo p) (shortHigh n hi p) t) =
        (((wide n (B2cut n) (Hcut n))ᶜ) ∩ gridᶜ).indicator
          (fun t => shiftedPolynomial n (bandTwo n) t * wave (shortStep p) (shortLow lo p)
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
      ∑ p ∈ shortAtoms n lo hi cap, shortWeight p * (((wide n (B2cut n) (Hcut n))ᶜ).indicator
        (fun x => shiftedPolynomial n (bandTwo n) x * offWave (radius (bigStep n)) (shortStep p)
          (shortLow lo p) (shortHigh n hi p) x) t) := by
    by_cases membership : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem membership, outsidePolynomial, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [membership]
  unfold outsideSum outsidePairIntegral
  simp only [pointwise]
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (hoint p).const_mul (shortWeight p))]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

/-- The outside part is negligible: Young's inequality plus Parseval for the band-2
polynomial (in mean square) plus the weighted off-wave mass bound for the atom combination. -/
theorem norm_outsideSum_le (n lo hi cap : ℕ) (nPositive : 0 < n) {S F W : ℝ} (SPositive : 0 < S)
    (WNonnegative : 0 ≤ W)
    (fBound : (∑ m ∈ range (n + 1), ‖bandTwo n m‖ ^ 2) ≤ F)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W) :
    ‖outsideSum n lo hi cap‖ ≤ (1 / 2) * (S * F +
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
      (shortLow lo) (shortHigh n hi) shortWeight
  have Fbound : (∫ t in (0 : ℝ)..1, ‖shiftedPolynomial n (bandTwo n) t‖ ^ 2) ≤ F := by
    rw [shiftedPolynomial_parseval]
    exact fBound
  have gRange : ∀ p ∈ shortAtoms n lo hi cap, 0 < shortStep p ∧ shortStep p ≤ bigStep n := by
    intro p member
    have atoms := mem_shortAtoms member
    have h1 := Finset.mem_Ioc.mp atoms.2.1
    have h2 := Finset.mem_Icc.mp atoms.1
    have hp1 : 0 < p.1 := by omega
    have hp2 : 0 < p.2 := by omega
    have hstep : 0 < shortStep p := Nat.mul_pos hp1 hp2
    have hcomm : p.1 * p.2 ≤ min cap (bigStep n) := by rw [Nat.mul_comm]; exact atoms.2.2
    exact ⟨hstep, le_trans hcomm (min_le_right _ _)⟩
  have rRange : ∀ p ∈ shortAtoms n lo hi cap, shortHigh n hi p ≤ n / shortStep p := fun _ _ =>
    min_le_left _ _
  have Gbound := offWave_mass_le_weighted (shortAtoms n lo hi cap) n (bigStep n)
    (radius (bigStep n)) W MPositive MBound bPositive WNonnegative shortStep (shortLow lo)
    (shortHigh n hi) shortWeight gRange rRange wBound
  have productBound := norm_indicator_product_le SPositive
    (wide_measurable n (B2cut n) (Hcut n)).compl FContinuous.measurable GMeasurable Fint Gint
  refine productBound.trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left Fbound SPositive.le)
      (mul_le_mul_of_nonneg_left Gbound (inv_nonneg.mpr SPositive.le))) (by norm_num)

end Outside

/-! ### Near part, stage 1: smoothing the window integral -/

section NearSmooth

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4OffWaveMoment DyadicMixedB4YoungIntegral DyadicMixedB4KernelControl
open DyadicMixedB4NearReplacement

theorem shortStep_range {n lo hi cap : ℕ} {p : ℕ × ℕ} (member : p ∈ shortAtoms n lo hi cap) :
    0 < shortStep p ∧ shortStep p ≤ bigStep n := by
  have atoms := mem_shortAtoms member
  have h1 := Finset.mem_Ioc.mp atoms.2.1
  have h2 := Finset.mem_Icc.mp atoms.1
  have hp1 : 0 < p.1 := by omega
  have hp2 : 0 < p.2 := by omega
  have hn : 0 < n := lt_of_lt_of_le hp1 h1.2
  have hcap : p.1 * p.2 ≤ min cap (bigStep n) := by rw [Nat.mul_comm]; exact atoms.2.2
  exact ⟨Nat.mul_pos hp1 hp2, le_trans hcap (min_le_right _ _)⟩

theorem sum_shortWeight_le (n lo hi cap : ℕ) {W : ℝ}
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W) :
    (∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖) ≤ (bigStep n : ℝ) * W := by
  have mapsInto (p : ℕ × ℕ) (member : p ∈ shortAtoms n lo hi cap) :
      shortStep p ∈ Icc 1 (bigStep n) := by
    have r := shortStep_range member
    exact mem_Icc.mpr ⟨by have := r.1; omega, r.2⟩
  calc
    _ = ∑ u ∈ Icc 1 (bigStep n),
        ∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖ :=
      (sum_fiberwise_of_maps_to mapsInto _).symm
    _ ≤ ∑ _ ∈ Icc 1 (bigStep n), W := sum_le_sum wBound
    _ = _ := by simp [nsmul_eq_mul]

/-- One atom's near-window term for a single conductor `q` (integral form). -/
def nearAtom (n lo hi cap : ℕ) (p : ℕ × ℕ) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), bandTwo n m * ramanujan q ((m : ℤ) - n) *
    ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
      phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
        wave (shortStep p) (shortLow lo p) (shortHigh n hi p) t

/-- The smooth-kernel factor of one atom at conductor `q`: Ramanujan sum times window kernel. -/
def smoothKernelFactor (n lo hi cap : ℕ) (p : ℕ × ℕ) (q m : ℕ) : ℂ :=
  ramanujan q ((m : ℤ) - n) *
    (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p)
      (shortHigh n hi p) ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ)) : ℂ)

/-- One atom's near-window term for a single conductor `q` (smoothed kernel form). -/
def smoothedNearAtom (n lo hi cap : ℕ) (p : ℕ × ℕ) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), bandTwo n m * smoothKernelFactor n lo hi cap p q m

/-- The near sum with every window integral replaced by the smooth kernel. -/
def smoothedNearSum (n lo hi cap : ℕ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap, shortWeight p *
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), smoothedNearAtom n lo hi cap p q

theorem nearIntegral_eq_sum_nearAtom (n lo hi cap : ℕ) (p : ℕ × ℕ) :
    nearIntegral n lo hi cap p =
      ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), nearAtom n lo hi cap p q := rfl

theorem norm_nearSum_replacement_le (n lo hi cap : ℕ) (nPositive : 0 < n) {A T W : ℝ}
    (ANonnegative : 0 ≤ A) (TNonnegative : 0 ≤ T)
    (aBound : ∀ m ∈ range (n + 1), ‖bandTwo n m‖ ≤ A)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W) :
    ‖nearSum n lo hi cap - smoothedNearSum n lo hi cap‖ ≤
      (A * (2 * Real.pi * (2 * radius (bigStep n))) * T ^ 2 * (2 * (n : ℝ))) *
        ((bigStep n : ℝ) * W) := by
  let radiusError := 2 * Real.pi * (2 * radius (bigStep n))
  let C := A * radiusError * T * (2 * (n : ℝ))
  let moduli (p : ℕ × ℕ) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  have radiusNonnegative : 0 ≤ radiusError := by
    unfold radiusError
    exact mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (DyadicMixedB4WindowKernel.radius_nonnegative _))
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cuts := cutoffs_ordered n nPositive
  have MPositive : 0 < bigStep n := bigStep_pos n nPositive
  have oneLeM : 1 ≤ bigStep n := by have := MPositive; omega
  have individual (p : ℕ × ℕ) (pMember : p ∈ shortAtoms n lo hi cap) (q : ℕ) (qMember : q ∈ moduli p) :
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
      (shortStep p) (shortLow lo p) (shortHigh n hi p) (bandTwo n) qLower gPositive radiusBound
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
  have inner (p : ℕ × ℕ) (pMember : p ∈ shortAtoms n lo hi cap) :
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
    _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖ * (T * C) := by
      refine sum_le_sum fun p membership => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner p membership) (norm_nonneg _)
    _ = (∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖) * (T * C) := (sum_mul _ _ _).symm
    _ ≤ ((bigStep n : ℝ) * W) * (T * C) :=
      mul_le_mul_of_nonneg_right (sum_shortWeight_le n lo hi cap wBound)
        (mul_nonneg TNonnegative CNonnegative)
    _ = _ := by unfold C radiusError; ring

end NearSmooth

/-! ### Near part, stage 2: replacing the Ramanujan sums by primitive conductors -/

section NearPrimitive

open MeasureTheory DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition DyadicMixedB4Scale DyadicMixedB4LowBand
open DyadicMixedB4KernelControl DyadicMixedB4NearReplacement DyadicMixedB4PrimitiveAt

theorem b2cut_le (n : ℕ) (nPositive : 0 < n) : B2cut n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast nPositive) (by norm_num))

/-- One atom's near-window term with each Ramanujan sum replaced by its primitive
Dirichlet approximation. -/
def primitiveNearAtom (n lo hi cap : ℕ) (p : ℕ × ℕ) (q : ℕ) : ℂ :=
  ∑ a ∈ Ioc (B1cut n) (B2cut n), (lowMoebiusWeight (Ucut n) a : ℂ) *
    ∑ b ∈ Ioc (Ucut n) (n / a), (ArithmeticFunction.vonMangoldt b : ℂ) *
      (primitiveAt q n a b *
        (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p)
          (shortHigh n hi p) ((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ) : ℂ))

/-- The near sum with every Ramanujan sum replaced by its primitive approximation. -/
def primitiveNearSum (n lo hi cap : ℕ) : ℂ := ∑ p ∈ shortAtoms n lo hi cap, shortWeight p *
  ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q), primitiveNearAtom n lo hi cap p q

theorem smoothedNearAtom_hyperbola (n lo hi cap : ℕ) (p : ℕ × ℕ) (q : ℕ) (nPositive : 0 < n) :
    smoothedNearAtom n lo hi cap p q =
      ∑ a ∈ Ioc (B1cut n) (B2cut n), (lowMoebiusWeight (Ucut n) a : ℂ) *
        ∑ b ∈ Ioc (Ucut n) (n / a), (ArithmeticFunction.vonMangoldt b : ℂ) *
          smoothKernelFactor n lo hi cap p q (a * b) := by
  have Bbound : B2cut n ≤ n := b2cut_le n nPositive
  exact low_band_hyperbola n (Ucut n) (B1cut n) (B2cut n) Bbound
    (smoothKernelFactor n lo hi cap p q)

theorem norm_smoothedNearAtom_sub_primitive_le (n lo hi cap : ℕ) (p : ℕ × ℕ) (q : ℕ)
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
    (shortStep p) (shortLow lo p) (shortHigh n hi p) (((((a * b : ℕ) : ℤ) - (n : ℤ)) : ℝ)) : ℂ)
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
    _ ≤ ∑ _ ∈ Ioc (B1cut n) (B2cut n), T * E := by
      refine sum_le_sum fun a member => ?_
      have within := (mem_Ioc.mp member).2.trans lowBound
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((abs_lowMoebiusWeight_le (Ucut n) a).trans (tBound a within))
        (by simpa only [Int.cast_sub, sub_mul, K] using boundAt a) (norm_nonneg _) TNonnegative
    _ ≤ ∑ _ ∈ Icc 1 (B2cut n), T * E := by
      refine sum_le_sum_of_subset_of_nonneg (fun a member => ?_)
        (fun _ _ _ => mul_nonneg TNonnegative ENonnegative)
      obtain ⟨lower, upper⟩ := mem_Ioc.mp member
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper⟩
    _ = _ := by unfold E V; rw [sum_const, nsmul_eq_mul]; simp; ring

theorem norm_smoothedNearSum_sub_primitive_le (n lo hi cap : ℕ) (nPositive : 0 < n) {T W : ℝ}
    (TNonnegative : 0 ≤ T) (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W) :
    ‖smoothedNearSum n lo hi cap - primitiveNearSum n lo hi cap‖ ≤
      (16 * (B2cut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
        ((bigStep n : ℝ) * W) := by
  let C : ℝ := 16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n
  let moduli (p : ℕ × ℕ) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  have CNonnegative : 0 ≤ C := by unfold C; positivity
  have cutoffs := cutoffs_ordered n nPositive
  have inner (p : ℕ × ℕ) (membership : p ∈ shortAtoms n lo hi cap) :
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
    _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖ * (C * T) := by
      refine sum_le_sum fun p member => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inner p member) (norm_nonneg _)
    _ = (∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖) * (C * T) := (sum_mul _ _ _).symm
    _ ≤ ((bigStep n : ℝ) * W) * (C * T) :=
      mul_le_mul_of_nonneg_right (sum_shortWeight_le n lo hi cap wBound)
        (mul_nonneg CNonnegative TNonnegative)
    _ = _ := by unfold C; ring

end NearPrimitive

/-! ### Arithmetic lemmas: mean values of the divisor function, totient ratio, gcd sums -/

section Arithmetic

open scoped Pointwise

/-- The divisor function is submultiplicative. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem divisors_eq_filter_Icc {m x : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ x) :
    m.divisors = (Icc 1 x).filter (fun d => d ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

theorem log_natCast_mono {k x : ℕ} (h : k ≤ x) : Real.log (k : ℝ) ≤ Real.log (x : ℝ) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simpa using Real.log_natCast_nonneg x
  · exact Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast h)

/-- Reindexing a sum over the multiples of `D` in `[1, L]`. -/
theorem sum_multiples_div {α : Type*} [AddCommMonoid α] (D L : ℕ) (DPositive : 0 < D) (F : ℕ → α) :
    (∑ u ∈ (Icc 1 L).filter (fun u => D ∣ u), F (u / D)) = ∑ k ∈ Icc 1 (L / D), F k := by
  symm
  apply sum_bij (fun k _ => D * k)
  · intro k member
    obtain ⟨lower, upper⟩ := mem_Icc.mp member
    have productUpper : k * D ≤ L := (Nat.le_div_iff_mul_le DPositive).mp upper
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos DPositive lower, by simpa [mul_comm] using productUpper⟩,
      dvd_mul_right D k⟩
  · intro k _ k' _ same
    exact Nat.eq_of_mul_eq_mul_left DPositive same
  · intro u member
    obtain ⟨inIcc, k, identity⟩ := mem_filter.mp member
    obtain ⟨lower, upper⟩ := mem_Icc.mp inIcc
    have productLower : 0 < D * k := identity ▸ lower
    have productUpper : k * D ≤ L := by simpa [identity, Nat.mul_comm] using upper
    exact ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left productLower,
      (Nat.le_div_iff_mul_le DPositive).mpr productUpper⟩, identity.symm⟩
  · intro k _
    rw [Nat.mul_div_cancel_left k DPositive]

/-- First moment of the divisor function. -/
theorem sum_card_divisors_le (x : ℕ) :
    (∑ m ∈ Icc 1 x, (m.divisors.card : ℝ)) ≤ (x : ℝ) * (1 + Real.log x) := by
  have key : ∀ m ∈ Icc 1 x,
      (m.divisors.card : ℝ) = ∑ d ∈ Icc 1 x, if d ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, divisors_eq_filter_Icc h1 h2]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  calc (∑ d ∈ Icc 1 x, ∑ m ∈ Icc 1 x, if d ∣ m then (1 : ℝ) else 0)
      ≤ ∑ d ∈ Icc 1 x, (x : ℝ) * (d : ℝ)⁻¹ := by
        refine sum_le_sum fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : ((Icc 1 x).filter (fun m => d ∣ m)).card = x / d := by
          have h := Nat.Ioc_filter_dvd_card_eq_div x d
          rwa [show Ioc 0 x = Icc 1 x from by ext m; simp only [mem_Ioc, mem_Icc]; omega] at h
        rw [hc, ← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = (x : ℝ) * ∑ d ∈ Icc 1 x, (d : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ (x : ℝ) * (1 + Real.log x) :=
        mul_le_mul_of_nonneg_left (DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le x) (Nat.cast_nonneg _)

/-- The weighted first moment `∑ τ(d)/d`. -/
theorem sum_card_divisors_div_le (x : ℕ) :
    (∑ d ∈ Icc 1 x, (d.divisors.card : ℝ) * (d : ℝ)⁻¹) ≤ (1 + Real.log x) ^ 2 := by
  have logNonneg : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have key : ∀ d ∈ Icc 1 x, (d.divisors.card : ℝ) * (d : ℝ)⁻¹ =
      ∑ u ∈ Icc 1 x, if u ∣ d then (d : ℝ)⁻¹ else 0 := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, divisors_eq_filter_Icc h1 h2]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  calc (∑ u ∈ Icc 1 x, ∑ d ∈ Icc 1 x, if u ∣ d then (d : ℝ)⁻¹ else 0)
      ≤ ∑ u ∈ Icc 1 x, (u : ℝ)⁻¹ * (1 + Real.log x) := by
        refine sum_le_sum fun u hu => ?_
        have upos : 0 < u := (mem_Icc.mp hu).1
        rw [← Finset.sum_filter, DyadicMixedB4GcdHarmonic.sum_inverse_multiples u x upos]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le (x / u)).trans ?_
        exact add_le_add_right (log_natCast_mono (Nat.div_le_self x u)) 1
    _ = (∑ u ∈ Icc 1 x, (u : ℝ)⁻¹) * (1 + Real.log x) := by rw [sum_mul]
    _ ≤ (1 + Real.log x) * (1 + Real.log x) :=
        mul_le_mul_of_nonneg_right (DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le x) (by linarith)
    _ = _ := by ring

/-- Second moment of the divisor function: `∑_{m ≤ x} τ(m)^2 ≤ x (1 + log x)^3`. -/
theorem sum_card_divisors_sq_le (x : ℕ) :
    (∑ m ∈ Icc 1 x, (m.divisors.card : ℝ) ^ 2) ≤ (x : ℝ) * (1 + Real.log x) ^ 3 := by
  have logNonneg : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have pointwise : ∀ m ∈ Icc 1 x, (m.divisors.card : ℝ) ^ 2 ≤
      ∑ d ∈ Icc 1 x, if d ∣ m then (d.divisors.card : ℝ) * ((m / d).divisors.card : ℝ) else 0 := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    rw [← Finset.sum_filter, ← divisors_eq_filter_Icc h1 h2]
    calc (m.divisors.card : ℝ) ^ 2 = ∑ _d ∈ m.divisors, (m.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ m.divisors, (d.divisors.card : ℝ) * ((m / d).divisors.card : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
          have hprod : d * (m / d) = m := Nat.mul_div_cancel' hdm
          have hle := card_divisors_mul_le d (m / d)
          rw [hprod] at hle
          exact_mod_cast hle
  calc (∑ m ∈ Icc 1 x, (m.divisors.card : ℝ) ^ 2)
      ≤ ∑ m ∈ Icc 1 x, ∑ d ∈ Icc 1 x,
          if d ∣ m then (d.divisors.card : ℝ) * ((m / d).divisors.card : ℝ) else 0 :=
        sum_le_sum pointwise
    _ = ∑ d ∈ Icc 1 x, (d.divisors.card : ℝ) * ∑ k ∈ Icc 1 (x / d), (k.divisors.card : ℝ) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun d hd => ?_
        have dpos : 0 < d := (mem_Icc.mp hd).1
        rw [← Finset.sum_filter, ← Finset.mul_sum,
          sum_multiples_div d x dpos (fun k => (k.divisors.card : ℝ))]
    _ ≤ ∑ d ∈ Icc 1 x, (d.divisors.card : ℝ) * ((x : ℝ) * (d : ℝ)⁻¹ * (1 + Real.log x)) := by
        refine sum_le_sum fun d hd => ?_
        have dpos : 0 < d := (mem_Icc.mp hd).1
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (sum_card_divisors_le (x / d)).trans ?_
        have h1 : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) * (d : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]; exact Nat.cast_div_le
        have h2 : 1 + Real.log ((x / d : ℕ) : ℝ) ≤ 1 + Real.log (x : ℝ) :=
          (add_le_add_right (log_natCast_mono (Nat.div_le_self x d)) 1)
        have h3 : 0 ≤ 1 + Real.log ((x / d : ℕ) : ℝ) :=
          (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
        exact mul_le_mul h1 h2 h3 (by positivity)
    _ = ((x : ℝ) * (1 + Real.log x)) * ∑ d ∈ Icc 1 x, (d.divisors.card : ℝ) * (d : ℝ)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by ring
    _ ≤ ((x : ℝ) * (1 + Real.log x)) * (1 + Real.log x) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_div_le x) (by positivity)
    _ = _ := by ring

/-- The divisor function is at most twice the square root. -/
theorem card_divisors_le_two_sqrt (g : ℕ) : (g.divisors.card : ℝ) ≤ 2 * Real.sqrt g := by
  classical
  let small := g.divisors.filter (fun d => d * d ≤ g)
  have cover : g.divisors ⊆ small ∪ small.image (fun d => g / d) := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have gne : g ≠ 0 := Nat.ne_zero_of_mem_divisors hd
    by_cases hsmall : d * d ≤ g
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hsmall⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨g / d, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdg, gne⟩
      · have hprod : d * (g / d) = g := Nat.mul_div_cancel' hdg
        have hlt : g / d < d := by
          by_contra hcon
          have : d * d ≤ d * (g / d) := Nat.mul_le_mul_left d (not_lt.mp hcon)
          omega
        calc g / d * (g / d) ≤ d * (g / d) := Nat.mul_le_mul_right _ hlt.le
          _ = g := hprod
      · exact Nat.div_div_self hdg gne
  have smallCard : small.card ≤ Nat.sqrt g := by
    have sub : small ⊆ Icc 1 (Nat.sqrt g) := by
      intro d hd
      obtain ⟨hdiv, hsq⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, Nat.le_sqrt.mpr hsq⟩
    simpa using card_le_card sub
  have total : g.divisors.card ≤ 2 * Nat.sqrt g := by
    calc g.divisors.card ≤ (small ∪ small.image (fun d => g / d)).card := card_le_card cover
      _ ≤ small.card + (small.image (fun d => g / d)).card := card_union_le _ _
      _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
      _ ≤ 2 * Nat.sqrt g := by omega
  calc (g.divisors.card : ℝ) ≤ ((2 * Nat.sqrt g : ℕ) : ℝ) := by exact_mod_cast total
    _ = 2 * (Nat.sqrt g : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt g := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

/-- A product of `k` distinct integers, all at least two, is at most `k + 1` times the product of
their predecessors. -/
theorem prod_le_card_succ_mul_prod_pred (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, p) ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hmax ih =>
    have hm : m ∉ S := fun hmem => lt_irrefl m (hmax m hmem)
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
    have hm2 : 2 ≤ m := hS m (mem_insert_self m S)
    have ih' := ih hS'
    have cardBound : S.card + 2 ≤ m := by
      have sub : S ⊆ Ico 2 m := fun p hp => mem_Ico.mpr ⟨hS' p hp, hmax p hp⟩
      have hcard := card_le_card sub
      rw [Nat.card_Ico] at hcard
      omega
    rw [prod_insert hm, prod_insert hm, card_insert_of_notMem hm]
    have key : m * (S.card + 1) ≤ (S.card + 1 + 1) * (m - 1) := by
      obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
      have hc : S.card + 1 ≤ c := by omega
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc m * ∏ p ∈ S, p ≤ m * ((S.card + 1) * ∏ p ∈ S, (p - 1)) := Nat.mul_le_mul_left m ih'
      _ = (m * (S.card + 1)) * ∏ p ∈ S, (p - 1) := by ring
      _ ≤ ((S.card + 1 + 1) * (m - 1)) * ∏ p ∈ S, (p - 1) := Nat.mul_le_mul_right _ key
      _ = (S.card + 1 + 1) * ((m - 1) * ∏ p ∈ S, (p - 1)) := by ring

/-- `r / φ(r) ≤ 1 + log₂ r`. -/
theorem le_totient_mul_log (r : ℕ) (rPositive : 0 < r) :
    r ≤ r.totient * (Nat.log 2 r + 1) := by
  have identity := Nat.totient_mul_prod_primeFactors r
  have twoLe : ∀ p ∈ r.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have step := prod_le_card_succ_mul_prod_pred r.primeFactors twoLe
  have predPos : 0 < ∏ p ∈ r.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := twoLe p hp; omega
  have cardLog : r.primeFactors.card ≤ Nat.log 2 r := by
    have hpow : 2 ^ r.primeFactors.card ≤ ∏ p ∈ r.primeFactors, p :=
      Finset.pow_card_le_prod r.primeFactors (fun p => p) 2 twoLe
    have hle : (∏ p ∈ r.primeFactors, p) ≤ r :=
      Nat.le_of_dvd rPositive (Nat.prod_primeFactors_dvd r)
    exact (Nat.le_log_iff_pow_le (by norm_num) rPositive.ne').mpr (hpow.trans hle)
  have chain : r * ∏ p ∈ r.primeFactors, (p - 1) ≤
      (r.totient * (Nat.log 2 r + 1)) * ∏ p ∈ r.primeFactors, (p - 1) := by
    calc r * ∏ p ∈ r.primeFactors, (p - 1) = r.totient * ∏ p ∈ r.primeFactors, p := identity.symm
      _ ≤ r.totient * ((r.primeFactors.card + 1) * ∏ p ∈ r.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ step
      _ ≤ r.totient * ((Nat.log 2 r + 1) * ∏ p ∈ r.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right chain predPos

/-- The double sum of `gcd / lcm^2` over an arbitrary set of `f` is logarithmic. -/
theorem gcd_lcm_sum_le (F : Finset ℕ) (N G : ℕ) (hF : F ⊆ Icc 1 N) :
    (∑ f ∈ F, ∑ g ∈ Icc 1 G, (g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2) ≤
      4 * (1 + Real.log G) := by
  classical
  let a (k g : ℕ) : ℝ := if k ∣ g then 1 / (g : ℝ) ^ 2 else 0
  have aNonneg (k g : ℕ) : 0 ≤ a k g := by
    unfold a; split_ifs <;> positivity
  have pointwise : ∀ f ∈ F, ∀ g ∈ Icc 1 G,
      (g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2 ≤ ∑ k ∈ Icc 1 G, (k : ℝ) ^ 3 * a k g * a k f := by
    intro f hf g hg
    have fpos : 0 < f := (mem_Icc.mp (hF hf)).1
    obtain ⟨gpos, gle⟩ := mem_Icc.mp hg
    have hpos : 0 < g.gcd f := Nat.gcd_pos_of_pos_left f gpos
    have hmem : g.gcd f ∈ Icc 1 G := mem_Icc.mpr ⟨hpos, (Nat.gcd_le_left f gpos).trans gle⟩
    have identity : ((g.gcd f : ℕ) : ℝ) * ((g.lcm f : ℕ) : ℝ) = (g : ℝ) * (f : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm g f
    have hreal : (0 : ℝ) < (g.gcd f : ℕ) := by exact_mod_cast hpos
    have greal : (0 : ℝ) < g := by exact_mod_cast gpos
    have freal : (0 : ℝ) < f := by exact_mod_cast fpos
    have lcmEq : ((g.lcm f : ℕ) : ℝ) = (g : ℝ) * (f : ℝ) / (g.gcd f : ℕ) := by
      rw [eq_div_iff hreal.ne', mul_comm]; exact identity
    have term : (g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2 =
        ((g.gcd f : ℕ) : ℝ) ^ 3 * a (g.gcd f) g * a (g.gcd f) f := by
      unfold a
      rw [if_pos (Nat.gcd_dvd_left g f), if_pos (Nat.gcd_dvd_right g f), lcmEq]
      field_simp
    rw [term]
    exact Finset.single_le_sum (f := fun k : ℕ => ((k : ℕ) : ℝ) ^ 3 * a k g * a k f)
      (fun k _ => mul_nonneg (mul_nonneg (by positivity) (aNonneg k g)) (aNonneg k f)) hmem
  have inner (k : ℕ) (kpos : 0 < k) (L : ℕ) : (∑ g ∈ Icc 1 L, a k g) ≤ 2 / (k : ℝ) ^ 2 := by
    have h := DyadicMixedB4ModulusTail.inverse_square_multiples_tail k 0 L kpos
    simp only [zero_add, Nat.zero_max] at h
    unfold a
    rw [← Finset.sum_filter]
    refine h.trans (le_of_eq ?_)
    ring
  have innerF (k : ℕ) (kpos : 0 < k) : (∑ f ∈ F, a k f) ≤ 2 / (k : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hF (fun f _ _ => aNonneg k f)).trans (inner k kpos N)
  calc (∑ f ∈ F, ∑ g ∈ Icc 1 G, (g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2)
      ≤ ∑ f ∈ F, ∑ g ∈ Icc 1 G, ∑ k ∈ Icc 1 G, (k : ℝ) ^ 3 * a k g * a k f :=
        sum_le_sum fun f hf => sum_le_sum fun g hg => pointwise f hf g hg
    _ = ∑ f ∈ F, ∑ k ∈ Icc 1 G, ∑ g ∈ Icc 1 G, (k : ℝ) ^ 3 * a k g * a k f :=
        sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ k ∈ Icc 1 G, ∑ f ∈ F, ∑ g ∈ Icc 1 G, (k : ℝ) ^ 3 * a k g * a k f := Finset.sum_comm
    _ = ∑ k ∈ Icc 1 G, (k : ℝ) ^ 3 * (∑ g ∈ Icc 1 G, a k g) * (∑ f ∈ F, a k f) := by
        refine sum_congr rfl fun k _ => ?_
        have swap : (∑ f ∈ F, ∑ g ∈ Icc 1 G, (k : ℝ) ^ 3 * a k g * a k f) =
            ∑ g ∈ Icc 1 G, ∑ f ∈ F, (k : ℝ) ^ 3 * a k g * a k f := Finset.sum_comm
        rw [swap, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun f _ => by ring
    _ ≤ ∑ k ∈ Icc 1 G, 4 * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk => ?_
        have kpos : 0 < k := (mem_Icc.mp hk).1
        have kreal : (0 : ℝ) < k := by exact_mod_cast kpos
        have h1 := inner k kpos G
        have h2 := innerF k kpos
        have n1 : 0 ≤ ∑ g ∈ Icc 1 G, a k g := sum_nonneg fun g _ => aNonneg k g
        have n2 : 0 ≤ ∑ f ∈ F, a k f := sum_nonneg fun f _ => aNonneg k f
        calc (k : ℝ) ^ 3 * (∑ g ∈ Icc 1 G, a k g) * (∑ f ∈ F, a k f)
            ≤ (k : ℝ) ^ 3 * (2 / (k : ℝ) ^ 2) * (2 / (k : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 n2 (by positivity)
          _ = 4 * (k : ℝ)⁻¹ := by field_simp; ring
    _ = 4 * ∑ k ∈ Icc 1 G, (k : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ 4 * (1 + Real.log G) :=
        mul_le_mul_of_nonneg_left (DyadicMixedB4GcdHarmonic.sum_inverse_Icc_le G) (by norm_num)

end Arithmetic

section ArithmeticFibre

/-- Second moment of the divisor function over the multiples of `g`. -/
theorem sum_sq_card_divisors_multiples_le (g L : ℕ) (gPositive : 0 < g) :
    (∑ a ∈ (Icc 1 L).filter (fun a => g ∣ a), (a.divisors.card : ℝ) ^ 2) ≤
      (g.divisors.card : ℝ) ^ 2 *
        (((L / g : ℕ) : ℝ) * (1 + Real.log ((L / g : ℕ) : ℝ)) ^ 3) := by
  calc
    _ ≤ ∑ a ∈ (Icc 1 L).filter (fun a => g ∣ a),
        (g.divisors.card : ℝ) ^ 2 * ((a / g).divisors.card : ℝ) ^ 2 := by
      refine sum_le_sum fun a member => ?_
      have divides : g ∣ a := (mem_filter.mp member).2
      have product : g * (a / g) = a := Nat.mul_div_cancel' divides
      have bound := card_divisors_mul_le g (a / g)
      rw [product] at bound
      have real : (a.divisors.card : ℝ) ≤ (g.divisors.card : ℝ) * ((a / g).divisors.card : ℝ) := by
        exact_mod_cast bound
      calc
        _ ≤ ((g.divisors.card : ℝ) * ((a / g).divisors.card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) real 2
        _ = _ := by ring
    _ = (g.divisors.card : ℝ) ^ 2 * ∑ u ∈ Icc 1 (L / g), (u.divisors.card : ℝ) ^ 2 := by
      rw [← Finset.mul_sum, sum_multiples_div g L gPositive (fun u => (u.divisors.card : ℝ) ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_card_divisors_sq_le (L / g)) (sq_nonneg _)

end ArithmeticFibre

/-! ### Mean-square versions of the bilinear block estimates -/

section BlockL2

open Finset MeasureTheory ArithmeticFunction BombieriVinogradov.LargeSieve
open DyadicMixedB4KernelControl DyadicMixedB4WindowKernel DyadicMixedB4DyadicBlock
open DyadicMixedB4ArcGeometry DyadicMixedB4MixedCharacter DyadicMixedB4MaximalSieve
open DyadicMixedB4FixedBlock DyadicMixedB4PrimitiveAt DyadicMixedB4PrimitiveExpansion
open DyadicMixedB4PrimitiveEnergy DyadicMixedB4RamanujanCharacters DyadicMixedB4WeightBudgets
open DyadicMixedB4BilinearEnergy DyadicMixedB4BilinearBlock DyadicMixedB4ModulusAggregate

theorem initial_norm_le_sqrt_energy (Y x : ℕ) (a : ℕ → ℂ) (xBound : x ≤ Y) :
    ‖∑ j ∈ range x, a j‖ ≤ Real.sqrt (finitePrefixEnergy Y a) := by
  have member : x ∈ range (Y + 1) := mem_range.mpr (Nat.lt_succ_of_le xBound)
  have square := Finset.le_sup' (fun k => ‖∑ j ∈ range k, a j‖ ^ 2) member
  calc
    _ = Real.sqrt (‖∑ j ∈ range x, a j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt square

theorem weighted_mixture_block_l2 {d : ℕ} [NeZero d] (n M B H q g l r X Y : ℕ)
    (nPositive : 0 < n) (radiusUpper : radius M ≤ 1)
    (characters : Finset (DirichletCharacter ℂ d)) (a : ℕ → ℂ) (c : DirichletCharacter ℂ d → ℂ)
    (support : Finset ℕ) (supportBound : support ⊆ range X) (start length : ℕ → ℕ) (weight : ℕ → ℂ)
    (startPositive : ∀ u ∈ support, 0 < start u) (lengthBound : ∀ u ∈ support, length u ≤ Y)
    (productBound : ∀ u ∈ support, start u * length u ≤ n)
    {W C : ℝ} (WNonnegative : 0 ≤ W) (CNonnegative : 0 ≤ C)
    (weightBound : (∑ u ∈ support, ‖weight u‖ ^ 2) ≤ W ^ 2 * (X : ℝ)) (characterBound : ∀ χ ∈ characters, ‖c χ‖ ≤ C) :
    ‖∑ u ∈ support, weight u * (∑ j ∈ range (length u), windowKernel n M B H q g l r
      ((start u : ℝ) * ((j : ℝ) + 1) - n) • mixture characters a c u j)‖ ≤
      W * (16 / (g : ℝ) + 24 / (g : ℝ) * Real.log ((n : ℝ) + 1)) * C *
        Real.sqrt ((X : ℝ) * ((X : ℝ) + d) *
          (∫ t in (0 : ℝ)..1, prefixMajorant Y t) *
          ∫ t in (0 : ℝ)..1, prefixMajorant Y t *
            ∑ χ ∈ characters, ‖finiteTwistedSum Y (characterCoefficients a χ) t‖ ^ 2) := by
  let L : ℝ := 16 / (g : ℝ) + 24 / (g : ℝ) * Real.log ((n : ℝ) + 1)
  let E (u : ℕ) := finitePrefixEnergy Y (mixture characters a c u)
  let I : ℝ := ∫ t in (0 : ℝ)..1, prefixMajorant Y t
  let J : ℝ := ∫ t in (0 : ℝ)..1, prefixMajorant Y t *
    ∑ χ ∈ characters, ‖finiteTwistedSum Y (characterCoefficients a χ) t‖ ^ 2
  have logNonnegative : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have LNonnegative : 0 ≤ L := by dsimp [L]; positivity
  have Epositive (u : ℕ) : 0 ≤ E u := finitePrefixEnergy_nonnegative Y _
  have oneBound (u : ℕ) (uMember : u ∈ support) :
      ‖∑ j ∈ range (length u), windowKernel n M B H q g l r
        ((start u : ℝ) * ((j : ℝ) + 1) - n) • mixture characters a c u j‖ ≤ L * Real.sqrt (E u) :=
    weighted_windowKernel_sum_le n M B H q g l r (start u) (length u) (mixture characters a c u)
      nPositive (startPositive u uMember) (productBound u uMember) radiusUpper (Real.sqrt_nonneg _)
      (fun x xBound => initial_norm_le_sqrt_energy Y x _ (xBound.trans (lengthBound u uMember)))
  have moment : (∑ u ∈ range X, E u) ≤ I * (((X : ℝ) + d) * C ^ 2) * J :=
    mixed_character_prefix_moment X Y characters a c characterBound
  have momentSupport : (∑ u ∈ support, E u) ≤ I * (((X : ℝ) + d) * C ^ 2) * J :=
    (sum_le_sum_of_subset_of_nonneg supportBound (fun u _ _ => Epositive u)).trans moment
  have cauchy : (∑ u ∈ support, ‖weight u‖ * Real.sqrt (E u)) ≤
      Real.sqrt (∑ u ∈ support, ‖weight u‖ ^ 2) * Real.sqrt (∑ u ∈ support, E u) := by
    have cs := sum_mul_sq_le_sq_mul_sq support (fun u => ‖weight u‖) (fun u => Real.sqrt (E u))
    have simplify : (∑ u ∈ support, Real.sqrt (E u) ^ 2) = ∑ u ∈ support, E u :=
      sum_congr rfl fun u _ => Real.sq_sqrt (Epositive u)
    rw [simplify] at cs
    rw [← Real.sqrt_mul (sum_nonneg fun u _ => sq_nonneg _)]
    calc
      _ = Real.sqrt ((∑ u ∈ support, ‖weight u‖ * Real.sqrt (E u)) ^ 2) :=
        (Real.sqrt_sq (sum_nonneg fun u _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).symm
      _ ≤ _ := Real.sqrt_le_sqrt cs
  have XNonnegative : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  change _ ≤ W * L * C * Real.sqrt ((X : ℝ) * ((X : ℝ) + d) * I * J)
  calc
    _ ≤ ∑ u ∈ support, ‖weight u * (∑ j ∈ range (length u), windowKernel n M B H q g l r
        ((start u : ℝ) * ((j : ℝ) + 1) - n) • mixture characters a c u j)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ support, ‖weight u‖ * (L * Real.sqrt (E u)) := by
      refine sum_le_sum fun u uMember => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (oneBound u uMember) (norm_nonneg _)
    _ = L * ∑ u ∈ support, ‖weight u‖ * Real.sqrt (E u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by ring
    _ ≤ L * (Real.sqrt (∑ u ∈ support, ‖weight u‖ ^ 2) * Real.sqrt (∑ u ∈ support, E u)) :=
      mul_le_mul_of_nonneg_left cauchy LNonnegative
    _ ≤ L * (Real.sqrt (W ^ 2 * (X : ℝ)) * Real.sqrt (I * (((X : ℝ) + d) * C ^ 2) * J)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt weightBound) (Real.sqrt_le_sqrt momentSupport)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) LNonnegative
    _ = _ := by
      rw [← Real.sqrt_mul (mul_nonneg (sq_nonneg W) XNonnegative),
        show W ^ 2 * (X : ℝ) * (I * (((X : ℝ) + d) * C ^ 2) * J) =
          (W * C) ^ 2 * ((X : ℝ) * ((X : ℝ) + d) * I * J) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg WNonnegative CNonnegative)]
      ring

theorem fixed_conductor_block_l2 {d : ℕ} [NeZero d] (n M B H q step lower upper A g U : ℕ)
    (nPositive : 0 < n) (APositive : 0 < A) (gPositive : 0 < g) (radiusUpper : radius M ≤ 1)
    (indices : Finset ℕ) (indexRange : indices ⊆ Ico A (2 * A)) (indexDivisible : ∀ a ∈ indices, g ∣ a)
    (weight : ℕ → ℂ) {W C : ℝ} (WNonnegative : 0 ≤ W) (CNonnegative : 0 ≤ C)
    (weightBound : (∑ a ∈ indices, ‖weight a‖ ^ 2) ≤ W ^ 2 * (((2 * A) / g + 1 : ℕ) : ℝ)) (characters : Finset (DirichletCharacter ℂ d))
    (c : DirichletCharacter ℂ d → ℂ) (cBound : ∀ χ ∈ characters, ‖c χ‖ ≤ C) :
    let X := (2 * A) / g + 1
    let Y := n / A
    ‖∑ a ∈ indices, weight a * (∑ j ∈ range (n / a), windowKernel n M B H q step lower upper
      ((a : ℝ) * ((j : ℝ) + 1) - n) • mixture characters (mangoldtAbove U) c (a / g) j)‖ ≤
      W * (16 / (step : ℝ) + 24 / (step : ℝ) * Real.log ((n : ℝ) + 1)) * C *
        Real.sqrt ((X : ℝ) * ((X : ℝ) + d) *
          (∫ t in (0 : ℝ)..1, prefixMajorant Y t) *
          ∫ t in (0 : ℝ)..1, prefixMajorant Y t *
            ∑ χ ∈ characters, ‖finiteTwistedSum Y (characterCoefficients (mangoldtAbove U) χ) t‖ ^ 2) := by
  dsimp only
  let X := (2 * A) / g + 1
  let Y := n / A
  let quotients := indices.image (fun a => a / g)
  let start (u : ℕ) := g * u
  let length (u : ℕ) := n / start u
  have startExact (a : ℕ) (member : a ∈ indices) : start (a / g) = a := Nat.mul_div_cancel' (indexDivisible a member)
  have injOn : Set.InjOn (fun a => a / g) (indices : Set ℕ) := by
    intro a aMember b bMember equality
    exact (startExact a aMember).symm.trans ((congrArg start equality).trans (startExact b bMember))
  have supportBound : quotients ⊆ range X := by
    intro u membership
    obtain ⟨a, member, rfl⟩ := mem_image.mp membership
    have upperA := (mem_Ico.mp (indexRange member)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right upperA.le))
  have startPositive (u : ℕ) (membership : u ∈ quotients) : 0 < start u := by
    obtain ⟨a, member, rfl⟩ := mem_image.mp membership
    rw [startExact a member]
    exact APositive.trans_le (mem_Ico.mp (indexRange member)).1
  have lengthBound (u : ℕ) (membership : u ∈ quotients) : length u ≤ Y := by
    obtain ⟨a, member, rfl⟩ := mem_image.mp membership
    unfold length
    rw [startExact a member]
    apply (Nat.le_div_iff_mul_le APositive).mpr
    exact (Nat.mul_le_mul_left _ (mem_Ico.mp (indexRange member)).1).trans (Nat.div_mul_le_self n a)
  have productBound (u : ℕ) (_ : u ∈ quotients) : start u * length u ≤ n := by
    unfold length
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have mappedWeightBound : (∑ u ∈ quotients, ‖weight (start u)‖ ^ 2) ≤ W ^ 2 * (X : ℝ) := by
    unfold quotients
    rw [sum_image injOn]
    refine le_trans (le_of_eq ?_) weightBound
    exact sum_congr rfl fun a member => by rw [startExact a member]
  have main := weighted_mixture_block_l2 n M B H q step lower upper X Y nPositive radiusUpper characters
    (mangoldtAbove U) c quotients supportBound start length (fun u => weight (start u)) startPositive lengthBound
    productBound WNonnegative CNonnegative mappedWeightBound cBound
  unfold quotients at main
  rw [sum_image injOn] at main
  have convertSum : (∑ a ∈ indices, weight (start (a / g)) *
      (∑ j ∈ range (length (a / g)), windowKernel n M B H q step lower upper
        ((start (a / g) : ℝ) * ((j : ℝ) + 1) - n) • mixture characters (mangoldtAbove U) c (a / g) j)) =
      ∑ a ∈ indices, weight a * (∑ j ∈ range (n / a), windowKernel n M B H q step lower upper
        ((a : ℝ) * ((j : ℝ) + 1) - n) • mixture characters (mangoldtAbove U) c (a / g) j) := by
    refine sum_congr rfl fun a member => ?_
    unfold length
    rw [startExact a member]
  rwa [convertSum] at main

theorem norm_conductorBlock_l2 {q g : ℕ} [NeZero q] [NeZero (q / g)] (gq : g ∣ q)
    (n M B H step lo hi U A : ℕ) (nPositive : 0 < n) (APositive : 0 < A)
    (gPositive : 0 < g) (radiusUpper : radius M ≤ 1) (indices : Finset ℕ)
    (indexRange : indices ⊆ Ico A (2 * A)) (gcdExact : ∀ a ∈ indices, a.gcd q = g)
    (w : ℕ → ℂ) {T Φ : ℝ} (TNonnegative : 0 ≤ T)
    (wBound : (∑ a ∈ indices, ‖w a‖ ^ 2) ≤ T ^ 2 * (((2 * A) / g + 1 : ℕ) : ℝ))
    (phiCount : (((q / g : ℕ)) : ℝ) ≤ Φ * ((q / g).totient : ℝ))
    (d : (q / g).divisors) :
    ‖conductorBlock (Nat.div_dvd_of_dvd gq) n M B H step lo hi U g indices w d‖ ≤
      (T * Φ * (16 + 24 * Real.log ((n : ℝ) + 1)) / (step : ℝ)) *
        (∑ f ∈ n.divisors, if d.1 * f ∣ q then ((d.1 : ℝ) * g * f) / (q : ℝ) else 0) *
          blockEnergy n A U g d.1 := by
  classical
  let r := q / g
  let qr : r ∣ q := Nat.div_dvd_of_dvd gq
  let F := ∑ f ∈ n.divisors.filter (fun f => d.1 * f ∣ q), (f : ℝ)
  have FNonnegative : 0 ≤ F := sum_nonneg fun f _ => Nat.cast_nonneg f
  have CNonnegative : 0 ≤ (d.1 : ℝ) / (r.totient : ℝ) * F := by positivity
  letI : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
  have rPositive : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have weight (χ : DirichletCharacter ℂ d.1) (member : χ ∈ primitiveCharacters d.1) :
      ‖characterFactor qr (n : ℤ) (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ)‖ ≤
        (d.1 : ℝ) / (r.totient : ℝ) * F :=
    lift_characterFactor_bound qr _ χ (mem_filter.mp member).2 n nPositive
  have bound := fixed_conductor_block_l2 (d := d.1) n M B H q step lo hi A g U nPositive APositive
    gPositive radiusUpper indices indexRange (fun a member => gcdExact a member ▸ Nat.gcd_dvd_left a q)
    w TNonnegative CNonnegative wBound (primitiveCharacters d.1) _ weight
  dsimp only at bound
  simp only [finiteTwistedSum_eq_primitiveEnergy] at bound
  have rExact : (r : ℝ) * (g : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel gq
  have rNonzero : (r : ℝ) ≠ 0 := by exact_mod_cast rPositive.ne'
  have gNonzero : (g : ℝ) ≠ 0 := by exact_mod_cast gPositive.ne'
  have phiPositive : (0 : ℝ) < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr rPositive
  have rRealPositive : (0 : ℝ) < (r : ℝ) := by exact_mod_cast rPositive
  have phiBound : 1 / (r.totient : ℝ) ≤ Φ * g / (q : ℝ) := by
    calc
      _ ≤ Φ / (r : ℝ) := by
        rw [div_le_div_iff₀ phiPositive rRealPositive, one_mul]
        exact phiCount
      _ = _ := by rw [← rExact]; field_simp
  have coefBound : (d.1 : ℝ) / (r.totient : ℝ) * F ≤
      (d.1 : ℝ) * (Φ * g / (q : ℝ)) * F := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left phiBound (Nat.cast_nonneg _)) FNonnegative
  have factor : 0 ≤ (16 / (step : ℝ) + 24 / (step : ℝ) * Real.log ((n : ℝ) + 1)) :=
    (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))))
  calc
    _ ≤ T * (16 / (step : ℝ) + 24 / (step : ℝ) * Real.log ((n : ℝ) + 1)) *
        ((d.1 : ℝ) / (r.totient : ℝ) * F) * blockEnergy n A U g d.1 := bound
    _ ≤ T * (16 / (step : ℝ) + 24 / (step : ℝ) * Real.log ((n : ℝ) + 1)) *
        ((d.1 : ℝ) * (Φ * g / (q : ℝ)) * F) * blockEnergy n A U g d.1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coefBound (mul_nonneg TNonnegative factor))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← sum_filter]
      simp_rw [mul_div_assoc (↑d.1 * (g : ℝ))]
      rw [← mul_sum, ← sum_div]
      unfold F
      ring

theorem norm_primitiveBlock_l2 (n M B H q step lo hi U A : ℕ) (nPositive : 0 < n) (APositive : 0 < A)
    (qPositive : 0 < q) (qBound : q ≤ M) (stepBound : M ≤ n) (radiusUpper : radius M ≤ 1)
    (indices : Finset ℕ) (indexRange : indices ⊆ Ico A (2 * A)) (w : ℕ → ℂ)
    (S : ℕ → ℝ) (SNonnegative : ∀ g, 0 ≤ S g) {Φ : ℝ} (ΦNonnegative : 0 ≤ Φ)
    (wBound : ∀ g ∈ Icc 1 (2 * A), (∑ a ∈ indices.filter (fun a => a.gcd q = g), ‖w a‖ ^ 2) ≤
      (S g) ^ 2 * (((2 * A) / g + 1 : ℕ) : ℝ))
    (phiBound : ∀ r : ℕ, 0 < r → r ≤ n → (r : ℝ) ≤ Φ * (r.totient : ℝ)) :
    ‖primitiveBlock n M B H q step lo hi U indices w‖ ≤
      (Φ * (16 + 24 * Real.log ((n : ℝ) + 1)) / (step : ℝ)) *
        conductorCost (Icc 1 (2 * A)) (Icc 1 M) n.divisors
          (fun g d => S g * blockEnergy n A U g d) q := by
  let G := Icc 1 (2 * A)
  let D := Icc 1 M
  let energy (g d : ℕ) := S g * blockEnergy n A U g d
  have energyNonnegative (g d : ℕ) : 0 ≤ energy g d :=
    mul_nonneg (SNonnegative g) (Real.sqrt_nonneg _)
  let K := Φ * (16 + 24 * Real.log ((n : ℝ) + 1)) / (step : ℝ)
  have KNonnegative : 0 ≤ K := by
    unfold K
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  let budget (g d : ℕ) :=
    ∑ f ∈ n.divisors, if d * g ∣ q ∧ d * f ∣ q then ((d : ℝ) * g * f) / (q : ℝ) * energy g d else 0
  have budgetNonnegative (g d : ℕ) : 0 ≤ budget g d := by
    unfold budget
    refine sum_nonneg fun f _ => ?_
    split_ifs
    · exact mul_nonneg (by positivity) (energyNonnegative g d)
    · exact le_rfl
  let fibre (g : ℕ) := indices.filter (fun a => a.gcd q = g)
  have mapsTo (a : ℕ) (member : a ∈ indices) : a.gcd q ∈ G := by
    obtain ⟨lower, upper⟩ := mem_Ico.mp (indexRange member)
    have aPositive := APositive.trans_le lower
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left q aPositive, (Nat.gcd_le_left q aPositive).trans upper.le⟩
  have boundFibre (g : ℕ) (gMember : g ∈ G) :
      ‖primitiveBlock n M B H q step lo hi U (fibre g) w‖ ≤ K * ∑ d ∈ D, budget g d := by
    have gPositive : 0 < g := (mem_Icc.mp gMember).1
    have exactGcd (a : ℕ) (member : a ∈ fibre g) : a.gcd q = g := (mem_filter.mp member).2
    by_cases gq : g ∣ q
    · have rPositive : 0 < q / g := Nat.div_pos (Nat.le_of_dvd qPositive gq) gPositive
      letI : NeZero q := ⟨qPositive.ne'⟩
      letI : NeZero (q / g) := ⟨rPositive.ne'⟩
      let r := q / g
      let qr : r ∣ q := Nat.div_dvd_of_dvd gq
      have inclusion : r.divisors ⊆ D := by
        intro d member
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors member,
          (Nat.divisor_le member).trans ((Nat.div_le_self q g).trans qBound)⟩
      rw [primitiveBlock_eq_sum_conductorBlock gq n M B H step lo hi U (fibre g) w exactGcd]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ d ∈ r.divisors.attach, K * budget g d.1 := by
          refine sum_le_sum fun d _ => ?_
          have estimate := norm_conductorBlock_l2 gq n M B H step lo hi U A nPositive APositive gPositive
            radiusUpper (fibre g) (fun _ member => indexRange (mem_filter.mp member).1)
            exactGcd w (SNonnegative g) (wBound g gMember)
            (phiBound r rPositive ((Nat.div_le_self q g).trans (qBound.trans stepBound))) d
          have divides : d.1 * g ∣ q := by
            rw [Nat.mul_comm]
            exact (Nat.dvd_div_iff_mul_dvd gq).mp (Nat.dvd_of_mem_divisors d.2)
          have factor : budget g d.1 =
              (∑ f ∈ n.divisors, if d.1 * f ∣ q then ((d.1 : ℝ) * g * f) / (q : ℝ) else 0) * energy g d.1 := by
            unfold budget
            rw [sum_mul]
            refine sum_congr rfl fun f _ => ?_
            simp only [divides, true_and]
            split_ifs <;> simp
          rw [factor]
          refine estimate.trans (le_of_eq ?_)
          unfold K energy
          ring
        _ = K * ∑ d ∈ r.divisors, budget g d := by
          rw [mul_sum]
          exact sum_attach r.divisors (fun d => K * budget g d)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg inclusion (fun d _ _ => budgetNonnegative g d)) KNonnegative
    · have empty : fibre g = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a member
        exact gq (exactGcd a member ▸ Nat.gcd_dvd_right a q)
      rw [empty, primitiveBlock, sum_empty, norm_zero]
      exact mul_nonneg KNonnegative (sum_nonneg fun d _ => budgetNonnegative g d)
  have split : primitiveBlock n M B H q step lo hi U indices w =
      ∑ g ∈ G, primitiveBlock n M B H q step lo hi U (fibre g) w := by
    unfold primitiveBlock
    exact (sum_fiberwise_of_maps_to mapsTo _).symm
  rw [split]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ g ∈ G, K * ∑ d ∈ D, budget g d := sum_le_sum boundFibre
    _ = _ := by rw [← mul_sum]; rfl

end BlockL2

/-! ### Modulus tails that keep the least common multiple and the cut -/

section CutTail

open Finset DyadicMixedB4ModulusTail DyadicMixedB4WeightBudgets DyadicMixedB4ModulusAggregate
open DyadicMixedB4BilinearEnergy DyadicMixedB4DyadicCost DyadicMixedB4MaximalSieve
open DyadicMixedB4PrimitiveEnergy DyadicMixedB4EnergyTail DyadicMixedB4Scale DyadicMixedB4TailScale
open DyadicMixedB4DyadicPartition DyadicMixedB4GcdSeries

/-- Tail weight keeping the least common multiple and the cut `d * lcm(g, f) ≤ M`. -/
def cutWeight (R M g f d : ℕ) : ℝ :=
  if d * g.lcm f ≤ M then 2 * (g.gcd f : ℝ) / (max R (d * g.lcm f) : ℕ) else 0

theorem cutWeight_nonnegative (R M g f d : ℕ) : 0 ≤ cutWeight R M g f d := by
  unfold cutWeight
  split_ifs <;> positivity

theorem conductor_modulus_tail_cut (g d f R L : ℕ) (gPositive : 0 < g) (dPositive : 0 < d) (fPositive : 0 < f) :
    (∑ q ∈ (Icc (R + 1) L).filter (fun q => d * g ∣ q ∧ d * f ∣ q),
      ((d : ℝ) * g * f) / (q : ℝ) ^ 2) ≤ cutWeight R L g f d := by
  let D := d * g.lcm f
  have lcmPositive : 0 < g.lcm f := Nat.lcm_pos gPositive fPositive
  have DPositive : 0 < D := Nat.mul_pos dPositive lcmPositive
  have DRealPositive : (0 : ℝ) < D := by exact_mod_cast DPositive
  have lcmEq : Nat.lcm (d * g) (d * f) = D := by
    change lcm (d * g) (d * f) = d * lcm g f
    rw [lcm_mul_left, normalize_eq]
  have supportEq : (Icc (R + 1) L).filter (fun q => d * g ∣ q ∧ d * f ∣ q) =
      (Icc (R + 1) L).filter (fun q => D ∣ q) := by
    ext q
    rw [mem_filter, mem_filter, ← lcmEq, Nat.lcm_dvd_iff]
  have numerator : (d : ℝ) * g * f = (D : ℝ) * (g.gcd f : ℝ) := by
    exact_mod_cast (show d * g * f = D * g.gcd f from calc
      _ = d * (g * f) := mul_assoc d g f
      _ = d * (g.gcd f * g.lcm f) := by rw [Nat.gcd_mul_lcm]
      _ = _ := by dsimp [D]; ring)
  rw [supportEq]
  unfold cutWeight
  by_cases cut : d * g.lcm f ≤ L
  swap
  · rw [if_neg cut]
    have empty : (Icc (R + 1) L).filter (fun q => D ∣ q) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro q member divides
      have qPositive : 0 < q := by have := (mem_Icc.mp member).1; omega
      have qUpper := (mem_Icc.mp member).2
      exact cut ((Nat.le_of_dvd qPositive divides).trans qUpper)
    rw [empty, sum_empty]
  rw [if_pos cut]
  calc
    _ = ((d : ℝ) * g * f) * ∑ q ∈ (Icc (R + 1) L).filter (fun q => D ∣ q), 1 / (q : ℝ) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => (mul_one_div _ _).symm
    _ ≤ ((d : ℝ) * g * f) * (2 / ((D : ℝ) * (max R D : ℕ))) :=
      mul_le_mul_of_nonneg_left (inverse_square_multiples_tail D R L DPositive) (by positivity)
    _ = 2 * (g.gcd f : ℝ) / (max R D : ℕ) := by rw [numerator]; field_simp

theorem sum_modulus_cost_cut_le (R M : ℕ) (G D F : Finset ℕ) (energy : ℕ → ℕ → ℝ)
    (gPositive : ∀ g ∈ G, 0 < g) (dPositive : ∀ d ∈ D, 0 < d) (fPositive : ∀ f ∈ F, 0 < f)
    (energyNonnegative : ∀ g ∈ G, ∀ d ∈ D, 0 ≤ energy g d) :
    (∑ q ∈ Icc (R + 1) M, (q : ℝ)⁻¹ * conductorCost G D F energy q) ≤
      ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ F, cutWeight R M g f d * energy g d := by
  let Q := Icc (R + 1) M
  let term (q g d f : ℕ) := if d * g ∣ q ∧ d * f ∣ q then
    ((d : ℝ) * g * f) / (q : ℝ) ^ 2 * energy g d else 0
  have reorder : (∑ q ∈ Q, ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ F, term q g d f) =
      ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ F, ∑ q ∈ Q, term q g d f := by
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  calc
    _ = ∑ q ∈ Q, ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ F, term q g d f := by
      refine sum_congr rfl fun q _ => ?_
      unfold conductorCost
      simp only [mul_sum]
      refine sum_congr rfl fun g _ => sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
      unfold term
      split_ifs <;> ring
    _ = ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ F, ∑ q ∈ Q, term q g d f := reorder
    _ ≤ _ := by
      refine sum_le_sum fun g gMember => sum_le_sum fun d dMember => sum_le_sum fun f fMember => ?_
      have factor : (∑ q ∈ Q, term q g d f) =
          (∑ q ∈ Q.filter (fun q => d * g ∣ q ∧ d * f ∣ q), ((d : ℝ) * g * f) / (q : ℝ) ^ 2) * energy g d := by
        rw [sum_mul, sum_filter]
      rw [factor]
      exact mul_le_mul_of_nonneg_right (conductor_modulus_tail_cut g d f R M (gPositive g gMember)
        (dPositive d dMember) (fPositive f fMember)) (energyNonnegative g gMember d dMember)

theorem sum_weighted_moduli_cut_le {ι : Type*} (items : Finset ι) (g : ι → ℕ) (w : ι → ℝ)
    (R M : ℕ) (MPositive : 0 < M) {W : ℝ} (WNonnegative : 0 ≤ W)
    (stepRange : ∀ i ∈ items, g i ∈ Icc 1 M)
    (weightBound : ∀ u ∈ Icc 1 M, (∑ i ∈ items.filter (fun i => g i = u), w i) ≤ W)
    (G D F : Finset ℕ) (energy : ℕ → ℕ → ℝ)
    (gPositive : ∀ g ∈ G, 0 < g) (dPositive : ∀ d ∈ D, 0 < d) (fPositive : ∀ f ∈ F, 0 < f)
    (energyNonnegative : ∀ g ∈ G, ∀ d ∈ D, 0 ≤ energy g d) :
    (∑ i ∈ items, (w i / (g i : ℝ)) * ∑ q ∈ (g i).divisors.filter (fun q => R < q),
      conductorCost G D F energy q) ≤
      (W * (1 + Real.log M)) * (∑ u ∈ G, ∑ d ∈ D, ∑ f ∈ F,
        cutWeight R M u f d * energy u d) := by
  let Q := Icc (R + 1) M
  let Ψ := conductorCost G D F energy
  let logarithm := 1 + Real.log (M : ℝ)
  have logNonnegative : 0 ≤ logarithm := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast MPositive))
  have moduli (i : ι) (membership : i ∈ items) : (g i).divisors.filter (fun q => R < q) =
      Q.filter (fun q => q ∣ g i) := by
    ext q
    obtain ⟨iPositive, iBound⟩ := mem_Icc.mp (stepRange i membership)
    simp only [Q, mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨divides, _⟩, above⟩
      exact ⟨⟨Nat.succ_le_of_lt above, (Nat.le_of_dvd iPositive divides).trans iBound⟩, divides⟩
    · rintro ⟨⟨above, _⟩, divides⟩
      exact ⟨⟨divides, by omega⟩, above⟩
  calc
    _ = ∑ i ∈ items, ∑ q ∈ Q, if q ∣ g i then (w i / (g i : ℝ)) * Ψ q else 0 := by
      refine sum_congr rfl fun i membership => ?_
      rw [moduli i membership, mul_sum, sum_filter]
    _ = ∑ q ∈ Q, (∑ i ∈ items, if q ∣ g i then w i / (g i : ℝ) else 0) * Ψ q := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ ≤ ∑ q ∈ Q, W * (q : ℝ)⁻¹ * logarithm * Ψ q := by
      refine sum_le_sum fun q qMember => ?_
      have qPositive : 0 < q := (Nat.zero_lt_succ R).trans_le (mem_Icc.mp qMember).1
      exact mul_le_mul_of_nonneg_right (step_multiple_weight_le items g w M q qPositive WNonnegative stepRange weightBound)
        (conductorCost_nonnegative G D F energy energyNonnegative q)
    _ = (W * logarithm) * ∑ q ∈ Q, (q : ℝ)⁻¹ * Ψ q := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_modulus_cost_cut_le R M G D F energy gPositive dPositive fPositive energyNonnegative)
      (mul_nonneg WNonnegative logNonnegative)

theorem energy_tail_cut_in_dyad_le (n A U R M g f D : ℕ) (aPos : 0 < A) (gPos : 0 < g)
    (fPos : 0 < f) (gUpper : g ≤ 2 * A) (dPos : 0 < D) (rPos : 0 < R)
    (yLarge : (A : ℝ) ≤ Real.sqrt (n / A : ℕ)) :
    (∑ d ∈ Ico D (2 * D), cutWeight R M g f d * blockEnergy n A U g d) ≤
      2048 * logBudget n ^ 2 * (((g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)) *
          ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) +
        ((g.gcd f : ℝ) / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ))) := by
  have lcmPos : 0 < g.lcm f := Nat.lcm_pos gPos fPos
  have lReal : (0 : ℝ) < ((g.lcm f : ℕ) : ℝ) := by exact_mod_cast lcmPos
  have gReal0 : (0 : ℝ) < g := by exact_mod_cast gPos
  have rhsNonnegative : 0 ≤ 2048 * logBudget n ^ 2 * (((g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)) *
          ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) +
        ((g.gcd f : ℝ) / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ))) := by
    positivity
  by_cases cut : D * g.lcm f ≤ M
  swap
  · have zero : ∀ d ∈ Ico D (2 * D), cutWeight R M g f d * blockEnergy n A U g d = 0 := by
      intro d member
      have dLower : D ≤ d := (mem_Ico.mp member).1
      have notCut : ¬ d * g.lcm f ≤ M := fun h => cut ((Nat.mul_le_mul_right _ dLower).trans h)
      unfold cutWeight
      rw [if_neg notCut, zero_mul]
    rw [sum_eq_zero zero]
    exact rhsNonnegative
  let Y := n / A
  let X := (2 * A) / g + 1
  let x := (A : ℝ) / g
  let Z := max (R : ℝ) (((g.lcm f : ℕ) : ℝ) * D)
  let I := prefixMass Y
  let J d := integratedPrimitiveEnergy Y d (mangoldtExtension U)
  let L := Real.log ((Y : ℝ) + 2)
  let P := x * (x + D) * I
  let Q := (D : ℝ) * I * ((Y : ℝ) + (D : ℝ) ^ 2) * Y
  let V := x * D * (x + D) * ((Y : ℝ) + (D : ℝ) ^ 2) * Y
  have gReal : (0 : ℝ) < g := by exact_mod_cast gPos
  have aReal : (0 : ℝ) < A := by exact_mod_cast aPos
  have dReal : (0 : ℝ) < D := by exact_mod_cast dPos
  have rReal : (0 : ℝ) < R := by exact_mod_cast rPos
  have aSqrt : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos_of_pos aReal
  have yPos : 0 < (Y : ℝ) := by
    by_contra! hy
    rw [Real.sqrt_eq_zero_of_nonpos hy] at yLarge
    exact aReal.not_ge yLarge
  have ZPos : 0 < Z := rReal.trans_le (le_max_left _ _)
  have xPos : 0 < x := div_pos aReal gReal
  have I0 : 0 ≤ I := prefixMass_nonnegative _
  have L0 : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  have P0 : 0 ≤ P := by unfold P; positivity
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have xBound : (X : ℝ) ≤ 4 * x := by
    have division : (((2 * A) / g : ℕ) : ℝ) * g ≤ 2 * (A : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * A) g
    have oneBound : 1 ≤ 2 * x := by
      unfold x
      rw [← mul_div_assoc]
      exact (le_div_iff₀ gReal).mpr (by simpa using (show (g : ℝ) ≤ 2 * (A : ℝ) by exact_mod_cast gUpper))
    have half : (((2 * A) / g : ℕ) : ℝ) ≤ 2 * x := by
      unfold x
      rw [← mul_div_assoc]
      exact (le_div_iff₀ gReal).mpr division
    unfold X
    push_cast
    linarith only [oneBound, half]
  have weightBound (d : ℕ) (member : d ∈ Ico D (2 * D)) :
      cutWeight R M g f d ≤ 2 * (g.gcd f : ℝ) / Z := by
    have dBound : (D : ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp member).1
    unfold cutWeight
    split_ifs
    · push_cast
      apply div_le_div_of_nonneg_left (by positivity) ZPos
      unfold Z
      rw [mul_comm (d : ℝ)]
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_left dBound lReal.le)
    · exact div_nonneg (by positivity) ZPos.le
  have energyBound (d : ℕ) (member : d ∈ Ico D (2 * D)) :
      blockEnergy n A U g d ≤ (4 * Real.sqrt P) * Real.sqrt (J d) := by
    have dBound : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (mem_Ico.mp member).2.le
    have second : (X : ℝ) + d ≤ 4 * (x + D) := by linarith only [xBound, dBound, dReal]
    have J0 : 0 ≤ J d := integratedPrimitiveEnergy_nonnegative _ _ _
    have within : (X : ℝ) * ((X : ℝ) + d) * I * J d ≤ 16 * P * J d := by
      calc
        _ ≤ ((4 * x) * (4 * (x + D))) * I * J d := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul xBound second (by positivity) (by positivity)) I0) J0
        _ = _ := by unfold P; ring
    calc
      _ ≤ Real.sqrt (16 * P * J d) := Real.sqrt_le_sqrt within
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * P), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
  have energySum := sum_sqrt_dyadic_energy_le Y U D dPos
  have sqrtFactor : Real.sqrt P * Real.sqrt Q = I * Real.sqrt V := by
    rw [← Real.sqrt_mul P0]
    have factor : P * Q = I ^ 2 * V := by unfold P Q V; ring
    rw [factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq I0]
  have nBound : (A : ℝ) * (Y : ℝ) ≤ n := by
    rw [mul_comm]
    exact_mod_cast Nat.div_mul_le_self n A
  have middle : Real.sqrt (A : ℝ) * (Y : ℝ) ≤ (n : ℝ) / Real.sqrt A := by
    apply (le_div_iff₀ aSqrt).mpr
    calc
      _ = (A : ℝ) * (Y : ℝ) := by
        calc
          _ = (Real.sqrt (A : ℝ)) ^ 2 * (Y : ℝ) := by ring
          _ = _ := by rw [Real.sq_sqrt aReal.le]
      _ ≤ _ := nBound
  have gLeLcm : (g : ℝ) ≤ ((g.lcm f : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd lcmPos (Nat.dvd_lcm_left g f)
  have cutReal : (D : ℝ) * ((g.lcm f : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast cut
  have sqrtGPositive : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr gReal
  have first0 : 0 ≤ (2 / ((g : ℝ) * Real.sqrt g)) *
      ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) := by positivity
  have second0 : 0 ≤ (2 / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ)) := by
    positivity
  have simplified : Real.sqrt V / Z ≤
      (2 / ((g : ℝ) * Real.sqrt g)) * ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) +
      (2 / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ)) := by
    by_cases medium : (D : ℝ) ≤ Real.sqrt (Y : ℝ)
    · have Z0Pos : 0 < max (R : ℝ) ((g : ℝ) * D) := rReal.trans_le (le_max_left _ _)
      have ZLower : max (R : ℝ) ((g : ℝ) * D) ≤ Z :=
        max_le_max le_rfl (mul_le_mul_of_nonneg_right gLeLcm dReal.le)
      have cost := dyadic_cost_le (A : ℝ) (g : ℝ) (D : ℝ) (Y : ℝ) (R : ℝ) aReal
        (by exact_mod_cast gPos) dReal yPos rReal yLarge
      have step1 : Real.sqrt V / Z ≤ Real.sqrt V / max (R : ℝ) ((g : ℝ) * D) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) Z0Pos ZLower
      have product : Real.sqrt (Y : ℝ) * (D : ℝ) ≤ (Y : ℝ) := by
        calc
          _ ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
            mul_le_mul_of_nonneg_left medium (Real.sqrt_nonneg _)
          _ = _ := Real.mul_self_sqrt yPos.le
      have highLe : (2 * Real.sqrt A * Real.sqrt Y * D) / ((g : ℝ) * Real.sqrt g) ≤
          (2 * Real.sqrt A * Y) / ((g : ℝ) * Real.sqrt g) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ = (2 * Real.sqrt A) * (Real.sqrt Y * D) := by ring
          _ ≤ (2 * Real.sqrt A) * Y := mul_le_mul_of_nonneg_left product (by positivity)
      have first : (A : ℝ) * (Y : ℝ) / Real.sqrt R ≤ (n : ℝ) / Real.sqrt R :=
        div_le_div_of_nonneg_right nBound (Real.sqrt_nonneg _)
      calc
        _ ≤ Real.sqrt V / max (R : ℝ) ((g : ℝ) * D) := step1
        _ ≤ (2 * A * Y) / (g * Real.sqrt g * Real.sqrt R) +
            (2 * Real.sqrt A * Y) / (g * Real.sqrt g) +
            (2 * Real.sqrt A * Real.sqrt Y * D) / (g * Real.sqrt g) := cost
        _ ≤ (2 * A * Y) / (g * Real.sqrt g * Real.sqrt R) +
            (2 * Real.sqrt A * Y) / (g * Real.sqrt g) +
            (2 * Real.sqrt A * Y) / (g * Real.sqrt g) := by linarith only [highLe]
        _ = (2 / ((g : ℝ) * Real.sqrt g)) *
            ((A : ℝ) * (Y : ℝ) / Real.sqrt R + 2 * (Real.sqrt (A : ℝ) * (Y : ℝ))) := by ring
        _ ≤ (2 / ((g : ℝ) * Real.sqrt g)) *
            ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) :=
          mul_le_mul_of_nonneg_left (by linarith only [first, middle]) (by positivity)
        _ ≤ _ := le_add_of_nonneg_right second0
    · have large : Real.sqrt (Y : ℝ) < (D : ℝ) := lt_of_not_ge medium
      have xRoot : x ≤ Real.sqrt (Y : ℝ) :=
        (div_le_self aReal.le (by exact_mod_cast gPos)).trans yLarge
      have wide : x ≤ D := xRoot.trans large.le
      have ySquare : (Y : ℝ) ≤ (D : ℝ) ^ 2 := by
        have bound := pow_le_pow_left₀ (Real.sqrt_nonneg (Y : ℝ)) large.le 2
        rwa [Real.sq_sqrt yPos.le] at bound
      have root : Real.sqrt V ≤ 2 * Real.sqrt x * Real.sqrt (Y : ℝ) * (D : ℝ) ^ 2 := by
        have target : V ≤ (2 * Real.sqrt x * Real.sqrt (Y : ℝ) * (D : ℝ) ^ 2) ^ 2 := by
          calc
            _ ≤ x * D * (2 * D) * (2 * (D : ℝ) ^ 2) * Y := by
              unfold V
              gcongr <;> linarith only [wide, ySquare]
            _ = _ := by
              simp only [mul_pow, Real.sq_sqrt xPos.le, Real.sq_sqrt yPos.le]; ring
        exact (Real.sqrt_le_sqrt target).trans_eq (Real.sqrt_sq (by positivity))
      have ZLower : ((g.lcm f : ℕ) : ℝ) * D ≤ Z := le_max_right _ _
      have lDPos : 0 < ((g.lcm f : ℕ) : ℝ) * D := mul_pos lReal dReal
      have sqrtX : Real.sqrt x = Real.sqrt A / Real.sqrt g := Real.sqrt_div aReal.le _
      have rootN : Real.sqrt (A : ℝ) * Real.sqrt (Y : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul aReal.le]
        exact Real.sqrt_le_sqrt nBound
      calc
        _ ≤ (2 * Real.sqrt x * Real.sqrt (Y : ℝ) * (D : ℝ) ^ 2) / Z :=
          div_le_div_of_nonneg_right root ZPos.le
        _ ≤ (2 * Real.sqrt x * Real.sqrt (Y : ℝ) * (D : ℝ) ^ 2) / (((g.lcm f : ℕ) : ℝ) * D) :=
          div_le_div_of_nonneg_left (by positivity) lDPos ZLower
        _ = (2 / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) *
            ((Real.sqrt (A : ℝ) * Real.sqrt (Y : ℝ)) * ((D : ℝ) * ((g.lcm f : ℕ) : ℝ))) := by
          rw [sqrtX]
          field_simp [sqrtGPositive.ne', lReal.ne', dReal.ne']
        _ ≤ (2 / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul rootN cutReal (by positivity) (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left first0
  have logBound : L ≤ logBudget n := by
    have yBound : (Y : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n A
    exact (Real.log_le_log (by positivity) (by linarith only [yBound])).trans
      (le_add_of_nonneg_left zero_le_one)
  have massBound : I ≤ 8 * logBudget n :=
    (integral_prefixMajorant_le Y).trans (mul_le_mul_of_nonneg_left logBound (by norm_num))
  calc
    _ ≤ ∑ d ∈ Ico D (2 * D), (2 * (g.gcd f : ℝ) / Z * (4 * Real.sqrt P)) * Real.sqrt (J d) := by
      refine sum_le_sum fun d member => ?_
      rw [mul_assoc]
      exact mul_le_mul (weightBound d member) (energyBound d member)
        (blockEnergy_nonnegative n A U g d) (by positivity)
    _ ≤ (2 * (g.gcd f : ℝ) / Z * (4 * Real.sqrt P)) * (16 * L * Real.sqrt Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left energySum (by positivity)
    _ = 128 * L * I * (g.gcd f : ℝ) * (Real.sqrt V / Z) := by
      calc
        _ = 128 * L * (g.gcd f : ℝ) / Z * (Real.sqrt P * Real.sqrt Q) := by ring
        _ = _ := by rw [sqrtFactor]; ring
    _ ≤ 128 * logBudget n * (8 * logBudget n) * (g.gcd f : ℝ) *
        ((2 / ((g : ℝ) * Real.sqrt g)) * ((n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)) +
          (2 / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * (Real.sqrt n * (M : ℝ))) := by
      have bNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left logBound (by norm_num)) massBound I0 (by positivity))
            (Nat.cast_nonneg _))
        simplified (div_nonneg (Real.sqrt_nonneg _) ZPos.le) (by positivity)
    _ = _ := by ring

theorem div_sqrt_le_pow (n b : ℕ) (nPositive : 0 < n) (bPositive : 0 < b)
    (a : ℝ) (lower : (n : ℝ) ^ (2 * a) / 4 ≤ b) :
    (n : ℝ) / Real.sqrt b ≤ 2 * (n : ℝ) ^ (1 - a) := by
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have bReal : (0 : ℝ) < b := by exact_mod_cast bPositive
  have rootLower : (n : ℝ) ^ a / 2 ≤ Real.sqrt b := by
    calc
      _ = Real.sqrt (((n : ℝ) ^ a / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul nReal.le, mul_comm a,
          show ((2 : ℝ) : ℝ) = 2 by norm_cast]
        norm_num
        exact lower
  apply (div_le_iff₀ (Real.sqrt_pos_of_pos bReal)).mpr
  calc
    _ = 2 * (n : ℝ) ^ (1 - a) * ((n : ℝ) ^ a / 2) := by
      have product := (Real.rpow_add nReal (1 - a) a).symm
      rw [sub_add_cancel, Real.rpow_one] at product
      calc
        _ = (n : ℝ) ^ (1 - a) * (n : ℝ) ^ a := product.symm
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rootLower (by positivity)

theorem two_mul_le_of_le_cube_root {n A : ℕ} (nLower : 2 ≤ n)
    (aUpper : A ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) : 2 * A ≤ n := by
  have aRealUpper := (show (A : ℝ) ≤ (⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) by exact_mod_cast aUpper).trans
    (Nat.floor_le (by positivity))
  have cube : (A : ℝ) ^ 3 ≤ (n : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) aRealUpper 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have cubeNat : A ^ 3 ≤ n := by exact_mod_cast cube
  rcases Nat.lt_or_ge A 2 with small | large
  · omega
  · have h1 : 2 * A ≤ A * A := Nat.mul_le_mul_right A large
    have h2 : A * A ≤ A ^ 3 := by
      calc A * A = A * A * 1 := by ring
        _ ≤ A * A * A := Nat.mul_le_mul_left _ (by omega)
        _ = A ^ 3 := by ring
    omega

/-- The two tail terms with a power saving. -/
theorem power_tails_le {n A : ℕ} (nPositive : 0 < n) (aPositive : 0 < A)
    (uLower : cutoffU n < 2 * A) :
    (n : ℝ) / Real.sqrt (cutoffR n) + 2 * ((n : ℝ) / Real.sqrt (A : ℝ)) ≤
      6 * (n : ℝ) ^ (31 / 32 : ℝ) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have uReal : (cutoffU n : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast uLower.le
  have lowerU : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ cutoffU n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have lowerR : (n : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ cutoffR n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have rPos := (cutoffs_ordered n nPositive).1
  have first : (n : ℝ) / Real.sqrt (cutoffR n) ≤ 2 * (n : ℝ) ^ (31 / 32 : ℝ) := by
    refine (div_sqrt_le_pow n (cutoffR n) nPositive rPos (1 / 18) ?_).trans ?_
    · rw [show (2 : ℝ) * (1 / 18) = 1 / 9 by norm_num]
      linarith only [lowerR, Real.rpow_nonneg nReal.le (1 / 9 : ℝ)]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num)
  have second : (n : ℝ) / Real.sqrt (A : ℝ) ≤ 2 * (n : ℝ) ^ (31 / 32 : ℝ) := by
    refine (div_sqrt_le_pow n A nPositive aPositive (1 / 32) ?_).trans ?_
    · rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num]
      linarith only [uReal, lowerU]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num)
  linarith only [first, second]

/-- Aggregation of the cut tail energies over the conductors `d ≤ M`, the divisors `f` of `n` and
the common factors `g`. Only the two terms with a power saving see the divisors of `n`. -/
theorem sum_energy_tails_cut_le {n A M : ℕ} (nLower : 2 ≤ n) (aPositive : 0 < A)
    (aUpper : A ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊) (uLower : cutoffU n < 2 * A)
    (MPositive : 0 < M) (MBound : M ≤ n)
    {T s : ℝ} (TNonnegative : 0 ≤ T) (sNonnegative : 0 ≤ s)
    (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 M, ∑ f ∈ n.divisors,
      cutWeight (cutoffR n) M g f d *
        (s * (g.divisors.card : ℝ) * blockEnergy n A (cutoffU n) g d)) ≤
      10240 * logBudget n ^ 3 * s * (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
        8 * logBudget n * (Real.sqrt n * (M : ℝ))) := by
  let R := cutoffR n
  let U := cutoffU n
  let P : ℝ := (n : ℝ) / Real.sqrt R + 2 * ((n : ℝ) / Real.sqrt A)
  let Z : ℝ := Real.sqrt n * (M : ℝ)
  let E1 (g f : ℕ) : ℝ := ((g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)) * P
  let E2 (g f : ℕ) : ℝ := ((g.gcd f : ℝ) / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * Z
  let C : ℝ := 10240 * logBudget n ^ 3
  have nPositive : 0 < n := by omega
  have RPositive : 0 < R := (cutoffs_ordered n nPositive).1
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have C0 : 0 ≤ C := by unfold C; positivity
  have P0 : 0 ≤ P := by unfold P; positivity
  have Z0 : 0 ≤ Z := by unfold Z; positivity
  have E10 (g f : ℕ) : 0 ≤ E1 g f := by unfold E1; positivity
  have E20 (g f : ℕ) : 0 ≤ E2 g f := by unfold E2; positivity
  have twoA : 2 * A ≤ n := two_mul_le_of_le_cube_root nLower aUpper
  have row (g f : ℕ) (gMem : g ∈ Icc 1 (2 * A)) (fMem : f ∈ n.divisors) :
      (∑ d ∈ Icc 1 M, cutWeight R M g f d * blockEnergy n A U g d) ≤ C * (E1 g f + E2 g f) := by
    have each (k : ℕ) (_ : k ∈ dyadicIndices M) :
        (∑ d ∈ (Icc 1 M).filter (fun d => Nat.log 2 d = k),
          cutWeight R M g f d * blockEnergy n A U g d) ≤
          2048 * logBudget n ^ 2 * (E1 g f + E2 g f) := by
      have anyMem : (Icc 1 M).filter (fun d => Nat.log 2 d = k) ⊆
          Ico (dyadicBase k) (2 * dyadicBase k) := by
        intro d member
        obtain ⟨dRange, logExact⟩ := mem_filter.mp member
        exact mem_dyadicInterval (mem_Icc.mp dRange).1 logExact
      exact (sum_le_sum_of_subset_of_nonneg anyMem (fun d _ _ =>
          mul_nonneg (cutWeight_nonnegative _ _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _))).trans
        (energy_tail_cut_in_dyad_le n A U R M g f (dyadicBase k) aPositive (mem_Icc.mp gMem).1
          (Nat.pos_of_mem_divisors fMem) (mem_Icc.mp gMem).2 (dyadicBase_positive k) RPositive
          (short_dyad_yLarge aPositive aUpper))
    rw [dyadic_sum_partition _ M (fun d member => (mem_Icc.mp member).2)]
    calc
      _ ≤ ∑ _ ∈ dyadicIndices M, 2048 * logBudget n ^ 2 * (E1 g f + E2 g f) := sum_le_sum each
      _ = ((Nat.log 2 M : ℝ) + 1) * (2048 * logBudget n ^ 2 * (E1 g f + E2 g f)) := by
        simp [dyadicIndices, nsmul_eq_mul]
      _ ≤ (5 * logBudget n) * (2048 * logBudget n ^ 2 * (E1 g f + E2 g f)) :=
        mul_le_mul_of_nonneg_right (natLog_succ_le nLower MBound)
          (mul_nonneg (by positivity) (add_nonneg (E10 g f) (E20 g f)))
      _ = _ := by unfold C; ring
  have firstSum : (∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (g.divisors.card : ℝ) * E1 g f) ≤
      gcdSeriesConstant * T ^ 3 * P := by
    calc
      _ ≤ ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, T * E1 g f := by
        refine sum_le_sum fun g gMem => sum_le_sum fun f _ => ?_
        exact mul_le_mul_of_nonneg_right (tBound g ((mem_Icc.mp gMem).2.trans twoA)) (E10 g f)
      _ = (T * P) * ∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A),
          (g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g) := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun g _ => by unfold E1; ring
      _ ≤ (T * P) * ∑ f ∈ n.divisors, gcdSeriesConstant * (f.divisors.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg TNonnegative P0)
        exact sum_le_sum fun f member => gcd_sqrt_reciprocal_sum_le f (2 * A)
          (Nat.pos_of_mem_divisors member)
      _ ≤ (T * P) * ∑ _f ∈ n.divisors, gcdSeriesConstant * T := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg TNonnegative P0)
        exact sum_le_sum fun f member => mul_le_mul_of_nonneg_left
          (tBound _ (Nat.divisor_le member)) gcdSeriesConstant_nonnegative
      _ ≤ (T * P) * (T * (gcdSeriesConstant * T)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg TNonnegative P0)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (tBound n le_rfl)
          (mul_nonneg gcdSeriesConstant_nonnegative TNonnegative)
      _ = _ := by ring
  have secondSum : (∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (g.divisors.card : ℝ) * E2 g f) ≤
      8 * logBudget n * Z := by
    have fSub : n.divisors ⊆ Icc 1 n := fun f member =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors member, Nat.divisor_le member⟩
    have logA : 1 + Real.log ((2 * A : ℕ) : ℝ) ≤ logBudget n := by
      unfold logBudget
      have h1 : Real.log ((2 * A : ℕ) : ℝ) ≤ Real.log ((n : ℕ) : ℝ) := log_natCast_mono twoA
      have h2 : Real.log ((n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast nPositive) (by linarith)
      linarith only [h1, h2]
    calc
      _ ≤ ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors,
          (2 * Z) * ((g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2) := by
        refine sum_le_sum fun g gMem => sum_le_sum fun f fMem => ?_
        have gPos : 0 < g := (mem_Icc.mp gMem).1
        have gReal : (0 : ℝ) < g := by exact_mod_cast gPos
        have sqrtPos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr gReal
        have lcmPos : 0 < g.lcm f := Nat.lcm_pos gPos (Nat.pos_of_mem_divisors fMem)
        have lReal : (0 : ℝ) < ((g.lcm f : ℕ) : ℝ) := by exact_mod_cast lcmPos
        have tau := card_divisors_le_two_sqrt g
        have base : 0 ≤ ((g.gcd f : ℝ) / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * Z :=
          mul_nonneg (by positivity) Z0
        calc
          _ ≤ (2 * Real.sqrt g) *
              (((g.gcd f : ℝ) / (Real.sqrt g * ((g.lcm f : ℕ) : ℝ) ^ 2)) * Z) :=
            mul_le_mul_of_nonneg_right tau base
          _ = _ := by field_simp
      _ = (2 * Z) * ∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A),
          (g.gcd f : ℝ) / ((g.lcm f : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_sum]
      _ ≤ (2 * Z) * (4 * (1 + Real.log ((2 * A : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (gcd_lcm_sum_le n.divisors n (2 * A) fSub)
          (mul_nonneg (by norm_num) Z0)
      _ ≤ (2 * Z) * (4 * logBudget n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logA (by norm_num))
          (mul_nonneg (by norm_num) Z0)
      _ = _ := by ring
  have powerTail : P ≤ 6 * (n : ℝ) ^ (31 / 32 : ℝ) := power_tails_le nPositive aPositive uLower
  calc
    _ = ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (s * (g.divisors.card : ℝ)) *
        ∑ d ∈ Icc 1 M, cutWeight R M g f d * blockEnergy n A U g d := by
      refine sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring
    _ ≤ ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (s * (g.divisors.card : ℝ)) *
        (C * (E1 g f + E2 g f)) :=
      sum_le_sum fun g gMem => sum_le_sum fun f fMem =>
        mul_le_mul_of_nonneg_left (row g f gMem fMem)
          (mul_nonneg sNonnegative (Nat.cast_nonneg _))
    _ = (C * s) * ((∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (g.divisors.card : ℝ) * E1 g f) +
        ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, (g.divisors.card : ℝ) * E2 g f) := by
      rw [← Finset.sum_add_distrib, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib, mul_sum]
      exact sum_congr rfl fun f _ => by ring
    _ ≤ (C * s) * (gcdSeriesConstant * T ^ 3 * P + 8 * logBudget n * Z) :=
      mul_le_mul_of_nonneg_left (add_le_add firstSum secondSum) (mul_nonneg C0 sNonnegative)
    _ ≤ (C * s) * (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
        8 * logBudget n * Z) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C0 sNonnegative)
      have scaled : gcdSeriesConstant * T ^ 3 * P ≤
          gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left powerTail
          (mul_nonneg gcdSeriesConstant_nonnegative (pow_nonneg TNonnegative 3))
      linarith only [scaled]
    _ = _ := by unfold C Z; ring

end CutTail

/-! ### Dyadic decomposition of the primitive near sum -/

section NearDyad

open Finset DyadicMixedB4Scale DyadicMixedB4ArcGeometry DyadicMixedB4EnergyTail
open DyadicMixedB4TailScale DyadicMixedB4BilinearEnergy DyadicMixedB4ModulusAggregate
open DyadicMixedB4BilinearBlock DyadicMixedB4BlockModulus DyadicMixedB4DyadicPartition
open DyadicMixedB4GcdSeries DyadicMixedB4LowBand

/-- The `a`-indices in the dyadic block `k`. -/
def shortIndicesB (n k : ℕ) : Finset ℕ :=
  (Ioc (B1cut n) (B2cut n)).filter (fun a => Nat.log 2 a = k)

/-- The primitive near sum restricted to the dyadic `a`-block `k`. -/
def primitiveDyadSum (n lo hi cap k : ℕ) : ℂ :=
  ∑ p ∈ shortAtoms n lo hi cap, shortWeight p *
    ∑ q ∈ (shortStep p).divisors.filter (fun q => cutoffR n < q),
      primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p)
        (shortHigh n hi p) (Ucut n) (shortIndicesB n k) (fun a => (lowMoebiusWeight (Ucut n) a : ℂ))

theorem primitiveNearSum_eq_sum_dyads (n lo hi cap : ℕ) (nPositive : 0 < n) :
    primitiveNearSum n lo hi cap = ∑ k ∈ dyadicIndices n, primitiveDyadSum n lo hi cap k := by
  let Q (p : ℕ × ℕ) := (shortStep p).divisors.filter (fun q => cutoffR n < q)
  let F (p : ℕ × ℕ) (q k : ℕ) := primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q
    (shortStep p) (shortLow lo p) (shortHigh n hi p) (Ucut n) (shortIndicesB n k)
    (fun a => (lowMoebiusWeight (Ucut n) a : ℂ))
  have each (p : ℕ × ℕ) (q : ℕ) :
      primitiveNearAtom n lo hi cap p q = ∑ k ∈ dyadicIndices n, F p q k := by
    unfold primitiveNearAtom F shortIndicesB primitiveBlock
    exact dyadic_sum_partition _ n
      (fun a member => (mem_Ioc.mp member).2.trans (b2cut_le n nPositive)) _
  calc
    _ = ∑ p ∈ shortAtoms n lo hi cap, shortWeight p * ∑ q ∈ Q p, ∑ k ∈ dyadicIndices n, F p q k := by
      unfold primitiveNearSum
      simp only [each, Q]
    _ = ∑ p ∈ shortAtoms n lo hi cap, ∑ k ∈ dyadicIndices n, shortWeight p * ∑ q ∈ Q p, F p q k := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm, mul_sum]
    _ = _ := sum_comm

/-- Mean-square bound for the band-2 Mobius weights on one gcd fibre of a dyadic block. -/
theorem fibre_weight_l2 (n k q g : ℕ) (nLower : 2 ≤ n) (gMember : g ∈ Icc 1 (2 * dyadicBase k))
    (twoA : 2 * dyadicBase k ≤ n) :
    (∑ a ∈ (shortIndicesB n k).filter (fun a => a.gcd q = g),
      ‖((lowMoebiusWeight (Ucut n) a : ℝ) : ℂ)‖ ^ 2) ≤
      (3 * logBudget n ^ 2 * (g.divisors.card : ℝ)) ^ 2 *
        (((2 * dyadicBase k) / g + 1 : ℕ) : ℝ) := by
  let A := dyadicBase k
  let Y := (2 * A) / g
  have gPositive : 0 < g := (mem_Icc.mp gMember).1
  have nPositive : 0 < n := by omega
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have inclusion : (shortIndicesB n k).filter (fun a => a.gcd q = g) ⊆
      (Icc 1 (2 * A)).filter (fun a => g ∣ a) := by
    intro a member
    obtain ⟨inBlock, gcdExact⟩ := mem_filter.mp member
    obtain ⟨within, logExact⟩ := mem_filter.mp inBlock
    have aPositive : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp within).1
    have range := mem_Ico.mp (mem_dyadicInterval aPositive logExact)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨aPositive, range.2.le⟩, gcdExact ▸ Nat.gcd_dvd_left a q⟩
  have YBound : Y ≤ n := (Nat.div_le_self _ _).trans twoA
  have logY : 1 + Real.log ((Y : ℕ) : ℝ) ≤ logBudget n := by
    unfold logBudget
    have h1 : Real.log ((Y : ℕ) : ℝ) ≤ Real.log ((n : ℕ) : ℝ) := log_natCast_mono YBound
    have h2 : Real.log ((n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast nPositive) (by linarith)
    linarith only [h1, h2]
  have logY0 : 0 ≤ 1 + Real.log ((Y : ℕ) : ℝ) :=
    (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
  have cube : (1 + Real.log ((Y : ℕ) : ℝ)) ^ 3 ≤ 9 * logBudget n ^ 4 := by
    calc
      _ ≤ logBudget n ^ 3 := pow_le_pow_left₀ logY0 logY 3
      _ ≤ logBudget n ^ 4 := pow_le_pow_right₀ BLower (by decide)
      _ ≤ _ := by linarith only [pow_nonneg BNonnegative 4]
  calc
    _ ≤ ∑ a ∈ (shortIndicesB n k).filter (fun a => a.gcd q = g), (a.divisors.card : ℝ) ^ 2 := by
      refine sum_le_sum fun a _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_lowMoebiusWeight_le (Ucut n) a) 2
    _ ≤ ∑ a ∈ (Icc 1 (2 * A)).filter (fun a => g ∣ a), (a.divisors.card : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg inclusion (fun a _ _ => sq_nonneg _)
    _ ≤ (g.divisors.card : ℝ) ^ 2 * (((Y : ℕ) : ℝ) * (1 + Real.log ((Y : ℕ) : ℝ)) ^ 3) :=
      sum_sq_card_divisors_multiples_le g (2 * A) gPositive
    _ ≤ (g.divisors.card : ℝ) ^ 2 * ((((Y + 1 : ℕ)) : ℝ) * (9 * logBudget n ^ 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine mul_le_mul ?_ cube (pow_nonneg logY0 3) (Nat.cast_nonneg _)
      exact_mod_cast Nat.le_succ Y
    _ = _ := by ring

/-- The totient ratio is bounded by the logarithmic budget. -/
theorem totient_budget (n r : ℕ) (nLower : 2 ≤ n) (rPositive : 0 < r) (rBound : r ≤ n) :
    (r : ℝ) ≤ (5 * logBudget n) * (r.totient : ℝ) := by
  have base : (r : ℝ) ≤ (r.totient : ℝ) * ((Nat.log 2 r : ℝ) + 1) := by
    exact_mod_cast le_totient_mul_log r rPositive
  have logBound := natLog_succ_le nLower rBound
  calc
    _ ≤ (r.totient : ℝ) * ((Nat.log 2 r : ℝ) + 1) := base
    _ ≤ (r.totient : ℝ) * (5 * logBudget n) :=
      mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem norm_primitiveDyadSum_le (n lo hi cap k : ℕ) (nLower : 2 ≤ n) {T : ℝ}
    (TNonnegative : 0 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveDyadSum n lo hi cap k‖ ≤
      6144000 * logBudget n ^ 9 *
        (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
          8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ))) := by
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have nPositive : 0 < n := by omega
  have nNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have innerNonnegative : 0 ≤ gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
      8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ)) := by
    have h1 : 0 ≤ gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) :=
      mul_nonneg (mul_nonneg gcdSeriesConstant_nonnegative (pow_nonneg TNonnegative 3))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg nNonneg _))
    have h2 : 0 ≤ 8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ)) := by positivity
    linarith only [h1, h2]
  have constantNonnegative : 0 ≤ 6144000 * logBudget n ^ 9 *
      (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
        8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ))) :=
    mul_nonneg (by positivity) innerNonnegative
  by_cases nonempty : (shortIndicesB n k).Nonempty
  · let A := dyadicBase k
    let U := Ucut n
    let M := bigStep n
    let R := cutoffR n
    let G := Icc 1 (2 * A)
    let D := Icc 1 M
    let s : ℝ := 3 * logBudget n ^ 2
    let S (g : ℕ) : ℝ := s * (g.divisors.card : ℝ)
    let energy (g d : ℕ) : ℝ := S g * blockEnergy n A U g d
    let w (a : ℕ) := (lowMoebiusWeight U a : ℂ)
    let Φ : ℝ := 5 * logBudget n
    let C := Φ * (16 + 24 * Real.log ((n : ℝ) + 1))
    let Q (p : ℕ × ℕ) := (shortStep p).divisors.filter (fun q => R < q)
    let cost := conductorCost G D n.divisors energy
    let W := logBudget n
    have aPositive := dyadicBase_positive k
    have sNonnegative : 0 ≤ s := by unfold s; positivity
    have SNonnegative (g : ℕ) : 0 ≤ S g := mul_nonneg sNonnegative (Nat.cast_nonneg _)
    have ΦNonnegative : 0 ≤ Φ := by unfold Φ; positivity
    have logNonnegative : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])
    have CNonnegative : 0 ≤ C :=
      mul_nonneg ΦNonnegative (add_nonneg (by norm_num : (0 : ℝ) ≤ 16)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) logNonnegative))
    have indicesRange : shortIndicesB n k ⊆ Ico A (2 * A) := by
      intro a member
      obtain ⟨within, equality⟩ := mem_filter.mp member
      exact mem_dyadicInterval ((Nat.zero_le _).trans_lt (mem_Ioc.mp within).1) equality
    have aUpper : A ≤ B2cut n := by
      obtain ⟨a, member⟩ := nonempty
      exact (mem_Ico.mp (indicesRange member)).1.trans (mem_Ioc.mp (mem_filter.mp member).1).2
    have uLower : U < 2 * A := by
      obtain ⟨a, member⟩ := nonempty
      have hUL : U ≤ B1cut n := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ n by exact_mod_cast nPositive) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4))
      exact (hUL.trans_lt (mem_Ioc.mp (mem_filter.mp member).1).1).trans
        (mem_Ico.mp (indicesRange member)).2
    have twoA : 2 * A ≤ n := two_mul_le_of_le_cube_root nLower aUpper
    have mPositive : 0 < M := bigStep_pos n nPositive
    have mBound : M ≤ n := bigStep_le n nPositive
    have radiusUpper : radius M ≤ 1 := by
      have mReal : (1 : ℝ) ≤ M := by exact_mod_cast mPositive
      have mSqPos : 0 < (M : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast mPositive.ne')
      unfold radius
      exact (div_le_one (mul_pos (by norm_num : (0 : ℝ) < 8) mSqPos)).mpr
        ((one_le_pow₀ mReal).trans (le_mul_of_one_le_left mSqPos.le (by norm_num : (1 : ℝ) ≤ 8)))
    have each (p : ℕ × ℕ) (pMember : p ∈ shortAtoms n lo hi cap) (q : ℕ) (qMember : q ∈ Q p) :
        ‖primitiveBlock n M (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p) (shortHigh n hi p)
          U (shortIndicesB n k) w‖ ≤ C / (shortStep p : ℝ) * cost q := by
      obtain ⟨divisor, _⟩ := mem_filter.mp qMember
      obtain ⟨positive, bound⟩ := shortStep_range pMember
      exact norm_primitiveBlock_l2 n M (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p)
        (shortHigh n hi p) U A nPositive aPositive (Nat.pos_of_mem_divisors divisor)
        ((Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors divisor)).trans bound) mBound
        radiusUpper (shortIndicesB n k) indicesRange w S SNonnegative ΦNonnegative
        (fun g gMember => by
          have base := fibre_weight_l2 n k q g nLower gMember twoA
          refine base.trans (le_of_eq ?_)
          unfold S s
          ring)
        (fun r rPositive rBound => totient_budget n r nLower rPositive rBound)
    have WNonnegative : 0 ≤ W := BNonnegative
    have weightBound : ∀ u ∈ Icc 1 M,
        (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W := by
      intro u member
      have uPos : 0 < u := (mem_Icc.mp member).1
      have uLe : u ≤ n := (mem_Icc.mp member).2.trans (bigStep_le n nPositive)
      exact (fibreWeight_le n lo hi cap (mem_Icc.mp member).1).trans (log_le_logBudget uPos uLe)
    have mainBound := sum_weighted_moduli_cut_le (shortAtoms n lo hi cap) shortStep
      (fun p => ‖shortWeight p‖) R M mPositive WNonnegative
      (fun _ member => mem_Icc.mpr (shortStep_range member)) weightBound
      G D n.divisors energy (fun _ member => (mem_Icc.mp member).1)
      (fun _ member => (mem_Icc.mp member).1) (fun _ member => Nat.pos_of_mem_divisors member)
      (fun g _ d _ => mul_nonneg (SNonnegative g) (blockEnergy_nonnegative n A U g d))
    have tailBound := sum_energy_tails_cut_le (M := M) nLower aPositive aUpper uLower mPositive
      mBound TNonnegative sNonnegative divisorBound
    have logPlus : Real.log ((n : ℝ) + 1) ≤ logBudget n :=
      (Real.log_le_log (by positivity) (by linarith)).trans (le_add_of_nonneg_left zero_le_one)
    have CBound : C ≤ 200 * logBudget n ^ 2 := by
      unfold C Φ
      calc
        _ ≤ (5 * logBudget n) * (40 * logBudget n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [logPlus, BLower]
        _ = _ := by ring
    have mLogNonnegative : 0 ≤ 1 + Real.log (M : ℝ) :=
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast mPositive)))
    let tail := ∑ g ∈ G, ∑ d ∈ D, ∑ f ∈ n.divisors, cutWeight R M g f d * energy g d
    have tailNonnegative : 0 ≤ tail :=
      sum_nonneg fun g _ => sum_nonneg fun d _ => sum_nonneg fun f _ =>
        mul_nonneg (cutWeight_nonnegative _ _ _ _ _)
          (mul_nonneg (SNonnegative g) (blockEnergy_nonnegative _ _ _ _ _))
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
      _ ≤ ∑ p ∈ shortAtoms n lo hi cap, ‖shortWeight p‖ * ∑ q ∈ Q p, C / (shortStep p : ℝ) * cost q := by
        refine sum_le_sum fun p member => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (each p member)))
          (norm_nonneg _)
      _ = C * (∑ p ∈ shortAtoms n lo hi cap, (‖shortWeight p‖ / (shortStep p : ℝ)) *
            ∑ q ∈ Q p, cost q) := by
        conv_rhs => rw [mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [← mul_sum]
        ring
      _ ≤ C * ((W * (1 + Real.log (M : ℝ))) * tail) :=
        mul_le_mul_of_nonneg_left mainBound CNonnegative
      _ ≤ (200 * logBudget n ^ 2) * ((W * logBudget n) *
          (10240 * logBudget n ^ 3 * s *
            (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
              8 * logBudget n * (Real.sqrt n * (M : ℝ))))) := by
        apply mul_le_mul CBound _ (mul_nonneg (mul_nonneg WNonnegative mLogNonnegative)
          tailNonnegative) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left logStep WNonnegative) tailBound
          tailNonnegative (mul_nonneg WNonnegative BNonnegative)
      _ = _ := by unfold W s M; ring
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [primitiveDyadSum, empty, primitiveBlock, constantNonnegative]

theorem norm_primitiveNearSum_le (n lo hi cap : ℕ) (nLower : 2 ≤ n) {T : ℝ}
    (TNonnegative : 0 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖primitiveNearSum n lo hi cap‖ ≤
      30720000 * logBudget n ^ 10 *
        (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
          8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ))) := by
  let C := 6144000 * logBudget n ^ 9 *
    (gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) +
      8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ)))
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have nNonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have CNonnegative : 0 ≤ C := by
    have h1 : 0 ≤ gcdSeriesConstant * T ^ 3 * (6 * (n : ℝ) ^ (31 / 32 : ℝ)) :=
      mul_nonneg (mul_nonneg gcdSeriesConstant_nonnegative (pow_nonneg TNonnegative 3))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg nNonneg _))
    have h2 : 0 ≤ 8 * logBudget n * (Real.sqrt n * (bigStep n : ℝ)) := by positivity
    exact mul_nonneg (by positivity) (by linarith only [h1, h2])
  rw [primitiveNearSum_eq_sum_dyads n lo hi cap (by omega)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ dyadicIndices n, C :=
      sum_le_sum fun k _ => norm_primitiveDyadSum_le n lo hi cap k nLower TNonnegative divisorBound
    _ = ((Nat.log 2 n : ℝ) + 1) * C := by simp [dyadicIndices, nsmul_eq_mul]
    _ ≤ (5 * logBudget n) * C := mul_le_mul_of_nonneg_right (natLog_succ_le nLower le_rfl) CNonnegative
    _ = _ := by unfold C; ring

end NearDyad

/-! ### Scale facts for the cap `sqrt n / log^64 (n + 2)` -/

section Scale3

open Filter Topology DyadicMixedB4ArcGeometry DyadicMixedB4Scale

/-- Every fixed power of `log (n + 2)` is eventually below any fixed multiple of a positive power
of `n`. -/
theorem eventually_log_pow_le (k : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 2) ^ k ≤ c * (n : ℝ) ^ δ := by
  have limit : Tendsto (fun n : ℕ => (Real.log n) ^ k / (n : ℝ) ^ δ) atTop (𝓝 0) := by
    have asymptotic := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Function.comp_def] using
      asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have cPos : 0 < c / 2 ^ k := by positivity
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const cPos] with n hn small
  have nLower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nPositive : (0 : ℝ) < n := by linarith only [nLower]
  have big : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [nLower])
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logSquare := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) big
  rw [Real.log_pow] at logSquare
  norm_num at logSquare
  have logNonneg : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith only [nLower])
  have powPos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos nPositive _
  have divided := (div_lt_iff₀ powPos).mp small
  calc Real.log ((n : ℝ) + 2) ^ k ≤ (2 * Real.log n) ^ k := pow_le_pow_left₀ logNonneg logSquare k
    _ = 2 ^ k * Real.log n ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (c / 2 ^ k * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left divided.le (by positivity)
    _ = c * (n : ℝ) ^ δ := by field_simp

/-- The 64th power of `log (n + 2)` is eventually below any fixed multiple of a positive power. -/
theorem eventually_logPow_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, logPow n ≤ c * (n : ℝ) ^ δ := by
  filter_upwards [eventually_log_pow_le 64 hδ hc] with n hn
  rw [logPow_def]
  exact hn

theorem rawStep_real_le (n : ℕ) : (rawStep n : ℝ) ≤ Real.sqrt n / logPow n := by
  rw [rawStep_eq]
  exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (logPow_nonneg n))

/-- The working cap is at most `sqrt n`. -/
theorem bigStep_real_le_sqrt (n : ℕ) (hn : 0 < n) : (bigStep n : ℝ) ≤ Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt hn1
  have raw : (rawStep n : ℝ) ≤ Real.sqrt n :=
    (rawStep_real_le n).trans (div_le_self (Real.sqrt_nonneg _) (one_le_logPow n hn))
  unfold bigStep
  rw [Nat.cast_max]
  exact max_le (by simpa using one) raw

/-- `sqrt n * M(n) ≤ n / log^64 (n + 2)` once the raw cap is positive. -/
theorem sqrt_mul_bigStep_le (n : ℕ) (h : 1 ≤ rawStep n) :
    Real.sqrt n * (bigStep n : ℝ) ≤ (n : ℝ) / logPow n := by
  rw [bigStep_eq n h]
  calc Real.sqrt n * (rawStep n : ℝ)
      ≤ Real.sqrt n * (Real.sqrt n / logPow n) :=
        mul_le_mul_of_nonneg_left (rawStep_real_le n) (Real.sqrt_nonneg _)
    _ = (n : ℝ) / logPow n := by
        rw [← mul_div_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Lower bound for the working cap once the raw cap is positive. -/
theorem bigStep_real_ge (n : ℕ) (h : 1 ≤ rawStep n) :
    Real.sqrt n / logPow n / 2 ≤ (bigStep n : ℝ) := by
  rw [bigStep_eq n h, rawStep_eq]
  have floorOne : (1 : ℕ) ≤ ⌊Real.sqrt n / logPow n⌋₊ := by
    rw [← rawStep_eq]
    exact h
  have one : 1 ≤ Real.sqrt n / logPow n := by
    have real := (Nat.le_floor_iff' (by norm_num : (1 : ℕ) ≠ 0)).mp floorOne
    simpa using real
  exact floor_half_le one

/-- Eventually the raw cap is positive. -/
theorem eventually_rawStep_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ rawStep n := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_logPow_le (δ := 1 / 2) (c := 1) (by norm_num) one_pos] with n hn hlog
  have hpos := logPow_pos n hn
  rw [rawStep_eq]
  apply Nat.le_floor
  rw [Nat.cast_one, le_div_iff₀ hpos, one_mul, Real.sqrt_eq_rpow]
  simpa using hlog

/-- Eventually `B2(n) ≤ M(n)`. -/
theorem eventually_B2cut_le_bigStep : ∀ᶠ n : ℕ in atTop, B2cut n ≤ bigStep n := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_logPow_le (δ := 1 / 6) (c := 1) (by norm_num) one_pos] with n hn hlog
  have nPos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := logPow_pos n hn
  have raw : B2cut n ≤ rawStep n := by
    rw [rawStep_eq]
    unfold B2cut
    apply Nat.floor_mono
    rw [le_div_iff₀ hpos, Real.sqrt_eq_rpow]
    calc (n : ℝ) ^ (1 / 3 : ℝ) * logPow n
        ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (1 * (n : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [one_mul, ← Real.rpow_add nPos]
          norm_num
  exact raw.trans (le_max_right _ _)

/-- Eventually the arc-width condition holds: `4 * H(n) * M(n) ≤ n`. -/
theorem eventually_width_bigStep : ∀ᶠ n : ℕ in atTop, 4 * Hcut n * bigStep n ≤ n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_log_pow_le 2 (δ := 1 / 6) (c := 1 / 16384) (by norm_num) (by norm_num)]
    with n hn hlog
  have nPositive : 0 < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast nPositive
  have b2Upper : ((B2cut n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have mUpper : ((bigStep n : ℕ) : ℝ) ≤ Real.sqrt n := bigStep_real_le_sqrt n nPositive
  have logUpper : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ 4 * Real.log n := log2_le_four_log n hn
  have logn : Real.log n ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log nPos (by linarith)
  have lognNonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have logSq : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤ 16 * Real.log ((n : ℝ) + 2) ^ 2 := by
    calc ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤ (4 * Real.log n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) logUpper 2
      _ = 16 * Real.log n ^ 2 := by ring
      _ ≤ 16 * Real.log ((n : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lognNonneg logn 2) (by norm_num)
  have hkey : 16384 * Real.log ((n : ℝ) + 2) ^ 2 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    linarith only [hlog]
  have hp : (n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add nPos, ← Real.rpow_add nPos]
    norm_num
  have hreal : (4 : ℝ) * (Hcut n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) := by
    calc (4 : ℝ) * (Hcut n : ℝ) * (bigStep n : ℝ)
        = 1024 * (((B2cut n : ℕ) : ℝ) * (((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2)) *
            ((bigStep n : ℕ) : ℝ) := by
          unfold Hcut
          push_cast
          ring
      _ ≤ 1024 * ((n : ℝ) ^ (1 / 3 : ℝ) * (16 * Real.log ((n : ℝ) + 2) ^ 2)) * Real.sqrt n := by
          gcongr
      _ = ((n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n) * (16384 * Real.log ((n : ℝ) + 2) ^ 2) := by ring
      _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = (n : ℝ) := hp
  exact_mod_cast hreal

/-- Eventually the cover condition holds: `R(n) * n * radius (M n) ≤ H(n)`. -/
theorem eventually_cover_bigStep : ∀ᶠ n : ℕ in atTop,
    (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n := by
  filter_upwards [eventually_ge_atTop 65536, eventually_rawStep_pos,
    eventually_logPow_le (δ := 1 / 9) (c := 16) (by norm_num) (by norm_num)]
    with n hn hraw hlog
  have nPositive : 0 < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℕ) ≤ n from by omega)
  have lpPos := logPow_pos n nPositive
  have lower := bigStep_real_ge n hraw
  have rootPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr nPos
  have mPos : (0 : ℝ) < (bigStep n : ℝ) := by
    exact_mod_cast bigStep_pos n nPositive
  have hMsq : (n : ℝ) ≤ 4 * (logPow n ^ 2 * (bigStep n : ℝ) ^ 2) := by
    have squared := pow_le_pow_left₀ (by positivity) lower 2
    have expand : (Real.sqrt n / logPow n / 2) ^ 2 = (n : ℝ) / (logPow n ^ 2 * 4) := by
      rw [div_pow, div_pow, Real.sq_sqrt nPos.le, div_div]
      norm_num
    rw [expand, div_le_iff₀ (by positivity)] at squared
    linarith only [squared]
  have hrad : radius (bigStep n) ≤ logPow n ^ 2 / (2 * (n : ℝ)) := by
    unfold radius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hMsq]
  have rUpper : ((cutoffR n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le (by positivity)
  have hsplit : (n : ℝ) ^ (1 / 9 : ℝ) * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul nPos.le, ← Real.rpow_add nPos]
    norm_num
  have lpSq : logPow n ^ 2 ≤ 256 * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 := by
    calc logPow n ^ 2 ≤ (16 * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 := pow_le_pow_left₀ lpPos.le hlog 2
      _ = _ := by ring
  have hB2 : ((n : ℝ) ^ (1 / 3 : ℝ)) / 2 ≤ (B2cut n : ℝ) :=
    floor_half_le (Real.one_le_rpow nReal (by norm_num))
  have hlogN : ((1 : ℝ) : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n + 2)
  have hlogsq : (1 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hlogN 2
    rwa [show ((1 : ℝ)) ^ 2 = 1 from by norm_num] at h
  have radNonneg : 0 ≤ radius (bigStep n) := by unfold radius; positivity
  calc (cutoffR n : ℝ) * n * radius (bigStep n)
      ≤ (n : ℝ) ^ (1 / 9 : ℝ) * n * (logPow n ^ 2 / (2 * (n : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right rUpper (Nat.cast_nonneg _)) hrad
          radNonneg (by positivity)
    _ = (n : ℝ) ^ (1 / 9 : ℝ) * logPow n ^ 2 / 2 := by
        field_simp
    _ ≤ (n : ℝ) ^ (1 / 9 : ℝ) * (256 * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ 2) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left lpSq (by positivity)
    _ = 128 * ((n : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [← hsplit]
        ring
    _ ≤ Hcut n := by
        unfold Hcut
        push_cast
        calc 128 * ((n : ℝ) ^ (1 / 3 : ℝ))
            = 256 * (((n : ℝ) ^ (1 / 3 : ℝ)) / 2) * 1 := by ring
          _ ≤ 256 * ((B2cut n : ℕ) : ℝ) * 1 := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hB2 (by norm_num)) (by norm_num)
          _ ≤ 256 * ((B2cut n : ℕ) : ℝ) * (((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2) := by
                refine mul_le_mul_of_nonneg_left hlogsq (by positivity)

/-- Eventually `n / M(n) ≤ 2 n^(3/4)`. -/
theorem eventually_div_bigStep : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) / (bigStep n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_rawStep_pos,
    eventually_logPow_le (δ := 1 / 4) (c := 1) (by norm_num) one_pos] with n hn hraw hlog
  have nPos : (0 : ℝ) < n := by exact_mod_cast hn
  have lpPos := logPow_pos n hn
  have lower := bigStep_real_ge n hraw
  have mPos : (0 : ℝ) < (bigStep n : ℝ) := by exact_mod_cast bigStep_pos n hn
  have quarterPos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos nPos _
  have rootSplit : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add nPos]
    norm_num
  have whole : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add nPos]
    norm_num
  have hlog' : logPow n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by simpa using hlog
  have step : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n / logPow n := by
    rw [le_div_iff₀ lpPos, rootSplit]
    exact mul_le_mul_of_nonneg_left hlog' quarterPos.le
  rw [div_le_iff₀ mPos]
  calc (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := whole.symm
    _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (Real.sqrt n / logPow n) :=
        mul_le_mul_of_nonneg_left step (by positivity)
    _ = 2 * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.sqrt n / logPow n / 2) := by ring
    _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) * (bigStep n : ℝ) :=
        mul_le_mul_of_nonneg_left lower (by positivity)

/-- `B2(n) * M(n) ≤ n^(31/32)`. -/
theorem B2cut_mul_bigStep_le (n : ℕ) (hn : 0 < n) :
    (B2cut n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) ^ (31 / 32 : ℝ) := by
  have nPos : (0 : ℝ) < n := by exact_mod_cast hn
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (B2cut n : ℝ) * (bigStep n : ℝ)
      ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt n :=
        mul_le_mul (Nat.floor_le (by positivity)) (bigStep_real_le_sqrt n hn)
          (Nat.cast_nonneg _) (by positivity)
    _ = (n : ℝ) ^ (5 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add nPos]
        norm_num
    _ ≤ (n : ℝ) ^ (31 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le nReal (by norm_num)

end Scale3

/-! ### Numeric budgets -/

section Budgets

open Filter Topology DyadicMixedB4Scale DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4ArcGeometry DyadicMixedB4DivisorGrowth DyadicMixedB4LowBand

/-- Scale of the terms with a power saving. -/
def powScale (n : ℕ) (T : ℝ) : ℝ := T ^ 4 * logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ)

/-- Scale of the terms that only save a power of the logarithm. -/
def logScale (n : ℕ) : ℝ := logBudget n ^ 11 * (Real.sqrt n * (bigStep n : ℝ))

theorem powScale_nonnegative (n : ℕ) {T : ℝ} (TNonnegative : 0 ≤ T) : 0 ≤ powScale n T := by
  unfold powScale
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  positivity

theorem logScale_nonnegative (n : ℕ) : 0 ≤ logScale n := by
  unfold logScale
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  positivity

def outsideScaleB (n : ℕ) : ℝ := (bigStep n : ℝ) / Real.sqrt n

theorem bigStep_real_positive (n : ℕ) (nPositive : 0 < n) : (0 : ℝ) < bigStep n := by
  exact_mod_cast bigStep_pos n nPositive

theorem outsideScaleB_positive (n : ℕ) (nPositive : 0 < n) : 0 < outsideScaleB n :=
  div_pos (bigStep_real_positive n nPositive) (Real.sqrt_pos_of_pos (by exact_mod_cast nPositive))

theorem one_add_log_bigStep_le (n : ℕ) (nPositive : 0 < n) :
    1 + Real.log ((bigStep n : ℕ) : ℝ) ≤ logBudget n := by
  unfold logBudget
  have mReal : (0 : ℝ) < bigStep n := by exact_mod_cast bigStep_pos n nPositive
  have mUpper : (bigStep n : ℝ) ≤ (n : ℝ) + 2 := by
    have h := bigStep_le n nPositive
    exact_mod_cast (by omega : bigStep n ≤ n + 2)
  exact add_le_add_right (Real.log_le_log mReal mUpper) 1

/-- Pointwise bound for the band-2 coefficient by `τ(m) * log n`. -/
theorem abs_lowBandCoefficient_le_card_mul_log (U L B m n : ℕ) (mPositive : 0 < m)
    (mBound : m ≤ n) :
    |lowBandCoefficient U L B m| ≤ (m.divisors.card : ℝ) * Real.log n := by
  have logMono : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast mPositive) (by exact_mod_cast mBound)
  have cardMono (a : ℕ) (member : a ∈ m.divisors) :
      (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    have sub : a.divisors ⊆ m.divisors :=
      Nat.divisors_subset_of_dvd mPositive.ne' (Nat.dvd_of_mem_divisors member)
    exact_mod_cast Finset.card_le_card sub
  have bound : ‖lowBandCoefficient U L B m‖ ≤ (m.divisors.card : ℝ) * Real.log n := by
    unfold lowBandCoefficient
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m / a),
          (m.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt (m / a) := by
        refine Finset.sum_le_sum fun a member => ?_
        have inDivisors : a ∈ m.divisors := (Finset.mem_filter.mp member).1
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_right
          ((abs_lowMoebiusWeight_le U a).trans (cardMono a inDivisors))
          ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ a ∈ m.divisors, (m.divisors.card : ℝ) * ArithmeticFunction.vonMangoldt (m / a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
      _ = (m.divisors.card : ℝ) * ∑ a ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / a) := by
        rw [Finset.mul_sum]
      _ = (m.divisors.card : ℝ) * Real.log m := by
        rw [Nat.sum_div_divisors m (fun b => ArithmeticFunction.vonMangoldt b),
          ArithmeticFunction.vonMangoldt_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left logMono (Nat.cast_nonneg _)
  simpa only [Real.norm_eq_abs] using bound

/-- Mean square of the band-2 coefficients: `∑ |P(m)|^2 ≤ n * logBudget^5`. -/
theorem band_two_mean_square (n : ℕ) (nPositive : 0 < n) :
    (∑ m ∈ Finset.range (n + 1), ‖bandTwo n m‖ ^ 2) ≤ (n : ℝ) * logBudget n ^ 5 := by
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have logN : Real.log (n : ℝ) ≤ logBudget n := log_le_logBudget nPositive le_rfl
  have logNonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have logPlus : 1 + Real.log (n : ℝ) ≤ logBudget n := by
    unfold logBudget
    have h : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast nPositive) (by linarith)
    linarith only [h]
  have partition : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have zeroTerm : ‖bandTwo n 0‖ ^ 2 = 0 := by
    unfold bandTwo lowBandCoefficient
    simp
  rw [partition, Finset.sum_insert (by simp), zeroTerm, zero_add]
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 n, ((m.divisors.card : ℝ) ^ 2 * logBudget n ^ 2) := by
      refine Finset.sum_le_sum fun m member => ?_
      obtain ⟨mPos, mLe⟩ := Finset.mem_Icc.mp member
      have point : ‖bandTwo n m‖ ≤ (m.divisors.card : ℝ) * logBudget n := by
        unfold bandTwo
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lowBandCoefficient_le_card_mul_log (Ucut n) (B1cut n) (B2cut n) m n mPos mLe).trans
          (mul_le_mul_of_nonneg_left logN (Nat.cast_nonneg _))
      calc
        _ ≤ ((m.divisors.card : ℝ) * logBudget n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) point 2
        _ = _ := by ring
    _ = (∑ m ∈ Finset.Icc 1 n, (m.divisors.card : ℝ) ^ 2) * logBudget n ^ 2 := by
      rw [Finset.sum_mul]
    _ ≤ ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) * logBudget n ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_card_divisors_sq_le n) (by positivity)
    _ ≤ ((n : ℝ) * logBudget n ^ 3) * logBudget n ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [logNonneg]) logPlus 3) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem outside_budget_le (n : ℕ) (nPositive : 0 < n) :
    (1 / 2) * (outsideScaleB n * ((n : ℝ) * logBudget n ^ 5) +
      (outsideScaleB n)⁻¹ * (128 * logBudget n ^ 2 * (((bigStep n : ℕ) : ℝ) ^ 2 * logBudget n ^ 2 +
        (radius (bigStep n))⁻¹ * (1 + Real.log ((bigStep n : ℕ) : ℝ)) ^ 3))) ≤
      577 * logScale n := by
  let B := logBudget n
  let M := ((bigStep n : ℕ) : ℝ)
  let S := outsideScaleB n
  have mPositive : 0 < M := bigStep_real_positive n nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have root : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos nReal
  have SPositive : 0 < S := outsideScaleB_positive n nPositive
  have BLower : 1 ≤ B := one_le_logBudget n
  have BNonnegative : 0 ≤ B := zero_le_one.trans BLower
  have HNonnegative : 0 ≤ 1 + Real.log M := by
    refine add_nonneg zero_le_one (Real.log_nonneg ?_)
    show 1 ≤ ((bigStep n : ℕ) : ℝ)
    exact_mod_cast bigStep_pos n nPositive
  have radiusInv : (radius (bigStep n))⁻¹ = 8 * M ^ 2 := by
    unfold radius M
    rw [one_div, inv_inv]
  have nDivSqrt : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
    apply (div_eq_iff root.ne').mpr
    rw [← pow_two, Real.sq_sqrt nReal.le]
  have first : S * ((n : ℝ) * B ^ 5) = Real.sqrt n * M * B ^ 5 := by
    change (M / Real.sqrt n) * ((n : ℝ) * B ^ 5) = _
    calc
      _ = ((n : ℝ) / Real.sqrt n) * M * B ^ 5 := by ring
      _ = _ := by rw [nDivSqrt]
  have inner : M ^ 2 * B ^ 2 + (radius (bigStep n))⁻¹ * (1 + Real.log M) ^ 3 ≤
      9 * M ^ 2 * B ^ 3 := by
    rw [radiusInv]
    calc
      _ ≤ M ^ 2 * B ^ 3 + (8 * M ^ 2) * B ^ 3 :=
        (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ BLower (by decide : 2 ≤ 3))
          (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ HNonnegative
            (one_add_log_bigStep_le n nPositive) 3) (by positivity)))
      _ = _ := by ring
  have second : S⁻¹ * (128 * B ^ 2 * (M ^ 2 * B ^ 2 + (radius (bigStep n))⁻¹ *
      (1 + Real.log M) ^ 3)) ≤ 1152 * Real.sqrt n * M * B ^ 5 := by
    calc
      _ ≤ S⁻¹ * (128 * B ^ 2 * (9 * M ^ 2 * B ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)
      _ = _ := by
        change (M / Real.sqrt n)⁻¹ * _ = _
        rw [inv_div]
        field_simp
        ring
  have scale0 : 0 ≤ Real.sqrt n * M * B ^ 5 := by positivity
  have pow511 : B ^ 5 ≤ B ^ 11 := pow_le_pow_right₀ BLower (by decide)
  calc
    _ ≤ (1 / 2) * (Real.sqrt n * M * B ^ 5 + 1152 * Real.sqrt n * M * B ^ 5) := by
      rw [first]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl second) (by norm_num)
    _ ≤ 577 * (Real.sqrt n * M * B ^ 5) := by linarith only [scale0]
    _ ≤ 577 * (Real.sqrt n * M * B ^ 11) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left pow511 (by positivity)
    _ = 577 * logScale n := by unfold logScale B M; ring

theorem smoothing_budget_le (n : ℕ) (nPositive : 0 < n)
    (hDiv : (n : ℝ) / (bigStep n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ)) {T : ℝ} (TLower : 1 ≤ T) :
    ((T ^ 2 * logBudget n) * (2 * Real.pi * (2 * radius (bigStep n))) * T ^ 2 * (2 * (n : ℝ))) *
      ((bigStep n : ℝ) * logBudget n) ≤ 8 * powScale n T := by
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have mPositive : 0 < bigStep n := bigStep_pos n nPositive
  have mNe : (bigStep n : ℝ) ≠ 0 := by exact_mod_cast mPositive.ne'
  have mSqNe : ((bigStep n : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 mNe
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have step1 : Real.pi * T ^ 4 * logBudget n ^ 2 * ((n : ℝ) / (bigStep n : ℝ)) ≤
      4 * T ^ 4 * logBudget n ^ 10 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity))
      (pow_le_pow_right₀ BLower (by decide : 2 ≤ 10)) (by positivity) (by positivity)) hDiv
      (by positivity) (by positivity)
  calc
    _ = Real.pi * T ^ 4 * logBudget n ^ 2 * ((n : ℝ) / (bigStep n : ℝ)) := by
      unfold radius
      field_simp
      ring
    _ ≤ 4 * T ^ 4 * logBudget n ^ 10 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) := step1
    _ = 8 * (T ^ 4 * logBudget n ^ 10 * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
    _ ≤ 8 * (T ^ 4 * logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by positivity)
    _ = 8 * powScale n T := by unfold powScale; ring

theorem primitive_replacement_budget_le (n : ℕ) (nLower : 2 ≤ n) {T : ℝ} (TLower : 1 ≤ T) :
    (16 * (B2cut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
      ((bigStep n : ℝ) * logBudget n) ≤ 160 * powScale n T := by
  have nPositive : 0 < n := by omega
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nRealLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg nRealLower
  have length : (B2cut n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) ^ (31 / 32 : ℝ) :=
    B2cut_mul_bigStep_le n nPositive
  have tPow : T ^ 3 * (1 + T) ≤ 2 * T ^ 4 := by
    calc
      _ ≤ T ^ 3 * (2 * T) := mul_le_mul_of_nonneg_left (by linarith only [TLower]) (by positivity)
      _ = _ := by ring
  have lPow : (Nat.log 2 n : ℝ) * Real.log n * logBudget n ≤ 5 * logBudget n ^ 3 := by
    have h : (Nat.log 2 n : ℝ) ≤ 5 * logBudget n := by
      linarith only [natLog_succ_le nLower (le_refl n)]
    calc
      _ ≤ (5 * logBudget n) * logBudget n * logBudget n := mul_le_mul_of_nonneg_right
        (mul_le_mul h (log_le_logBudget nPositive le_rfl) logNonnegative (by positivity))
        BNonnegative
      _ = 5 * logBudget n ^ 3 := by ring
  have hB : logBudget n ^ 3 ≤ logBudget n ^ 10 := pow_le_pow_right₀ BLower (by decide : 3 ≤ 10)
  have hn : 0 ≤ (n : ℝ) ^ (31 / 32 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc
    _ = 16 * ((B2cut n : ℝ) * (bigStep n : ℝ)) * (T ^ 3 * (1 + T)) *
        ((Nat.log 2 n : ℝ) * Real.log n * logBudget n) := by ring
    _ ≤ 16 * (n : ℝ) ^ (31 / 32 : ℝ) * (2 * T ^ 4) * (5 * logBudget n ^ 3) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left length (by norm_num)) tPow
        (by positivity) (by positivity)) lPow (by positivity) (by positivity)
    _ = 160 * (T ^ 4 * (logBudget n ^ 3 * (n : ℝ) ^ (31 / 32 : ℝ))) := by ring
    _ ≤ 160 * (T ^ 4 * (logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hn) (by positivity)
    _ = 160 * powScale n T := by unfold powScale; ring

/-- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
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

theorem eventually_powScale_le {C e : ℝ} (CNonnegative : 0 ≤ C) (ePositive : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      C * powScale n T ≤ e * (n : ℝ) := by
  obtain ⟨D, DLower, estimate⟩ := divisor_envelope
  let P := C * D ^ 4
  have DNonnegative : 0 ≤ D := zero_le_one.trans DLower
  have limit : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(57 / 2048) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 57 / 2048)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have scaledLimit : Tendsto (fun n : ℕ => P * (n : ℝ) ^ (-(57 / 2048) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul limit
  filter_upwards [eventually_ge_atTop 1, eventually_log_budget_le,
    scaledLimit.eventually_lt_const ePositive] with n nLower logBound small
  let X := (n : ℝ) ^ (1 / 4096 : ℝ)
  let T := D * X
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast nLower
  have nPositive : (0 : ℝ) < n := zero_lt_one.trans_le nOne
  have XLower : 1 ≤ X := Real.one_le_rpow nOne (by norm_num)
  have TLower : 1 ≤ T := one_le_mul_of_one_le_of_one_le DLower XLower
  refine ⟨T, TLower, fun m upper => estimate n m upper, ?_⟩
  calc
    _ ≤ C * (T ^ 4 * X ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ)) := by
      unfold powScale
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n))
          logBound 10) (by positivity)) (by positivity)) CNonnegative
    _ = P * (X ^ 14 * (n : ℝ) ^ (31 / 32 : ℝ)) := by unfold T P; ring
    _ = P * (n : ℝ) ^ (1991 / 2048 : ℝ) := by
      unfold X
      rw [← Real.rpow_natCast, ← Real.rpow_mul nPositive.le, ← Real.rpow_add nPositive]
      norm_num
    _ = (P * (n : ℝ) ^ (-(57 / 2048) : ℝ)) * (n : ℝ) := by
      calc
        _ = P * ((n : ℝ) ^ (-(57 / 2048) : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add nPositive]
          norm_num
        _ = _ := by rw [Real.rpow_one]; unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le nPositive.le

theorem eventually_logScale_le {C e : ℝ} (CNonnegative : 0 ≤ C) (ePositive : 0 < e) :
    ∀ᶠ n : ℕ in atTop, C * logScale n ≤ e * (n : ℝ) := by
  let K : ℝ := C * 2048 / e
  filter_upwards [eventually_ge_atTop 1, eventually_rawStep_pos,
    eventually_ge_atTop ⌈Real.exp K⌉₊] with n hn hraw hbig
  have nPositive : 0 < n := hn
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have hL1 : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two n nPositive
  have LPos : 0 < Real.log ((n : ℝ) + 2) := lt_of_lt_of_le one_pos hL1
  have hLK : K ≤ Real.log ((n : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp K ≤ (⌈Real.exp K⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp K⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
    linarith only [h1, h2]
  have hB : logBudget n ≤ 2 * Real.log ((n : ℝ) + 2) := by
    unfold logBudget
    linarith only [hL1]
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hB11 : logBudget n ^ 11 ≤ 2048 * Real.log ((n : ℝ) + 2) ^ 11 := by
    calc
      _ ≤ (2 * Real.log ((n : ℝ) + 2)) ^ 11 := pow_le_pow_left₀ B0 hB 11
      _ = _ := by ring
  have lpPos := logPow_pos n nPositive
  have lpLower : Real.log ((n : ℝ) + 2) ^ 12 ≤ logPow n := by
    rw [logPow_def]
    exact pow_le_pow_right₀ hL1 (by norm_num)
  have hZ := sqrt_mul_bigStep_le n hraw
  have Z0 : 0 ≤ Real.sqrt n * (bigStep n : ℝ) := by positivity
  have L11 : 0 ≤ Real.log ((n : ℝ) + 2) ^ 11 := by positivity
  have ratio : Real.log ((n : ℝ) + 2) ^ 11 * ((n : ℝ) / logPow n) ≤
      (n : ℝ) / Real.log ((n : ℝ) + 2) := by
    rw [le_div_iff₀ LPos]
    have target : Real.log ((n : ℝ) + 2) ^ 11 * ((n : ℝ) / logPow n) * Real.log ((n : ℝ) + 2) =
        (n : ℝ) * (Real.log ((n : ℝ) + 2) ^ 12 / logPow n) := by ring
    rw [target]
    have frac : Real.log ((n : ℝ) + 2) ^ 12 / logPow n ≤ 1 := (div_le_one lpPos).mpr lpLower
    calc
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left frac nReal.le
      _ = _ := mul_one _
  have hCe : C * 2048 ≤ e * Real.log ((n : ℝ) + 2) := by
    have h2 : C * 2048 ≤ K * e := by
      unfold K
      rw [div_mul_cancel₀ _ ePositive.ne']
    have h3 : K * e ≤ Real.log ((n : ℝ) + 2) * e := mul_le_mul_of_nonneg_right hLK ePositive.le
    linarith only [h2, h3]
  calc
    _ = C * (logBudget n ^ 11 * (Real.sqrt n * (bigStep n : ℝ))) := rfl
    _ ≤ C * ((2048 * Real.log ((n : ℝ) + 2) ^ 11) * ((n : ℝ) / logPow n)) := by
      refine mul_le_mul_of_nonneg_left ?_ CNonnegative
      exact mul_le_mul hB11 hZ Z0 (by positivity)
    _ = (C * 2048) * (Real.log ((n : ℝ) + 2) ^ 11 * ((n : ℝ) / logPow n)) := by ring
    _ ≤ (C * 2048) * ((n : ℝ) / Real.log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left ratio (by positivity)
    _ ≤ (e * Real.log ((n : ℝ) + 2)) * ((n : ℝ) / Real.log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right hCe (by positivity)
    _ = _ := by field_simp

end Budgets

/-! ### Final assembly -/

section Finish

open Filter Finset DyadicMixedB4Scale DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4LowBand DyadicMixedB4BilinearEnergy DyadicMixedB4GcdSeries
open DyadicMixedB4ArcGeometry

def powConstant : ℝ := 168 + 184320000 * gcdSeriesConstant

theorem powConstant_nonnegative : 0 ≤ powConstant :=
  (add_nonneg (by norm_num) (mul_nonneg (by norm_num) gcdSeriesConstant_nonnegative))

theorem norm_deepIntegral_le (n lo hi cap : ℕ) (nLower : 2 ≤ n) (hB : B2cut n ≤ bigStep n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    (hDiv : (n : ℝ) / (bigStep n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ))
    {T : ℝ} (TLower : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖deepIntegral n lo hi cap‖ ≤ powConstant * powScale n T + 245760577 * logScale n := by
  let A := T ^ 2 * logBudget n
  let W := logBudget n
  have nPositive : 0 < n := by omega
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have ANonnegative : 0 ≤ A := mul_nonneg (sq_nonneg _) BNonnegative
  have WNonnegative : 0 ≤ W := BNonnegative
  have aBound (m : ℕ) (membership : m ∈ range (n + 1)) : ‖bandTwo n m‖ ≤ A := by
    have mBound : m ≤ n := Nat.le_of_lt_succ (mem_range.mp membership)
    unfold bandTwo A
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lowBandCoefficient_le (Ucut n) (B1cut n) (B2cut n) m n mBound nPositive).trans
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (divisorBound m mBound) 2)
        (log_le_logBudget nPositive le_rfl) (Real.log_nonneg (by exact_mod_cast nPositive))
        (sq_nonneg _))
  have wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W := by
    intro u member
    have uPos : 0 < u := (mem_Icc.mp member).1
    have uLe : u ≤ n := (mem_Icc.mp member).2.trans (bigStep_le n nPositive)
    exact (fibreWeight_le n lo hi cap (mem_Icc.mp member).1).trans (log_le_logBudget uPos uLe)
  have far := (norm_outsideSum_le n lo hi cap nPositive (outsideScaleB_positive n nPositive)
    WNonnegative (band_two_mean_square n nPositive) wBound).trans (outside_budget_le n nPositive)
  have smooth := (norm_nearSum_replacement_le n lo hi cap nPositive ANonnegative TNonnegative
    aBound divisorBound wBound).trans (smoothing_budget_le n nPositive hDiv TLower)
  have primitive := (norm_smoothedNearSum_sub_primitive_le n lo hi cap nPositive TNonnegative
    divisorBound wBound).trans (primitive_replacement_budget_le n nLower TLower)
  have mainRaw := norm_primitiveNearSum_le n lo hi cap nLower TNonnegative divisorBound
  have nPow0 : 0 ≤ (n : ℝ) ^ (31 / 32 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have cube : T ^ 3 * (logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ)) ≤ powScale n T := by
    unfold powScale
    calc
      _ ≤ T ^ 4 * (logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ TLower (by decide : 3 ≤ 4)) (by positivity)
      _ = _ := by ring
  have main : ‖primitiveNearSum n lo hi cap‖ ≤
      (184320000 * gcdSeriesConstant) * powScale n T + 245760000 * logScale n := by
    refine mainRaw.trans ?_
    have scaled : (184320000 * gcdSeriesConstant) *
        (T ^ 3 * (logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ))) ≤
        (184320000 * gcdSeriesConstant) * powScale n T :=
      mul_le_mul_of_nonneg_left cube (mul_nonneg (by norm_num) gcdSeriesConstant_nonnegative)
    calc
      _ = (184320000 * gcdSeriesConstant) *
            (T ^ 3 * (logBudget n ^ 10 * (n : ℝ) ^ (31 / 32 : ℝ))) +
          245760000 * logScale n := by unfold logScale; ring
      _ ≤ _ := by linarith only [scaled]
  have approxNorm (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  rw [deepIntegral_eq_atomSum, atomSum_eq n lo hi cap nPositive hB width cover]
  have triangle := norm_add_le (outsideSum n lo hi cap) (nearSum n lo hi cap)
  have first := approxNorm (nearSum n lo hi cap) (smoothedNearSum n lo hi cap)
  have second := approxNorm (smoothedNearSum n lo hi cap) (primitiveNearSum n lo hi cap)
  unfold powConstant
  linarith only [triangle, first, second, far, smooth, primitive, main]

theorem deepIntegral_eventually (e : ℝ) (ePositive : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ rawStep n ∧
      ∀ lo hi cap : ℕ, ‖deepIntegral n lo hi cap‖ ≤ e * (n : ℝ) := by
  have half : 0 < e / 2 := by positivity
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, eventually_rawStep_pos, eventually_B2cut_le_bigStep,
    eventually_width_bigStep, eventually_cover_bigStep, eventually_div_bigStep,
    eventually_powScale_le powConstant_nonnegative half,
    eventually_logScale_le (by norm_num : (0 : ℝ) ≤ 245760577) half]
    with n nLower hraw hB width cover hDiv envelope logPart
  obtain ⟨T, TLower, divisorBound, bound⟩ := envelope
  refine ⟨hraw, fun lo hi cap => ?_⟩
  have key := norm_deepIntegral_le n lo hi cap nLower hB width cover hDiv TLower divisorBound
  linarith only [key, bound, logPart]

end Finish

end

end BT2

theorem Conjectures.Goldbach.BlueType2B2B3RootStep : (let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
let S := fun (n : ℕ) (u : ℕ → ℂ) (t : ℝ) =>
  Finset.sum (Finset.range (n + 1)) (fun m => u m * E ((m : ℝ) * t))
let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
let M := fun n : ℕ => ⌊Real.sqrt n / (Real.log ((n : ℝ) + 2))^64⌋₊
let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
  |t - (a : ℝ) / q| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
let Λ := ArithmeticFunction.vonMangoldt
let μ : ℕ → ℤ := ArithmeticFunction.moebius
let P := fun n m : ℕ => Finset.sum
  ((Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a))
  (fun a => (Finset.sum ((Nat.divisors a).filter (fun d => U n < d)) (fun d => (μ d : ℝ))) * Λ (m / a))
let R := fun n lo hi cap m : ℕ => Finset.sum
  ((Nat.divisors m).filter (fun a => lo < a ∧ U n < m / a))
  (fun a => Finset.sum
    ((Nat.divisors a).filter (fun d => d ≤ U n ∧ d * (m / a) ≤ min cap (M n) ∧ a ≤ hi))
    (fun d => -(μ d : ℂ) * (Λ (m / a) : ℂ)))
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ lo hi cap : ℕ,
  ‖intervalIntegral
    (fun t => (W n)ᶜ.indicator
      (fun x => S n (fun m => (P n m : ℂ)) x * S n (R n lo hi cap) x * E (-(n : ℝ) * x)) t)
    (0 : ℝ) 1 MeasureTheory.volume‖ ≤ e * (n : ℝ)) := by
  dsimp only
  intro e ePositive
  obtain ⟨N, estimate⟩ := BT2.deepIntegral_eventually e ePositive
  refine ⟨N, fun n bound lo hi cap => ?_⟩
  obtain ⟨positive, main⟩ := estimate n bound
  have key := main lo hi cap
  rw [← BT2.rawIntegral_eq n lo hi cap positive] at key
  exact key
