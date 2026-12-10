import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4

/-!
# Short-step estimate for the Type-II (2,3)-band circle coefficient

Mathematical core of task `L-goldbach-frontier-type2-b2-b3-short-step`: bound the
deep-arc integral of `S(P) * S(R) * E(-n x)` uniformly in the truncation
parameters `lo`, `hi`, `cap`. `P` is the band-2 coefficient (identical to the
verified `lowBandCoefficient` of `FrontierType2B2B4`); `R` is the short-step
truncated band-3 coefficient, whose step `d * b` is capped by `min cap (M n)`.
-/

namespace DyadicMixedB3ShortStep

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

/-- Large step cap `M(n) = U(n) * floor(n^(111/256))`. -/
def bigStep (n : ℕ) : ℕ := Ucut n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊

/-- Mobius as a real number, matching the frozen statement's `μ`. -/
def muReal (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The truncated band-3 coefficient `R`. -/
def shortCoeff (n lo hi cap m : ℕ) : ℂ :=
  ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
    ∑ d ∈ (Nat.divisors a).filter
        (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi),
      (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)

/-! ### The truncated coefficient is divisor-bounded -/

/-- Each Mobius value has complex norm at most one. -/
theorem norm_muReal_le_one (d : ℕ) : ‖(-(muReal d : ℂ))‖ ≤ 1 := by
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  simp only [muReal]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

/-- The truncated band-3 coefficient is bounded by `tau(m)^2 * log n`. -/
theorem abs_shortCoeff_le (n lo hi cap m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    ‖shortCoeff n lo hi cap m‖ ≤ ((m.divisors.card : ℝ) ^ 2) * Real.log n := by
  classical
  have logNonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have logLambda : ∀ k : ℕ, 0 < k → k ≤ n → ArithmeticFunction.vonMangoldt k ≤ Real.log n := by
    intro k hk hkn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hk) ?_)
    exact_mod_cast hkn
  have tauSub : ∀ a ∈ Nat.divisors m, (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    intro a aMem
    have hcard : a.divisors.card ≤ m.divisors.card :=
      card_le_card fun d dMem =>
        Nat.mem_divisors.mpr
          ⟨(Nat.dvd_of_mem_divisors dMem).trans (Nat.dvd_of_mem_divisors aMem),
            Nat.ne_zero_of_mem_divisors aMem⟩
    exact_mod_cast hcard
  have aMemOf : ∀ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
      a ∈ Nat.divisors m := fun a ha => mem_of_subset (filter_subset _ _) ha
  simp only [shortCoeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
        ‖∑ d ∈ (Nat.divisors a).filter
            (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi),
          (-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)‖
      ≤ ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
        ∑ d ∈ (Nat.divisors a).filter
            (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi),
          ‖(-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)‖ :=
        sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
        ∑ _d ∈ (Nat.divisors a).filter
            (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi), Real.log n := by
        refine sum_le_sum fun a ha => sum_le_sum fun d _ => ?_
        have h1 : ‖(-(muReal d : ℂ)) * ((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)‖
            ≤ ‖(-(muReal d : ℂ))‖ * ‖((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)‖ :=
          norm_mul_le _ _
        have h2 : ‖((ArithmeticFunction.vonMangoldt (m / a) : ℝ) : ℂ)‖
            = ArithmeticFunction.vonMangoldt (m / a) := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        refine h1.trans ?_
        rw [h2]
        have aMem : a ∈ Nat.divisors m := aMemOf a ha
        have qPos : 0 < m / a :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors aMem))
            (Nat.dvd_of_mem_divisors aMem)) (Nat.pos_of_mem_divisors aMem)
        have qle : m / a ≤ n := (Nat.div_le_self m a).trans hm
        calc ‖(-(muReal d : ℂ))‖ * ArithmeticFunction.vonMangoldt (m / a)
              ≤ 1 * ArithmeticFunction.vonMangoldt (m / a) :=
                mul_le_mul_of_nonneg_right (norm_muReal_le_one d)
                  ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := by
              rw [one_mul]
              exact logLambda (m / a) qPos qle
    _ ≤ ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
        (a.divisors.card : ℝ) * Real.log n := by
        refine sum_le_sum fun a _ => ?_
        have hcard : ((Nat.divisors a).filter
              (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi)).card
            ≤ a.divisors.card := card_le_card (filter_subset _ _)
        have hcardR : (((Nat.divisors a).filter
              (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi)).card : ℝ)
            ≤ (a.divisors.card : ℝ) := by exact_mod_cast hcard
        have hsum : ∑ _d ∈ (Nat.divisors a).filter
              (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi), Real.log n
            = ((Nat.divisors a).filter
              (fun d => d ≤ Ucut n ∧ d * (m / a) ≤ min cap (bigStep n) ∧ a ≤ hi)).card
                * Real.log n := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        exact mul_le_mul_of_nonneg_right hcardR logNonneg
    _ ≤ ∑ a ∈ (Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a),
        (m.divisors.card : ℝ) * Real.log n := by
        refine sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_right (tauSub a (aMemOf a ha)) logNonneg
    _ = ((Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a)).card
          * ((m.divisors.card : ℝ) * Real.log n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m.divisors.card : ℝ) ^ 2) * Real.log n := by
        have hsub : ((Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a))
            ⊆ Nat.divisors m := filter_subset _ _
        have hcard : ((Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a)).card
            ≤ (Nat.divisors m).card := card_le_card hsub
        have hcount : (((Nat.divisors m).filter
              (fun a => lo < a ∧ Ucut n < m / a)).card : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast hcard
        calc ((Nat.divisors m).filter (fun a => lo < a ∧ Ucut n < m / a)).card
              * ((m.divisors.card : ℝ) * Real.log n)
            ≤ (m.divisors.card : ℝ) * ((m.divisors.card : ℝ) * Real.log n) :=
              mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) logNonneg)
          _ = ((m.divisors.card : ℝ) ^ 2) * Real.log n := by ring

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

/-- The large step cap `M n` never exceeds `n`. -/
theorem bigStep_le (n : ℕ) (hn : 0 < n) : bigStep n ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hpos (1 / 16 : ℝ))
  have h2 : ((⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) ^ (111 / 256 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hpos (111 / 256 : ℝ))
  have hmul : ((⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ : ℝ) * (⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ))
      ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (111 / 256 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hpos (1 / 16 : ℝ))
  have hexp : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (111 / 256 : ℝ)
      = (n : ℝ) ^ ((1 / 16 : ℝ) + (111 / 256 : ℝ)) := by
    rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
  have hmono : (n : ℝ) ^ ((1 / 16 : ℝ) + (111 / 256 : ℝ)) ≤ (n : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1
      (show (1 / 16 : ℝ) + (111 / 256 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  unfold bigStep Ucut
  have hfinal : ((⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_mul]
    exact hmul.trans ((le_of_eq hexp).trans hmono)
  exact_mod_cast hfinal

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

/-! ### Scale facts for the large short-step cap -/

section Scale3

open Filter Topology DyadicMixedB4ArcGeometry DyadicMixedB4Scale

/-- Lower bound `M(n) = U(n) * floor(n^(111/256)) >= n^(127/256) / 4` for `65536 <= n`. -/
theorem bigStep_lower (n : ℕ) (hn : 65536 ≤ n) :
    ((n : ℝ) ^ (127 / 256 : ℝ)) / 4 ≤ bigStep n := by
  have nPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have aTwo : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h : ((2 : ℝ) ^ (16 : ℝ)) ≤ (((n : ℝ) ^ (1 / 16 : ℝ)) ^ (16 : ℝ)) := by
      rw [← Real.rpow_mul nPos.le (1 / 16 : ℝ) (16 : ℝ),
        show ((1 / 16 : ℝ) * (16 : ℝ)) = 1 by norm_num, Real.rpow_one]
      norm_num
      exact_mod_cast hn
    exact (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      (by norm_num : (0 : ℝ) < 16)).mp h
  have bTwo : (2 : ℝ) ≤ (n : ℝ) ^ (111 / 256 : ℝ) :=
    le_trans aTwo
      ((Real.rpow_le_rpow_left_iff
        (by exact_mod_cast (show (1:ℕ) < n from by omega))).2
        (by norm_num : (1 / 16 : ℝ) ≤ (111 / 256 : ℝ)))
  have aHalf : ((n : ℝ) ^ (1 / 16 : ℝ)) / 2 ≤ ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ :=
    floor_half_le (le_trans (by norm_num : (1 : ℝ) ≤ 2) aTwo)
  have bHalf : ((n : ℝ) ^ (111 / 256 : ℝ)) / 2 ≤ ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ :=
    floor_half_le (le_trans (by norm_num : (1 : ℝ) ≤ 2) bTwo)
  have hsplit : (n : ℝ) ^ (127 / 256 : ℝ)
      = (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (111 / 256 : ℝ) := by
    rw [← Real.rpow_add nPos, show (1 / 16 : ℝ) + (111 / 256 : ℝ) = (127 / 256 : ℝ) by norm_num]
  unfold bigStep Ucut
  rw [Nat.cast_mul]
  calc ((n : ℝ) ^ (127 / 256 : ℝ)) / 4
      = ((n : ℝ) ^ (1 / 16 : ℝ)) / 2 * (((n : ℝ) ^ (111 / 256 : ℝ)) / 2) := by
        rw [hsplit]; ring
    _ ≤ ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ := by
        gcongr

/-- Upper bound `M(n) <= n^(127/256)` for `0 < n`. -/
theorem bigStep_upper (n : ℕ) (hn : 0 < n) : (bigStep n : ℝ) ≤ (n : ℝ) ^ (127 / 256 : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ((⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn'.le (1 / 16 : ℝ))
  have h2 : ((⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ)) ≤ (n : ℝ) ^ (111 / 256 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn'.le (111 / 256 : ℝ))
  calc ((bigStep n : ℕ) : ℝ)
      = ((⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊ : ℝ)) * ((⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ)) := by
        unfold bigStep Ucut
        rw [Nat.cast_mul]
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (111 / 256 : ℝ) := by gcongr
    _ = (n : ℝ) ^ (127 / 256 : ℝ) := by
        rw [← Real.rpow_add hn',
          show (1 / 16 : ℝ) + (111 / 256 : ℝ) = (127 / 256 : ℝ) by norm_num]

/-- `B2(n) <= M(n)` for `65536 <= n`. -/
theorem B2cut_le_bigStep (n : ℕ) (hn : 65536 ≤ n) : B2cut n ≤ bigStep n := by
  have nPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfloor : ((B2cut n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hexp : (0 : ℝ) < (127 / 256 : ℝ) - (1 / 3 : ℝ) := by norm_num
  have hmono : ((65536 : ℝ) ^ ((127 / 256 : ℝ) - (1 / 3 : ℝ)))
      ≤ ((n : ℝ) ^ ((127 / 256 : ℝ) - (1 / 3 : ℝ))) :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp).2 (by exact_mod_cast hn)
  have h65 : ((65536 : ℝ) ^ ((127 / 256 : ℝ) - (1 / 3 : ℝ)))
      = ((2 : ℝ) ^ ((16 : ℝ) * ((127 / 256 : ℝ) - (1 / 3 : ℝ)))) := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℝ) from by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (16 : ℝ) ((127 / 256 : ℝ) - (1 / 3 : ℝ))]
  rw [h65] at hmono
  have hexpge : (4 : ℝ) ≤ ((2 : ℝ) ^ ((16 : ℝ) * ((127 / 256 : ℝ) - (1 / 3 : ℝ)))) := by
    have hsq : ((2 : ℝ) ^ (2 : ℝ)) = 4 := by norm_num
    rw [← hsq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ (16 : ℝ) * ((127 / 256 : ℝ) - (1 / 3 : ℝ)))
  have hsplit : ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ ((127 / 256 : ℝ) - (1 / 3 : ℝ)))
      = (n : ℝ) ^ (127 / 256 : ℝ) := by
    rw [← Real.rpow_add nPos,
      show (1 / 3 : ℝ) + ((127 / 256 : ℝ) - (1 / 3 : ℝ)) = (127 / 256 : ℝ) by norm_num]
  have hchain : ((n : ℝ) ^ (1 / 3 : ℝ)) * 4 ≤ (n : ℝ) ^ (127 / 256 : ℝ) := by
    calc ((n : ℝ) ^ (1 / 3 : ℝ)) * 4
        ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ ((127 / 256 : ℝ) - (1 / 3 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (le_trans hexpge hmono) (by positivity)
      _ = (n : ℝ) ^ (127 / 256 : ℝ) := hsplit
  have h43 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ ((n : ℝ) ^ (127 / 256 : ℝ)) / 4 := by
    have hscale : (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (1 / 3 : ℝ)) * 4 / 4 := by ring
    rw [hscale]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr hchain
  exact_mod_cast le_trans hfloor (le_trans h43 (bigStep_lower n hn))

/-- `0 < M(n)` for `0 < n`. -/
theorem bigStep_pos (n : ℕ) (hn : 0 < n) : 0 < bigStep n := by
  have h1 : 1 ≤ Ucut n :=
    Nat.le_floor (Real.one_le_rpow
      (by exact_mod_cast (show (1:ℕ) ≤ n from by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 16))
  have h2 : 1 ≤ ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ :=
    Nat.le_floor (Real.one_le_rpow
      (by exact_mod_cast (show (1:ℕ) ≤ n from by omega)) (by norm_num : (0 : ℝ) ≤ 111 / 256))
  have hp1 : 0 < Ucut n := lt_of_lt_of_le zero_lt_one h1
  have hp2 : 0 < ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ := lt_of_lt_of_le zero_lt_one h2
  unfold bigStep
  exact Nat.mul_pos hp1 hp2

/-- Eventually the arc-width condition holds for the large cap: `4 * H(n) * M(n) <= n`. -/
theorem eventually_width_bigStep : ∀ᶠ n : ℕ in atTop, 4 * Hcut n * bigStep n ≤ n := by
  have limit : Tendsto (fun n : ℕ => (Real.log n) ^ 2 / (n : ℝ) ^ (131 / 768 : ℝ)) atTop (𝓝 0) := by
    have asymptotic := (isLittleO_log_rpow_rpow_atTop (2 : ℕ)
      (show (0 : ℝ) < 131 / 768 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Function.comp_def] using
      asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2,
    limit.eventually_lt_const (show (0 : ℝ) < 1 / 16384 by norm_num)] with n hn small
  have nPositive : 0 < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast (show (1:ℕ) ≤ n from by omega)
  have b2Upper : ((B2cut n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have mUpper : ((bigStep n : ℕ) : ℝ) ≤ (n : ℝ) ^ (127 / 256 : ℝ) := bigStep_upper n nPositive
  have logUpper : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ 4 * Real.log n := log2_le_four_log n hn
  have logSq : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤ ((4 : ℝ) * Real.log n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) logUpper 2
  have hkey : ((16384 : ℝ) * (Real.log n) ^ 2) < (n : ℝ) ^ (131 / 768 : ℝ) := by
    have h2 : (0 : ℝ) < (n : ℝ) ^ (131 / 768 : ℝ) := by positivity
    have h3 := (div_lt_iff₀ h2).mp small
    calc (16384 : ℝ) * (Real.log n) ^ 2
        < (16384 : ℝ) * ((1 / 16384 : ℝ) * ((n : ℝ) ^ (131 / 768 : ℝ))) := by
          exact mul_lt_mul_of_pos_left h3 (by norm_num)
      _ = (n : ℝ) ^ (131 / 768 : ℝ) := by ring
  have hp1 : ((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ))
      = (n : ℝ) ^ (637 / 768 : ℝ) := by
    rw [← Real.rpow_add nPos, show (1 / 3 : ℝ) + (127 / 256 : ℝ) = (637 / 768 : ℝ) by norm_num]
  have hp2 : ((n : ℝ) ^ (131 / 768 : ℝ)) * ((n : ℝ) ^ (637 / 768 : ℝ)) = (n : ℝ) := by
    rw [← Real.rpow_add nPos, show (131 / 768 : ℝ) + (637 / 768 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have logNonneg : (0 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hstrict : (4 : ℝ) * (Hcut n : ℝ) * (bigStep n : ℝ) < (n : ℝ) := by
    calc (4 : ℝ) * (Hcut n : ℝ) * (bigStep n : ℝ)
        = 1024 * (((B2cut n : ℕ) : ℝ) * (((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2)) * ((bigStep n : ℕ) : ℝ) := by
          unfold Hcut
          push_cast
          ring
      _ ≤ 1024 * (((n : ℝ) ^ (1 / 3 : ℝ)) * (((4 : ℝ) * Real.log n) ^ 2)) * ((n : ℝ) ^ (127 / 256 : ℝ)) := by
          gcongr
      _ = 16384 * ((Real.log n) ^ 2) * (((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ))) := by ring
      _ < ((n : ℝ) ^ (131 / 768 : ℝ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ))) := by
          exact mul_lt_mul_of_pos_right hkey
            (mul_pos (Real.rpow_pos_of_pos nPos (1 / 3 : ℝ)) (Real.rpow_pos_of_pos nPos (127 / 256 : ℝ)))
      _ = ((n : ℝ) ^ (131 / 768 : ℝ)) * ((n : ℝ) ^ (637 / 768 : ℝ)) := by rw [hp1]
      _ = (n : ℝ) := hp2
  exact_mod_cast le_of_lt hstrict

/-- Eventually the cover condition holds for the large cap:
`(R(n) : ℝ) * n * radius (M n) <= H(n)`. -/
theorem eventually_cover_bigStep : ∀ᶠ n : ℕ in atTop,
    (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n := by
  filter_upwards [eventually_ge_atTop 65536] with n hn
  have nPositive : 0 < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast (show (1:ℕ) ≤ n from by omega)
  have hMne : ((bigStep n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by have := bigStep_pos n (by omega); omega)
  have hM2pos : (0 : ℝ) < ((bigStep n : ℕ) : ℝ) ^ 2 := sq_pos_of_ne_zero hMne
  have lower := bigStep_lower n hn
  have rUpper : ((cutoffR n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le (by positivity)
  have hMsq : ((n : ℝ) ^ (127 / 128 : ℝ)) ≤ 16 * ((bigStep n : ℝ) ^ 2) := by
    have h1 : (((n : ℝ) ^ (127 / 256 : ℝ)) / 4) ^ 2 = ((n : ℝ) ^ (127 / 128 : ℝ)) / 16 := by
      rw [div_pow, pow_two, ← Real.rpow_add nPos]
      congr 1 <;> norm_num
    have h2 : (((n : ℝ) ^ (127 / 256 : ℝ)) / 4) ^ 2 ≤ ((bigStep n : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) lower 2
    rw [h1] at h2
    calc (n : ℝ) ^ (127 / 128 : ℝ) = 16 * (((n : ℝ) ^ (127 / 128 : ℝ)) / 16) := by ring
      _ ≤ 16 * ((bigStep n : ℝ) ^ 2) := by exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hradPos : (0 : ℝ) < radius (bigStep n) := by
    unfold radius
    exact div_pos one_pos (mul_pos (by norm_num) hM2pos)
  have hrad : radius (bigStep n) ≤ 2 / ((n : ℝ) ^ (127 / 128 : ℝ)) := by
    unfold radius
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hM2pos) (Real.rpow_pos_of_pos nPos _)]
    linarith [hMsq]
  have hstep : (n : ℝ) / ((n : ℝ) ^ (127 / 128 : ℝ)) = (n : ℝ) ^ (1 - 127 / 128 : ℝ) := by
    rw [Real.rpow_sub nPos 1 (127 / 128 : ℝ), Real.rpow_one]
  have hsplit : ((n : ℝ) ^ (1 / 9 : ℝ)) * ((n : ℝ) ^ (1 - 127 / 128 : ℝ))
      = (n : ℝ) ^ (137 / 1152 : ℝ) := by
    rw [← Real.rpow_add nPos,
      show (1 / 9 : ℝ) + (1 - 127 / 128 : ℝ) = (137 / 1152 : ℝ) by norm_num]
  have hmono : ((n : ℝ) ^ (137 / 1152 : ℝ)) ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) := by
    exact Real.rpow_le_rpow_of_exponent_le nReal (by norm_num)
  have hB2 : ((n : ℝ) ^ (1 / 3 : ℝ)) / 2 ≤ (B2cut n : ℝ) :=
    floor_half_le (Real.one_le_rpow nReal (by norm_num))
  have hlog : ((1 : ℝ) : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n + 2)
  have hlogsq : (1 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hlog 2
    rwa [show ((1 : ℝ)) ^ 2 = 1 from by norm_num] at h
  calc (cutoffR n : ℝ) * n * radius (bigStep n)
      ≤ (n : ℝ) ^ (1 / 9 : ℝ) * n * (2 / ((n : ℝ) ^ (127 / 128 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right rUpper (Nat.cast_nonneg _)) hrad
          (le_of_lt hradPos) (by positivity)
    _ = 2 * (((n : ℝ) ^ (1 / 9 : ℝ)) * ((n : ℝ) / ((n : ℝ) ^ (127 / 128 : ℝ)))) := by ring
    _ = 2 * (((n : ℝ) ^ (1 / 9 : ℝ)) * ((n : ℝ) ^ (1 - 127 / 128 : ℝ))) := by rw [hstep]
    _ = 2 * ((n : ℝ) ^ (137 / 1152 : ℝ)) := by rw [hsplit]
    _ ≤ 128 * ((n : ℝ) ^ (1 / 3 : ℝ)) := by
        calc (2 : ℝ) * ((n : ℝ) ^ (137 / 1152 : ℝ))
            ≤ 128 * ((n : ℝ) ^ (137 / 1152 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 128 * ((n : ℝ) ^ (1 / 3 : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hmono (by norm_num)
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

end Scale3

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
polynomial plus the weighted off-wave mass bound for the atom combination. -/
theorem norm_outsideSum_le (n lo hi cap : ℕ) (nPositive : 0 < n) {S A W : ℝ} (SPositive : 0 < S)
    (ANonnegative : 0 ≤ A) (WNonnegative : 0 ≤ W)
    (aBound : ∀ m ∈ range (n + 1), ‖bandTwo n m‖ ≤ A)
    (wBound : ∀ u ∈ Icc 1 (bigStep n),
      (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W) :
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
      (shortLow lo) (shortHigh n hi) shortWeight
  have Fbound : (∫ t in (0 : ℝ)..1, ‖shiftedPolynomial n (bandTwo n) t‖ ^ 2)
      ≤ ((n : ℝ) + 1) * A ^ 2 := by
    rw [shiftedPolynomial_parseval]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), A ^ 2 :=
        sum_le_sum fun m member => pow_le_pow_left₀ (norm_nonneg _) (aBound m member) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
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

/-! ### Tail aggregation over the large step range `Icc 1 (bigStep n)` -/

section TailBig

open Finset DyadicMixedB4Scale DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4DyadicPartition DyadicMixedB4GcdSeries DyadicMixedB4BilinearEnergy

private theorem div_sqrt_le_big (n b : ℕ) (nPositive : 0 < n) (bPositive : 0 < b)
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

/-- `tailShape` with the large step cap `bigStep n`: all three terms fit under
`n ^ (255/256)` (the last one with equality of exponents). -/
theorem tailShape_bigStep_le {n A : ℕ} (nPositive : 0 < n) (aPositive : 0 < A)
    (uLower : cutoffU n < 2 * A) :
    tailShape n A (bigStep n) (cutoffR n) ≤ 5 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have uReal : (cutoffU n : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast uLower.le
  have lowerU : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ cutoffU n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have lowerR : (n : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ cutoffR n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have rPos := (cutoffs_ordered n nPositive).1
  have first : (n : ℝ) / Real.sqrt (cutoffR n) ≤ 2 * (n : ℝ) ^ (255 / 256 : ℝ) := by
    refine (div_sqrt_le_big n (cutoffR n) nPositive rPos (1 / 18) ?_).trans ?_
    · rw [show (2 : ℝ) * (1 / 18) = 1 / 9 by norm_num]
      linarith only [lowerR, Real.rpow_nonneg nReal.le (1 / 9 : ℝ)]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num)
  have second : (n : ℝ) / Real.sqrt (A : ℝ) ≤ 2 * (n : ℝ) ^ (255 / 256 : ℝ) := by
    refine (div_sqrt_le_big n A nPositive aPositive (1 / 32) ?_).trans ?_
    · rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num]
      linarith only [uReal, lowerU]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num)
  have third : Real.sqrt (n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) ^ (255 / 256 : ℝ) := by
    calc
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (127 / 256 : ℝ) :=
        mul_le_mul_of_nonneg_left (bigStep_upper n nPositive) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add nReal]
        exact Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)
  unfold tailShape
  linarith only [first, second, third]

/-- Dyadic aggregation of the tail energies over `d ≤ bigStep n` — the `bigStep`
companion of `DyadicMixedB4TailAggregate.sum_energy_tails_le`. -/
theorem sum_energy_tails_bigStep_le {n A : ℕ} (nLower : 2 ≤ n) (aPositive : 0 < A)
    (aUpper : A ≤ B2cut n) (uLower : cutoffU n < 2 * A)
    {T : ℝ} (TNonnegative : 0 ≤ T) (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 (bigStep n), ∑ f ∈ n.divisors,
      tailWeight (cutoffR n) g f d * blockEnergy n A (cutoffU n) g d) ≤
      51200 * gcdSeriesConstant * T ^ 2 * logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ) := by
  let M := bigStep n
  let R := cutoffR n
  let term (g f d : ℕ) := tailWeight R g f d * blockEnergy n A (cutoffU n) g d
  let C := 2048 * logBudget n ^ 2
  let F (g f : ℕ) := (g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)
  let H := tailShape n A M R
  let C' := C * (5 * logBudget n) * H
  have nPositive : 0 < n := by omega
  have MBound : M ≤ n := bigStep_le n nPositive
  have RPositive : 0 < R := (cutoffs_ordered n nPositive).1
  have MPositive : 0 < M := bigStep_pos n nPositive
  have C0 : 0 ≤ C := by unfold C; positivity
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have H0 : 0 ≤ H := tailShape_nonnegative _ _ _ _
  have C'0 : 0 ≤ C' :=
    mul_nonneg (mul_nonneg C0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) B0)) H0
  have F0 (g f : ℕ) : 0 ≤ F g f := by unfold F; positivity
  have term0 (g f d : ℕ) : 0 ≤ term g f d :=
    mul_nonneg (tailWeight_nonnegative _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _)
  have row (g f : ℕ) (gMem : g ∈ Icc 1 (2 * A)) :
      (∑ d ∈ Icc 1 M, term g f d) ≤ C' * F g f := by
    have each (k : ℕ) (kMem : k ∈ dyadicIndices M) :
        (∑ d ∈ (Icc 1 M).filter (fun d => Nat.log 2 d = k), term g f d) ≤ C * F g f * H := by
      let D := dyadicBase k
      have anyMem : (Icc 1 M).filter (fun d => Nat.log 2 d = k) ⊆ Ico D (2 * D) := by
        intro d member
        obtain ⟨dRange, logExact⟩ := mem_filter.mp member
        exact mem_dyadicInterval (mem_Icc.mp dRange).1 logExact
      exact (sum_le_sum_of_subset_of_nonneg anyMem (fun d _ _ => term0 g f d)).trans
        (energy_tail_in_dyad_le n A (cutoffU n) R M g f D aPositive (mem_Icc.mp gMem).1
          (mem_Icc.mp gMem).2 (dyadicBase_positive k) RPositive (dyadicBase_le MPositive kMem)
          (short_dyad_yLarge aPositive aUpper))
    rw [dyadic_sum_partition _ M (fun d member => (mem_Icc.mp member).2)]
    calc
      _ ≤ ∑ _ ∈ dyadicIndices M, C * F g f * H := sum_le_sum each
      _ = ((Nat.log 2 M : ℝ) + 1) * (C * F g f * H) := by
        simp [dyadicIndices, nsmul_eq_mul]
      _ ≤ (5 * logBudget n) * (C * F g f * H) :=
        mul_le_mul_of_nonneg_right (natLog_succ_le nLower MBound) (by positivity)
      _ = _ := by unfold C'; ring
  have divSum : (∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A), F g f) ≤ gcdSeriesConstant * T ^ 2 := by
    calc
      _ ≤ ∑ f ∈ n.divisors, gcdSeriesConstant * (f.divisors.card : ℝ) :=
        sum_le_sum fun f member => gcd_sqrt_reciprocal_sum_le f (2 * A)
          (Nat.pos_of_mem_divisors member)
      _ ≤ ∑ _ ∈ n.divisors, gcdSeriesConstant * T :=
        sum_le_sum fun f member => mul_le_mul_of_nonneg_left (tBound _ (Nat.divisor_le member))
          gcdSeriesConstant_nonnegative
      _ ≤ T * (gcdSeriesConstant * T) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (tBound n le_rfl)
          (mul_nonneg gcdSeriesConstant_nonnegative TNonnegative)
      _ = _ := by ring
  change (∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 M, ∑ f ∈ n.divisors, term g f d) ≤ _
  calc
    _ = ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, ∑ d ∈ Icc 1 M, term g f d :=
      sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, C' * F g f :=
      sum_le_sum fun g member => sum_le_sum fun f _ => row g f member
    _ = C' * ∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A), F g f := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ C' * (gcdSeriesConstant * T ^ 2) := mul_le_mul_of_nonneg_left divSum C'0
    _ = (C * (5 * logBudget n) * (gcdSeriesConstant * T ^ 2)) * H := by unfold C'; ring
    _ ≤ (C * (5 * logBudget n) * (gcdSeriesConstant * T ^ 2)) * (5 * (n : ℝ) ^ (255 / 256 : ℝ)) :=
      mul_le_mul_of_nonneg_left (tailShape_bigStep_le nPositive aPositive uLower)
        (mul_nonneg (mul_nonneg C0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) B0))
          (mul_nonneg gcdSeriesConstant_nonnegative (sq_nonneg _)))
    _ = _ := by unfold C; ring

end TailBig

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
    let Q (p : ℕ × ℕ) := (shortStep p).divisors.filter (fun q => R < q)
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
      exact (mem_Ico.mp (indicesRange member)).1.trans (mem_Ioc.mp (mem_filter.mp member).1).2
    have uLower : U < 2 * A := by
      obtain ⟨a, member⟩ := nonempty
      have hUL : U ≤ B1cut n := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ n by exact_mod_cast nPositive) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4))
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
        (divisorBound a ((mem_Ioc.mp (mem_filter.mp member).1).2.trans (b2cut_le n nPositive)))
    have each (p : ℕ × ℕ) (pMember : p ∈ shortAtoms n lo hi cap) (q : ℕ) (qMember : q ∈ Q p) :
        ‖primitiveBlock n M (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p) (shortHigh n hi p)
          U (shortIndicesB n k) w‖ ≤ C / (shortStep p : ℝ) * cost q := by
      obtain ⟨divisor, _⟩ := mem_filter.mp qMember
      obtain ⟨positive, bound⟩ := shortStep_range pMember
      exact norm_primitiveBlock_le n M (B2cut n) (Hcut n) q (shortStep p) (shortLow lo p)
        (shortHigh n hi p) U A nPositive aPositive (Nat.pos_of_mem_divisors divisor)
        ((Nat.le_of_dvd positive (Nat.dvd_of_mem_divisors divisor)).trans bound) mBound
        radiusUpper (shortIndicesB n k) indicesRange w TNonnegative wBound divisorBound
    have WNonnegative : 0 ≤ W := BNonnegative
    have weightBound : ∀ u ∈ Icc 1 M,
        (∑ p ∈ (shortAtoms n lo hi cap).filter (fun p => shortStep p = u), ‖shortWeight p‖) ≤ W := by
      intro u member
      have uPos : 0 < u := (mem_Icc.mp member).1
      have uLe : u ≤ n := (mem_Icc.mp member).2.trans (bigStep_le n nPositive)
      exact (fibreWeight_le n lo hi cap (mem_Icc.mp member).1).trans (log_le_logBudget uPos uLe)
    have mainBound := sum_weighted_moduli_le (shortAtoms n lo hi cap) shortStep
      (fun p => ‖shortWeight p‖) R M mPositive WNonnegative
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

/-! ### Numeric budgets: everything fits under `finalScaleB n T = T^4 log^7 n^(255/256)` -/

section Budgets

open Filter Topology DyadicMixedB4Scale DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4ArcGeometry DyadicMixedB4DivisorGrowth

def finalScaleB (n : ℕ) (T : ℝ) : ℝ := T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ)

def outsideScaleB (n : ℕ) : ℝ := (bigStep n : ℝ) / Real.sqrt n

theorem bigStep_real_positive (n : ℕ) (nPositive : 0 < n) : (0 : ℝ) < bigStep n := by
  exact_mod_cast bigStep_pos n nPositive

theorem outsideScaleB_positive (n : ℕ) (nPositive : 0 < n) : 0 < outsideScaleB n :=
  div_pos (bigStep_real_positive n nPositive) (Real.sqrt_pos_of_pos (by exact_mod_cast nPositive))

theorem sqrt_mul_bigStep_le (n : ℕ) (nPositive : 0 < n) :
    Real.sqrt (n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) ^ (255 / 256 : ℝ) := by
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  calc
    _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (127 / 256 : ℝ) :=
      mul_le_mul_of_nonneg_left (bigStep_upper n nPositive) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add nReal]
      exact Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)

theorem n_div_bigStep_le (n : ℕ) (hn : 65536 ≤ n) :
    (n : ℝ) / (bigStep n : ℝ) ≤ 4 * (n : ℝ) ^ (129 / 256 : ℝ) := by
  have nPositive : 0 < n := by omega
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  apply (div_le_iff₀ (bigStep_real_positive n nPositive)).mpr
  calc
    _ = (4 * (n : ℝ) ^ (129 / 256 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ) / 4) := by
      calc
        _ = (n : ℝ) ^ (129 / 256 : ℝ) * (n : ℝ) ^ (127 / 256 : ℝ) := by
          rw [← Real.rpow_add nReal]
          norm_num
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bigStep_lower n hn) (by positivity)

private theorem one_add_log_bigStep_le (n : ℕ) (nPositive : 0 < n) :
    1 + Real.log ((bigStep n : ℕ) : ℝ) ≤ logBudget n := by
  unfold logBudget
  have mReal : (0 : ℝ) < bigStep n := by exact_mod_cast bigStep_pos n nPositive
  have mUpper : (bigStep n : ℝ) ≤ (n : ℝ) + 2 := by
    have h := bigStep_le n nPositive
    exact_mod_cast (by omega : bigStep n ≤ n + 2)
  exact add_le_add_right (Real.log_le_log mReal mUpper) 1

theorem outside_budget_le (n : ℕ) (nPositive : 0 < n) (hn : 65536 ≤ n) {T : ℝ} (TLower : 1 ≤ T) :
    (1 / 2) * (outsideScaleB n * (((n : ℝ) + 1) * (T ^ 2 * logBudget n) ^ 2) +
      (outsideScaleB n)⁻¹ * (128 * logBudget n ^ 2 * (((bigStep n : ℕ) : ℝ) ^ 2 * logBudget n ^ 2 +
        (radius (bigStep n))⁻¹ * (1 + Real.log ((bigStep n : ℕ) : ℝ)) ^ 3))) ≤
      577 * finalScaleB n T := by
  let A := T ^ 2 * logBudget n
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
  have TNonnegative : 0 ≤ T := zero_le_one.trans TLower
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
  have first : S * (((n : ℝ) + 1) * A ^ 2) ≤ 2 * Real.sqrt n * M * A ^ 2 := by
    calc
      _ ≤ S * ((2 * (n : ℝ)) * A ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [nLower])
          (sq_nonneg _)) SPositive.le
      _ = _ := by
        change (M / Real.sqrt n) * ((2 * (n : ℝ)) * A ^ 2) = _
        calc
          _ = 2 * ((n : ℝ) / Real.sqrt n) * M * A ^ 2 := by ring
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
      (1 + Real.log M) ^ 3)) ≤ 1152 * Real.sqrt n * M * (B ^ 2 * B ^ 3) := by
    calc
      _ ≤ S⁻¹ * (128 * B ^ 2 * (9 * M ^ 2 * B ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner (by positivity)) (by positivity)
      _ = _ := by
        change (M / Real.sqrt n)⁻¹ * _ = _
        rw [inv_div]
        field_simp
        ring
  have aBound : A ^ 2 ≤ T ^ 4 * B ^ 7 := by
    unfold A
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ TLower (by decide : 2 * 2 ≤ 4))
      (pow_le_pow_right₀ BLower (by decide : 2 ≤ 7)) (sq_nonneg _) (by positivity)
  have wBound : B ^ 2 * B ^ 3 ≤ T ^ 4 * B ^ 7 := by
    have h1 : B ^ 2 * B ^ 3 ≤ B ^ 7 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ BLower (by decide : 5 ≤ 7)
    have h2 : B ^ 7 ≤ T ^ 4 * B ^ 7 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 4) TLower)
    exact h1.trans h2
  calc
    _ ≤ (1 / 2) * (2 * Real.sqrt n * M * A ^ 2 + 1152 * Real.sqrt n * M * (B ^ 2 * B ^ 3)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add first second) (by norm_num)
    _ = (Real.sqrt n * M) * (A ^ 2 + 576 * (B ^ 2 * B ^ 3)) := by ring
    _ ≤ (n : ℝ) ^ (255 / 256 : ℝ) * (T ^ 4 * B ^ 7 + 576 * (T ^ 4 * B ^ 7)) := by
        exact mul_le_mul (sqrt_mul_bigStep_le n nPositive)
          (add_le_add aBound (mul_le_mul_of_nonneg_left wBound (by norm_num))) (by positivity)
          (by positivity)
    _ = 577 * finalScaleB n T := by unfold finalScaleB B; ring

theorem smoothing_budget_le (n : ℕ) (nPositive : 0 < n) (hn : 65536 ≤ n) {T : ℝ} (TLower : 1 ≤ T) :
    ((T ^ 2 * logBudget n) * (2 * Real.pi * (2 * radius (bigStep n))) * T ^ 2 * (2 * (n : ℝ))) *
      ((bigStep n : ℝ) * logBudget n) ≤ 16 * finalScaleB n T := by
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have mPositive : 0 < bigStep n := bigStep_pos n nPositive
  have mNe : (bigStep n : ℝ) ≠ 0 := by exact_mod_cast mPositive.ne'
  have mSqNe : ((bigStep n : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 mNe
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have nDiv : (n : ℝ) / (bigStep n : ℝ) ≤ 4 * (n : ℝ) ^ (129 / 256 : ℝ) := n_div_bigStep_le n hn
  have step1 : Real.pi * T ^ 4 * logBudget n ^ 2 * ((n : ℝ) / (bigStep n : ℝ)) ≤
      4 * T ^ 4 * logBudget n ^ 7 * (4 * (n : ℝ) ^ (129 / 256 : ℝ)) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity))
      (pow_le_pow_right₀ BLower (by decide : 2 ≤ 7)) (by positivity) (by positivity)) nDiv
      (by positivity) (by positivity)
  calc
    _ = Real.pi * T ^ 4 * logBudget n ^ 2 * ((n : ℝ) / (bigStep n : ℝ)) := by
      unfold radius
      field_simp
      ring
    _ ≤ 4 * T ^ 4 * logBudget n ^ 7 * (4 * (n : ℝ) ^ (129 / 256 : ℝ)) := step1
    _ ≤ 16 * T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ) := by
        have h4 : (4 : ℝ) * 4 = 16 := by norm_num
        calc
          _ = 16 * T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (129 / 256 : ℝ) := by ring
          _ ≤ 16 * T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num))
              (by positivity)
    _ = 16 * finalScaleB n T := by unfold finalScaleB; ring

theorem primitive_replacement_budget_le (n : ℕ) (nLower : 2 ≤ n) (hn : 65536 ≤ n) {T : ℝ}
    (TLower : 1 ≤ T) :
    (16 * (B2cut n : ℝ) * T ^ 3 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
      ((bigStep n : ℝ) * logBudget n) ≤ 160 * finalScaleB n T := by
  have nPositive : 0 < n := by omega
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have nRealLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have BLower : 1 ≤ logBudget n := one_le_logBudget n
  have BNonnegative : 0 ≤ logBudget n := zero_le_one.trans BLower
  have logNonnegative : 0 ≤ Real.log n := Real.log_nonneg nRealLower
  have length : (B2cut n : ℝ) * (bigStep n : ℝ) ≤ (n : ℝ) ^ (255 / 256 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (127 / 256 : ℝ) := by
        exact mul_le_mul (Nat.floor_le (by positivity)) (bigStep_upper n nPositive)
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add nReal]
        exact Real.rpow_le_rpow_of_exponent_le nRealLower (by norm_num)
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
  calc
    _ = 16 * ((B2cut n : ℝ) * (bigStep n : ℝ)) * (T ^ 3 * (1 + T)) *
        ((Nat.log 2 n : ℝ) * Real.log n * logBudget n) := by ring
    _ ≤ 16 * (n : ℝ) ^ (255 / 256 : ℝ) * (2 * T ^ 4) * (5 * logBudget n ^ 3) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left length (by norm_num)) tPow
        (by positivity) (by positivity)) lPow (by positivity) (by positivity)
    _ ≤ 160 * finalScaleB n T := by
      unfold finalScaleB
      have hB : logBudget n ^ 3 ≤ logBudget n ^ 7 := pow_le_pow_right₀ BLower (by decide : 3 ≤ 7)
      have hn : 0 ≤ (n : ℝ) ^ (255 / 256 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hmul : logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ) ≤
          logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ) := mul_le_mul_of_nonneg_right hB hn
      have hstep : T ^ 4 * (logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ)) ≤
          T ^ 4 * (logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      calc
        _ = 160 * (T ^ 4 * (logBudget n ^ 3 * (n : ℝ) ^ (255 / 256 : ℝ))) := by ring
        _ ≤ 160 * (T ^ 4 * (logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 160)
        _ = 160 * (T ^ 4 * logBudget n ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ)) := by ring

/-- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
private theorem divisor_envelope : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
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

private theorem eventually_log_budget_le :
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

theorem eventually_finalScale_le {C e : ℝ} (CNonnegative : 0 ≤ C) (ePositive : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      C * finalScaleB n T ≤ e * (n : ℝ) := by
  obtain ⟨D, DLower, estimate⟩ := divisor_envelope
  let P := C * D ^ 4
  have DNonnegative : 0 ≤ D := zero_le_one.trans DLower
  have limit : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(5 / 4096) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4096)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have scaledLimit : Tendsto (fun n : ℕ => P * (n : ℝ) ^ (-(5 / 4096) : ℝ)) atTop (𝓝 0) := by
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
    _ ≤ C * (T ^ 4 * X ^ 7 * (n : ℝ) ^ (255 / 256 : ℝ)) := by
      unfold finalScaleB
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n))
          logBound 7) (by positivity)) (by positivity)) CNonnegative
    _ = P * (X ^ 11 * (n : ℝ) ^ (255 / 256 : ℝ)) := by unfold T P; ring
    _ = P * (n : ℝ) ^ (4091 / 4096 : ℝ) := by
      unfold X
      rw [← Real.rpow_natCast, ← Real.rpow_mul nPositive.le, ← Real.rpow_add nPositive]
      norm_num
    _ = (P * (n : ℝ) ^ (-(5 / 4096) : ℝ)) * (n : ℝ) := by
      calc
        _ = P * ((n : ℝ) ^ (-(5 / 4096) : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add nPositive]
          norm_num
        _ = _ := by rw [Real.rpow_one]; unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le nPositive.le

end Budgets

/-! ### Final assembly -/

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

end DyadicMixedB3ShortStep


namespace Conjectures.Goldbach

theorem FrontierType2B2B3ShortStep : let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
let S := fun (n : ℕ) (u : ℕ → ℂ) (t : ℝ) =>
  Finset.sum (Finset.range (n + 1)) (fun m => u m * E ((m : ℝ) * t))
let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
let M := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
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
    (0 : ℝ) 1 MeasureTheory.volume‖ ≤ e * (n : ℝ) := by
  dsimp only
  intro e ePositive
  obtain ⟨N, estimate⟩ := DyadicMixedB3ShortStep.deepIntegral_eventually e ePositive
  exact ⟨N, fun n bound lo hi cap => estimate n bound lo hi cap⟩

end Conjectures.Goldbach
