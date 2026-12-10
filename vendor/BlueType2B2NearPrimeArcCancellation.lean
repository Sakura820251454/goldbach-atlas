import Mathlib
import Conjectures.Goldbach.Type2FixedTargetReciprocalError

/-!
# Near-prime arc cancellation for the large-prime rows of the (2,2) task

For `n` large and every `D`, the wide-arc integral of the products of two different large-prime
rows `p ≠ q`, `|p - q| ≤ D`, is at most `K (2D+1) n^(19/32)`.

Method. Since the first factor `a` of a row exceeds `L ≥ 1`, its coefficient is a divisor sum of
level `U` only, so a row is a combination of at most `U` geometric progressions with ratios
`e(d p t)`, `d ≤ U` (Part 2). A progression is bounded by a dyadic sum of indicators of the sets
where `d p t` is close to an integer (Part 1). The integral over the wide arcs of a product of two
rows is therefore bounded by volumes of the sets where `d p t` and `d' q t` are both close to
integers on the arcs (Part 3). Arcs whose denominator divides `d` or `d'` are treated one row at
a time (Part 4); on the remaining arcs a point of the set gives a nonzero lattice point `(u, v)`
with `q' ∣ d' q u - d p v ≠ 0`, and these are counted with the divisor bound (Parts 5, 6).
Parts 7 to 9 sum over the progressions, over the pairs of rows, and compare exponents:
`13/24` plus divisor and logarithm losses against `19/32`.

Use of verified modules.
* From `Conjectures.Goldbach.Type2FixedTargetReciprocalError` (Ziyu Yin), by reference: `wide`,
  `wide_measurable`, `divisorPower`, `closePairs`, `closePairs_left`, `closePairs_right`.
* `log2_four` carries the text of the private lemma `log2_le_four_log` of that module. The harmonic
  sum step inside `sum_pairs` adapts three lines of its `wide_row_energy`. The first steps of
  `total_le` (norm inside the integral, integrability on a subset of `[0,1]`, exchange of the
  finite sum and the integral) are patterned on its `closePairs_wide`. The passage from a cover to
  a sum (`vol_union_le`, `integral_le_of_indicators`) follows the idea of its private lemma
  `cover_energy` with new text. The definitions `cU`, `cL`, `cB`, `cH`, `bigP` repeat the bodies of
  the frozen statement (they agree with `cutoffU`, `cutoffL`, `cutoffB`, `arcHeight`, `bigPrimes`).
* The bookkeeping in powers of one small root of `n` (Part 9: `Xr`, `Xr_pow`, the floor and
  logarithm lines at the start of `main`) adapts a few lines of
  `Conjectures.Goldbach.BlueType2B2LargePrimeCap` (shihaoyang0423); that module is not a
  dependency of this file.
Everything else is new.
-/

namespace BNA
noncomputable section
open Finset MeasureTheory

/-- The phase of the frozen statement. -/
def ph (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
def cU (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/16 : ℝ)⌋₊
def cL (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/4 : ℝ)⌋₊
def cB (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
def cH (n : ℕ) : ℕ := 256 * cB n * (Nat.log 2 (n+2))^2
def wd (n : ℕ) : Set ℝ := GoldbachTransitionSquare.wide n (cB n) (cH n)
def bigP (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter (fun p => n.sqrt < p ∧ Nat.Prime p)
def mu (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)
def coef (n p a : ℕ) : ℂ :=
  if cL n < a ∧ cU n < p ∧ a*p ≤ n
  then (((∑ d ∈ a.divisors.filter (fun d => cU n < d), mu d) * Real.log p : ℝ) : ℂ)
  else 0
def rowR (n p : ℕ) (t : ℝ) : ℂ := ∑ a ∈ Finset.range (cB n+1), coef n p a * ph ((a : ℝ)*p*t)
def prs (n D : ℕ) : Finset (ℕ × ℕ) :=
  ((bigP n).product (bigP n)).filter (fun pq : ℕ × ℕ => pq.1 ≠ pq.2 ∧ |(pq.1 : ℤ)-pq.2| ≤ D)

/-! ### Part 1: the phase, geometric progressions and the dyadic bound -/

/-- Points whose multiple by `κ` is within `x` of an integer. -/
def nr (κ x : ℝ) : Set ℝ := {t | ∃ m : ℤ, |κ * t - m| ≤ x}

theorem nr_measurable (κ x : ℝ) : MeasurableSet (nr κ x) := by
  have e : nr κ x = ⋃ m : ℤ, {t : ℝ | |κ * t - m| ≤ x} := by
    ext t; simp [nr]
  rw [e]
  refine MeasurableSet.iUnion fun m => ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem ph_norm (t : ℝ) : ‖ph t‖ = 1 := by simp [ph, Complex.norm_exp]

theorem ph_continuous : Continuous ph := by unfold ph; fun_prop

theorem ph_nat_mul (k : ℕ) (θ : ℝ) : ph ((k:ℝ) * θ) = ph θ ^ k := by
  unfold ph
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ph_sub_int (θ : ℝ) (m : ℤ) : ph (θ - m) = ph θ := by
  unfold ph
  have e : (((2*Real.pi*(θ - m) : ℝ) : ℂ)*Complex.I) =
      ((2*Real.pi*θ : ℝ) : ℂ)*Complex.I - m * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Jordan's inequality for the phase. -/
theorem ph_sub_one_ge (θ : ℝ) (m : ℤ) (h : |θ - m| ≤ 1/2) : 4 * |θ - m| ≤ ‖ph θ - 1‖ := by
  rw [← ph_sub_int θ m]
  set r := θ - m with hr
  have e : ph r = Complex.exp (Complex.I * ((2*Real.pi*r : ℝ):ℂ)) := by unfold ph; rw [mul_comm]
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one]
  have e2 : 2*Real.pi*r/2 = Real.pi * r := by ring
  rw [e2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have key : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    rcases le_total 0 r with h0 | h0
    · rw [abs_of_nonneg h0] at h ⊢
      have hs := Real.mul_le_sin (x := Real.pi * r) (by positivity) (by nlinarith [Real.pi_pos])
      have e3 : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
      rw [e3] at hs
      exact hs.trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at h ⊢
      have hs := Real.mul_le_sin (x := Real.pi * (-r)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have e3 : 2 / Real.pi * (Real.pi * (-r)) = 2 * (-r) := by field_simp
      have e4 : Real.pi * (-r) = -(Real.pi * r) := by ring
      rw [e3, e4, Real.sin_neg] at hs
      exact hs.trans (neg_le_abs _)
  linarith

theorem geom_bound (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (a b : ℕ) :
    ‖∑ k ∈ Finset.Ioc a b, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  rcases le_or_gt a b with hab | hab
  · have e : Finset.Ioc a b = Finset.Ico (a+1) (b+1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [e, geom_sum_Ico hz1 (by omega), norm_div]
    have h2 : ‖z^(b+1) - z^(a+1)‖ ≤ 2 := by
      calc ‖z^(b+1) - z^(a+1)‖ ≤ ‖z^(b+1)‖ + ‖z^(a+1)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_pow, hz]; norm_num
    gcongr
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity

theorem dyad (r S : ℝ) (hr : r ≤ 1/2) (hS0 : 0 ≤ S) (hS2 : S * (2 * r) ≤ 1) :
    ∀ J : ℕ, S ≤ 2 ^ J →
      S ≤ ∑ j ∈ Finset.range (J+1), (2:ℝ)^j * (if r ≤ (1/2:ℝ)^j then 1 else 0) := by
  intro J
  induction J with
  | zero =>
    intro h
    have h1 : r ≤ (1/2:ℝ)^0 := by rw [pow_zero]; linarith
    simp only [zero_add, Finset.sum_range_one, ite_eq_left h1]
    simpa using h
  | succ J ih =>
    intro h
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ j ∈ Finset.range (J+1), (2:ℝ)^j * (if r ≤ (1/2:ℝ)^j then 1 else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    by_cases hc : r ≤ (1/2:ℝ)^(J+1)
    · rw [ite_eq_left hc]; linarith
    · rw [ite_eq_right hc, mul_zero, add_zero]
      apply ih
      have hc := not_le.mp hc
      have h2 : S * (2 * (1/2:ℝ)^(J+1)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) hS0) hS2
      have h3 : (2:ℝ) * (1/2:ℝ)^(J+1) = (1/2)^J := by rw [pow_succ]; ring
      rw [h3] at h2
      have h4 : (1/2:ℝ)^J * 2^J = 1 := by rw [← mul_pow]; norm_num
      have h5 : S = S * (1/2:ℝ)^J * 2^J := by rw [mul_assoc, h4, mul_one]
      rw [h5]
      have h6 : (0:ℝ) < 2^J := by positivity
      nlinarith

theorem geom_dyadic (κ t : ℝ) (a b J : ℕ) (hJ : b - a ≤ 2 ^ J) :
    ‖∑ k ∈ Finset.Ioc a b, ph (κ * t) ^ k‖ ≤
      ∑ j ∈ Finset.range (J+1), (2:ℝ)^j * (nr κ ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t := by
  set S := ‖∑ k ∈ Finset.Ioc a b, ph (κ * t) ^ k‖ with hS
  set r := |κ * t - round (κ * t)| with hr'
  have hr : r ≤ 1/2 := abs_sub_round (κ * t)
  have hS1 : S ≤ 2^J := by
    calc S ≤ ∑ k ∈ Finset.Ioc a b, ‖ph (κ * t) ^ k‖ := norm_sum_le _ _
      _ = ((b - a : ℕ) : ℝ) := by simp [norm_pow, ph_norm]
      _ ≤ 2^J := by exact_mod_cast hJ
  have hS2 : S * (2 * r) ≤ 1 := by
    by_cases hz : ph (κ * t) = 1
    · have h4 := ph_sub_one_ge (κ * t) (round (κ * t)) hr
      rw [hz, sub_self, norm_zero] at h4
      have h0 : r = 0 := le_antisymm (by linarith) (abs_nonneg _)
      rw [h0]; simp
    · have h1 := geom_bound (ph (κ * t)) (ph_norm _) hz a b
      have h2 := ph_sub_one_ge (κ * t) (round (κ * t)) hr
      have hpos : 0 < ‖ph (κ * t) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have h3 : S * ‖ph (κ * t) - 1‖ ≤ 2 := by rwa [le_div_iff₀ hpos] at h1
      have hS0 : 0 ≤ S := norm_nonneg _
      nlinarith
  refine (dyad r S hr (norm_nonneg _) hS2 J hS1).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : r ≤ (1/2:ℝ)^j
  · have hm : t ∈ nr κ ((1/2:ℝ)^j) := ⟨round (κ * t), hc⟩
    rw [ite_eq_left hc, Set.indicator_of_mem hm]
  · rw [ite_eq_right hc, mul_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-! ### Part 2: a row is a combination of at most `U` progressions -/

/-- The progression of step `d` inside the row of `p`. -/
def prog (n p d : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ (Finset.range (cB n+1)).filter (fun a => cL n < a ∧ a*p ≤ n ∧ d ∣ a), ph ((a:ℝ)*p*t)

theorem prog_bound (n p d : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (t : ℝ) (J : ℕ) (hJ : cB n ≤ 2^J) :
    ‖prog n p d t‖ ≤ ∑ j ∈ Finset.range (J+1),
      (2:ℝ)^j * (nr ((d:ℝ)*p) ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t := by
  set hi := min (cB n) (n / p) with hhi
  have hset : (Finset.range (cB n+1)).filter (fun a => cL n < a ∧ a*p ≤ n ∧ d ∣ a) =
      (Finset.Ioc (cL n / d) (hi / d)).image (fun k => d * k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨ha, hL, hn, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hL)
      · apply (Nat.le_div_iff_mul_le (by omega)).mpr
        apply le_min
        · rw [mul_comm]; omega
        · apply (Nat.le_div_iff_mul_le (by omega)).mpr
          rw [mul_comm k d]; exact hn
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      have h1' := (Nat.div_lt_iff_lt_mul (by omega)).mp h1
      have h2' := (Nat.le_div_iff_mul_le (by omega)).mp h2
      have h3 : k * d ≤ cB n := h2'.trans (min_le_left _ _)
      have h4 : k * d ≤ n / p := h2'.trans (min_le_right _ _)
      have h5 := (Nat.le_div_iff_mul_le (by omega)).mp h4
      refine ⟨by rw [mul_comm]; omega, by rw [mul_comm]; exact h1',
        by rw [mul_comm d k]; exact h5, dvd_mul_right _ _⟩
  unfold prog
  rw [hset, Finset.sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h)]
  have hterm : ∀ k ∈ Finset.Ioc (cL n / d) (hi / d),
      ph (((d * k : ℕ):ℝ)*p*t) = ph (((d:ℝ)*p)*t) ^ k := by
    intro k _
    rw [← ph_nat_mul]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  apply geom_dyadic
  calc hi / d - cL n / d ≤ hi / d := Nat.sub_le _ _
    _ ≤ hi := Nat.div_le_self _ _
    _ ≤ cB n := min_le_left _ _
    _ ≤ 2^J := hJ

theorem mu_abs_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  have h := ArithmeticFunction.abs_moebius_le_one (n := d)
  exact_mod_cast h

theorem low_sum (U a : ℕ) (ha : 2 ≤ a) :
    ∑ d ∈ a.divisors.filter (fun d => U < d), mu d =
      - ∑ d ∈ Finset.Icc 1 U, if d ∣ a then mu d else 0 := by
  have hz : ∑ i ∈ a.divisors, ArithmeticFunction.moebius i = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne (by omega)]
  have htot : ∑ d ∈ a.divisors, mu d = 0 := by
    unfold mu; rw [← Int.cast_sum, hz, Int.cast_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not a.divisors (fun d => U < d) mu
  have hset : a.divisors.filter (fun d => ¬ U < d) = (Finset.Icc 1 U).filter (fun d => d ∣ a) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), by omega⟩, h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, by omega⟩, by omega⟩
  have h2 : ∑ d ∈ (Finset.Icc 1 U).filter (fun d => d ∣ a), mu d =
      ∑ d ∈ Finset.Icc 1 U, if d ∣ a then mu d else 0 := Finset.sum_filter _ _
  rw [hset, h2] at hsplit
  linarith

theorem row_eq (n p : ℕ) (hL : 1 ≤ cL n) (hU : cU n < p) (t : ℝ) :
    rowR n p t = -(Real.log p : ℂ) * ∑ d ∈ Finset.Icc 1 (cU n), (mu d : ℂ) * prog n p d t := by
  unfold rowR prog
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : cL n < a ∧ a * p ≤ n
  · have hcoef : coef n p a = (((- ∑ d ∈ Finset.Icc 1 (cU n), if d ∣ a then mu d else 0) *
        Real.log p : ℝ) : ℂ) := by
      unfold coef
      rw [ite_eq_left ⟨hc.1, hU, hc.2⟩, low_sum (cU n) a (by omega)]
    rw [hcoef, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum, neg_mul, neg_mul,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ a
    · have h3 : cL n < a ∧ a * p ≤ n ∧ d ∣ a := ⟨hc.1, hc.2, hd⟩
      rw [ite_eq_left hd, ite_eq_left h3]; ring
    · have h3 : ¬ (cL n < a ∧ a * p ≤ n ∧ d ∣ a) := fun h => hd h.2.2
      rw [ite_eq_right hd, ite_eq_right h3]; simp
  · have hneg : ¬ (cL n < a ∧ cU n < p ∧ a * p ≤ n) := fun h => hc ⟨h.1, h.2.2⟩
    have hcoef : coef n p a = 0 := by
      unfold coef; rw [ite_eq_right hneg]
    rw [hcoef, zero_mul]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    have h3 : ¬ (cL n < a ∧ a * p ≤ n ∧ d ∣ a) := fun h => hc ⟨h.1, h.2.1⟩
    rw [ite_eq_right h3]

theorem row_zero (n p : ℕ) (h : n < p * (cL n + 1)) (t : ℝ) : rowR n p t = 0 := by
  unfold rowR
  refine Finset.sum_eq_zero fun a _ => ?_
  have hcoef : coef n p a = 0 := by
    unfold coef
    rw [ite_eq_right]
    rintro ⟨h1, _, h3⟩
    have : p * (cL n + 1) ≤ a * p := by
      rw [mul_comm]; exact Nat.mul_le_mul_right p h1
    omega
  rw [hcoef, zero_mul]

theorem row_bound (n p : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ cL n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (t : ℝ) (J : ℕ) (hJ : cB n ≤ 2^J) :
    ‖rowR n p t‖ ≤ Real.log n * ∑ d ∈ Finset.Icc 1 (cU n), ∑ j ∈ Finset.range (J+1),
      (2:ℝ)^j * (nr ((d:ℝ)*p) ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t := by
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hU : cU n < p
  · rw [row_eq n p hL hU t, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp1
    apply mul_le_mul (Real.log_le_log hp0 (by exact_mod_cast hpn)) _ (norm_nonneg _) hlogn
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := prog_bound n p d (Finset.mem_Icc.mp hd).1 hp1 t J hJ
    have h2 := mu_abs_le d
    calc |mu d| * ‖prog n p d t‖ ≤ 1 * ‖prog n p d t‖ := by gcongr
      _ = ‖prog n p d t‖ := one_mul _
      _ ≤ _ := h1
  · have h0 : rowR n p t = 0 := by
      unfold rowR
      refine Finset.sum_eq_zero fun a _ => ?_
      have hneg : ¬ (cL n < a ∧ cU n < p ∧ a * p ≤ n) := fun h => hU h.2.1
      have hcoef : coef n p a = 0 := by
        unfold coef; rw [ite_eq_right hneg]
      rw [hcoef, zero_mul]
    rw [h0, norm_zero]
    apply mul_nonneg hlogn
    exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem rowR_continuous (n p : ℕ) : Continuous (rowR n p) := by
  unfold rowR
  refine continuous_finsetSum _ fun a _ => ?_
  exact continuous_const.mul (ph_continuous.comp (by fun_prop))

/-! ### Part 3: volume calculus and the passage from a pointwise bound by indicators to volumes.
The covering idea follows the private lemma `cover_energy` of
`Conjectures.Goldbach.Type2FixedTargetReciprocalError` (Ziyu Yin); the text here is new. -/

theorem vol_union_le {ι : Type*} (I : Finset ι) (s : ι → Set ℝ) (c N : ℝ) (hc : 0 ≤ c)
    (hN : (I.card : ℝ) ≤ N) (h : ∀ i ∈ I, volume (s i) ≤ ENNReal.ofReal c) :
    volume (⋃ i ∈ I, s i) ≤ ENNReal.ofReal (N * c) := by
  calc volume (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, volume (s i) := measure_biUnion_finset_le I s
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal c := Finset.sum_le_sum h
    _ = ENNReal.ofReal (I.card * c) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (N * c) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hc)

theorem vol_union_sum {ι : Type*} (I : Finset ι) (s : ι → Set ℝ) (V : ι → ℝ)
    (hV : ∀ i ∈ I, 0 ≤ V i) (h : ∀ i ∈ I, volume (s i) ≤ ENNReal.ofReal (V i)) :
    volume (⋃ i ∈ I, s i) ≤ ENNReal.ofReal (∑ i ∈ I, V i) := by
  calc volume (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, volume (s i) := measure_biUnion_finset_le I s
    _ ≤ ∑ i ∈ I, ENNReal.ofReal (V i) := Finset.sum_le_sum h
    _ = ENNReal.ofReal (∑ i ∈ I, V i) := (ENNReal.ofReal_sum_of_nonneg hV).symm

theorem vol_union2 (s t : Set ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : volume s ≤ ENNReal.ofReal a) (ht : volume t ≤ ENNReal.ofReal b) :
    volume (s ∪ t) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le s t).trans (add_le_add hs ht)

theorem integral_le_of_indicators {ι : Type*} (I : Finset ι) (S : Set ℝ) (hS : MeasurableSet S)
    (hS01 : S ⊆ Set.Icc 0 1) (g : ℝ → ℝ) (hg : Continuous g)
    (c V : ι → ℝ) (E : ι → Set ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (hE : ∀ i ∈ I, MeasurableSet (E i)) (hV0 : ∀ i ∈ I, 0 ≤ V i)
    (hpt : ∀ t ∈ S, g t ≤ ∑ i ∈ I, c i * (E i).indicator (fun _ => (1:ℝ)) t)
    (hV : ∀ i ∈ I, volume (S ∩ E i) ≤ ENNReal.ofReal (V i)) :
    ∫ t in S, g t ≤ ∑ i ∈ I, c i * V i := by
  have hfin : volume S ≠ ⊤ := by
    have h1 : volume S ≤ volume (Set.Icc (0:ℝ) 1) := measure_mono hS01
    rw [Real.volume_Icc] at h1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hgi : IntegrableOn g S :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS01
  have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) S := integrableOn_const hfin
  have hind : ∀ i ∈ I, IntegrableOn (fun t => c i * (E i).indicator (fun _ => (1:ℝ)) t) S := by
    intro i hi
    exact Integrable.const_mul (hone.indicator (hE i hi)) _
  calc ∫ t in S, g t ≤ ∫ t in S, ∑ i ∈ I, c i * (E i).indicator (fun _ => (1:ℝ)) t :=
        setIntegral_mono_on hgi (integrable_finsetSum _ hind) hS hpt
    _ = ∑ i ∈ I, c i * ∫ t in S, (E i).indicator (fun _ => (1:ℝ)) t := by
        rw [integral_finsetSum _ hind]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i ∈ I, c i * V i := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hc i hi)
        rw [setIntegral_indicator (hE i hi), setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (hV0 i hi) (hV i hi)

theorem int_Icc_card_le (a b : ℤ) (c : ℝ) (hc : 0 ≤ c) (h : (b:ℝ) + 1 - a ≤ c) :
    ((Finset.Icc a b).card : ℝ) ≤ c := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 (b + 1 - a) with h0 | h0
  · have e : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h0]
    have e2 : ((b + 1 - a).toNat : ℝ) = (b:ℝ) + 1 - a := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e2]; exact h
  · rw [Int.toNat_of_nonpos h0.le]; simpa using hc

/-! ### Part 4: an interval meets the near-integer set in small measure -/

theorem vol_Icc_nr (κ x α β : ℝ) (hκ : 0 < κ) (hx : 0 ≤ x) (hαβ : α ≤ β) :
    volume (Set.Icc α β ∩ nr κ x) ≤
      ENNReal.ofReal ((κ * (β - α) + 2 * x + 1) * (2 * x / κ)) := by
  set I : Finset ℤ := Finset.Icc ⌈κ * α - x⌉ ⌊κ * β + x⌋ with hI
  have hsub : Set.Icc α β ∩ nr κ x ⊆
      ⋃ m ∈ I, Set.Icc (((m:ℝ) - x) / κ) (((m:ℝ) + x) / κ) := by
    rintro t ⟨⟨h1, h2⟩, m, hm⟩
    obtain ⟨h3, h4⟩ := abs_le.mp hm
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Int.ceil_le.mpr
      have h5 := mul_le_mul_of_nonneg_left h1 hκ.le
      linarith
    · apply Int.le_floor.mpr
      have h5 := mul_le_mul_of_nonneg_left h2 hκ.le
      linarith
    · constructor
      · rw [div_le_iff₀ hκ]; linarith
      · rw [le_div_iff₀ hκ]; linarith
  have hnn : 0 ≤ κ * (β - α) + 2 * x + 1 := by
    have h1 : 0 ≤ κ * (β - α) := mul_nonneg hκ.le (by linarith)
    linarith
  have hcard : (I.card : ℝ) ≤ κ * (β - α) + 2 * x + 1 := by
    apply int_Icc_card_le _ _ _ hnn
    have h1 := Int.floor_le (κ * β + x)
    have h2 := Int.le_ceil (κ * α - x)
    linarith
  refine (measure_mono hsub).trans ?_
  refine vol_union_le I _ (2 * x / κ) _ (by positivity) hcard ?_
  intro m _
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have e : ((m:ℝ) + x) / κ - ((m:ℝ) - x) / κ = 2 * x / κ := by ring
  rw [e]

/-- The arcs with denominator `q` (all numerators `a ≤ q`). -/
def arcs (h : ℝ) (q : ℕ) : Set ℝ :=
  ⋃ a ∈ Finset.range (q+1), Set.Icc ((a:ℝ)/q - h/q) ((a:ℝ)/q + h/q)

theorem vol_arcs_nr (h κ x : ℝ) (q : ℕ) (hq : 1 ≤ q) (hh : 0 ≤ h) (hκ : 0 < κ) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) :
    volume (arcs h q ∩ nr κ x) ≤ ENNReal.ofReal (8 * x * h + 12 * x * q / κ) := by
  unfold arcs
  rw [Set.iUnion₂_inter]
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hc0 : 0 ≤ (κ * (2*h/q) + 2 * x + 1) * (2 * x / κ) := by positivity
  have hN : ((Finset.range (q+1)).card : ℝ) ≤ 2 * q := by
    rw [Finset.card_range]; push_cast
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hmain := vol_union_le (Finset.range (q+1))
    (fun a => Set.Icc ((a:ℝ)/q - h/q) ((a:ℝ)/q + h/q) ∩ nr κ x)
    ((κ * (2*h/q) + 2 * x + 1) * (2 * x / κ)) (2*q) hc0 hN (fun a _ => by
      have hle : (a:ℝ)/q - h/q ≤ (a:ℝ)/q + h/q := by
        have : 0 ≤ h / q := by positivity
        linarith
      have h1 := vol_Icc_nr κ x ((a:ℝ)/q - h/q) ((a:ℝ)/q + h/q) hκ hx hle
      have e : (a:ℝ)/q + h/q - ((a:ℝ)/q - h/q) = 2*h/q := by ring
      rw [e] at h1
      exact h1)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : 2 * (q:ℝ) * ((κ * (2*h/q) + 2 * x + 1) * (2 * x / κ)) =
      8 * x * h + (2*x+1) * (4 * x * q / κ) := by
    field_simp; ring
  rw [e]
  have h2 : 0 ≤ 4 * x * q / κ := by positivity
  have h3 : (2*x+1) * (4 * x * q / κ) ≤ 3 * (4 * x * q / κ) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have e2 : 12 * x * q / κ = 3 * (4 * x * q / κ) := by ring
  rw [e2]
  linarith

/-! ### Part 5: the lattice count on a dyadic block of denominators -/

/-- Fibre count: numerators `a ≤ q'` with prescribed `d p a` and `d' q a` modulo `q'`. -/
theorem fibre_card (p q d d' q' : ℕ) (u v : ℤ) (_hq' : 1 ≤ q') (hd : 1 ≤ d)
    (hcp : Nat.Coprime q' p) (hcq : Nat.Coprime q' q) :
    ((Finset.range (q'+1)).filter (fun a : ℕ =>
      (q':ℤ) ∣ ((d*p:ℕ):ℤ) * a - u ∧ (q':ℤ) ∣ ((d'*q:ℕ):ℤ) * a - v)).card ≤ Nat.gcd d d' + 1 := by
  set g := Nat.gcd d d' with hg
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  rw [← Finset.card_range (g+1)]
  apply Finset.card_le_card_of_injOn (fun a => g * a / q')
  · intro a ha
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h1 : g * a / q' ≤ g := Nat.div_le_of_le_mul (by nlinarith)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le h1))
  · intro a ha b hb hab
    obtain ⟨_, ha1, ha2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have h1 : (q':ℤ) ∣ ((d*p:ℕ):ℤ) * ((a:ℤ) - b) := by
      have h := dvd_sub ha1 hb1
      have e : ((d*p:ℕ):ℤ) * a - u - (((d*p:ℕ):ℤ) * b - u) = ((d*p:ℕ):ℤ) * ((a:ℤ) - b) := by ring
      rwa [e] at h
    have h2 : (q':ℤ) ∣ ((d'*q:ℕ):ℤ) * ((a:ℤ) - b) := by
      have h := dvd_sub ha2 hb2
      have e : ((d'*q:ℕ):ℤ) * a - v - (((d'*q:ℕ):ℤ) * b - v) = ((d'*q:ℕ):ℤ) * ((a:ℤ) - b) := by
        ring
      rwa [e] at h
    have c1 : IsCoprime (q':ℤ) (p:ℤ) := Nat.isCoprime_iff_coprime.mpr hcp
    have c2 : IsCoprime (q':ℤ) (q:ℤ) := Nat.isCoprime_iff_coprime.mpr hcq
    have h3 : (q':ℤ) ∣ (d:ℤ) * ((a:ℤ) - b) := by
      have h : (q':ℤ) ∣ (p:ℤ) * ((d:ℤ) * ((a:ℤ) - b)) := by
        have e : (p:ℤ) * ((d:ℤ) * ((a:ℤ) - b)) = ((d*p:ℕ):ℤ) * ((a:ℤ) - b) := by push_cast; ring
        rwa [e]
      exact c1.dvd_of_dvd_mul_left h
    have h4 : (q':ℤ) ∣ (d':ℤ) * ((a:ℤ) - b) := by
      have h : (q':ℤ) ∣ (q:ℤ) * ((d':ℤ) * ((a:ℤ) - b)) := by
        have e : (q:ℤ) * ((d':ℤ) * ((a:ℤ) - b)) = ((d'*q:ℕ):ℤ) * ((a:ℤ) - b) := by push_cast; ring
        rwa [e]
      exact c2.dvd_of_dvd_mul_left h
    have h5 : (q':ℤ) ∣ (g:ℤ) * ((a:ℤ) - b) := by
      have e : (g:ℤ) = d * Nat.gcdA d d' + d' * Nat.gcdB d d' := Nat.gcd_eq_gcd_ab d d'
      have e2 : (g:ℤ) * ((a:ℤ) - b) = Nat.gcdA d d' * ((d:ℤ) * ((a:ℤ) - b)) +
          Nat.gcdB d d' * ((d':ℤ) * ((a:ℤ) - b)) := by rw [e]; ring
      rw [e2]
      exact dvd_add (Dvd.dvd.mul_left h3 _) (Dvd.dvd.mul_left h4 _)
    have h6 : (g * a) % q' = (g * b) % q' := by
      have h : ((g * b : ℕ):ℤ) ≡ ((g * a : ℕ):ℤ) [ZMOD q'] := by
        rw [Int.modEq_iff_dvd]
        have e : ((g * a : ℕ):ℤ) - ((g * b : ℕ):ℤ) = (g:ℤ) * ((a:ℤ) - b) := by push_cast; ring
        rwa [e]
      exact (Int.natCast_modEq_iff.mp h).symm
    have h7 : g * a = g * b := by
      have ea := Nat.div_add_mod (g * a) q'
      have eb := Nat.div_add_mod (g * b) q'
      have hab' : g * a / q' = g * b / q' := hab
      rw [← ea, ← eb, h6, hab']
    exact Nat.eq_of_mul_eq_mul_left hg1 h7

/-- The real inequalities behind the lattice point attached to a point of an arc. -/
theorem real_core (q' Q κ₁ κ₂ t a m₁ m₂ h x y : ℝ) (hq'0 : 0 < q') (hq'le : q' ≤ 2*Q)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (ht : t ∈ Set.Icc (a/q' - h/q') (a/q' + h/q')) (hm₁ : |κ₁ * t - m₁| ≤ x)
    (hm₂ : |κ₂ * t - m₂| ≤ y) (hcase : κ₂ * x ≤ κ₁ * y) :
    |κ₁ * a - q' * m₁| ≤ 2 * Q * x + κ₁ * h ∧
      |κ₂ * (κ₁ * a - q' * m₁) - κ₁ * (κ₂ * a - q' * m₂)| ≤ 4 * Q * κ₁ * y := by
  have hsabs : |q' * t - a| ≤ h := by
    obtain ⟨h1, h2⟩ := ht
    have h3 : a/q' * q' = a := by field_simp
    have h4 : h/q' * q' = h := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h1 hq'0.le
    have h6 := mul_le_mul_of_nonneg_right h2 hq'0.le
    rw [sub_mul, h3, h4] at h5
    rw [add_mul, h3, h4] at h6
    rw [abs_le]; constructor <;> linarith
  have hQ0 : 0 ≤ 2 * Q := hq'0.le.trans hq'le
  constructor
  · have e : κ₁ * a - q' * m₁ = q' * (κ₁ * t - m₁) - κ₁ * (q' * t - a) := by ring
    rw [e]
    calc |q' * (κ₁ * t - m₁) - κ₁ * (q' * t - a)|
        ≤ |q' * (κ₁ * t - m₁)| + |κ₁ * (q' * t - a)| := abs_sub _ _
      _ = q' * |κ₁ * t - m₁| + κ₁ * |q' * t - a| := by
          rw [abs_mul, abs_mul, abs_of_pos hq'0, abs_of_pos hκ₁]
      _ ≤ 2 * Q * x + κ₁ * h := by
          have h1 : q' * |κ₁ * t - m₁| ≤ 2 * Q * x := mul_le_mul hq'le hm₁ (abs_nonneg _) hQ0
          have h2 : κ₁ * |q' * t - a| ≤ κ₁ * h := mul_le_mul_of_nonneg_left hsabs hκ₁.le
          linarith
  · have e : κ₂ * (κ₁ * a - q' * m₁) - κ₁ * (κ₂ * a - q' * m₂) =
        q' * (κ₂ * (κ₁ * t - m₁) - κ₁ * (κ₂ * t - m₂)) := by ring
    rw [e, abs_mul, abs_of_pos hq'0]
    have h1 : |κ₂ * (κ₁ * t - m₁) - κ₁ * (κ₂ * t - m₂)| ≤ 2 * κ₁ * y := by
      calc |κ₂ * (κ₁ * t - m₁) - κ₁ * (κ₂ * t - m₂)|
          ≤ |κ₂ * (κ₁ * t - m₁)| + |κ₁ * (κ₂ * t - m₂)| := abs_sub _ _
        _ = κ₂ * |κ₁ * t - m₁| + κ₁ * |κ₂ * t - m₂| := by
            rw [abs_mul, abs_mul, abs_of_pos hκ₁, abs_of_pos hκ₂]
        _ ≤ κ₂ * x + κ₁ * y := add_le_add (mul_le_mul_of_nonneg_left hm₁ hκ₂.le)
            (mul_le_mul_of_nonneg_left hm₂ hκ₁.le)
        _ ≤ 2 * κ₁ * y := by linarith
    calc q' * |κ₂ * (κ₁ * t - m₁) - κ₁ * (κ₂ * t - m₂)|
        ≤ 2 * Q * (2 * κ₁ * y) := mul_le_mul hq'le h1 (abs_nonneg _) hQ0
      _ = 4 * Q * κ₁ * y := by ring

/-- Index sets of the lattice count. -/
def bUs (Xu : ℝ) : Finset ℤ := (Finset.Icc (-⌊Xu⌋) ⌊Xu⌋).erase 0
def bVs (k₁ k₂ : ℕ) (W : ℝ) (u : ℤ) : Finset ℤ :=
  Finset.Icc ⌈((k₂:ℝ) * u - W) / k₁⌉ ⌊((k₂:ℝ) * u + W) / k₁⌋
def bQs (k₁ k₂ Q : ℕ) (u v : ℤ) : Finset ℕ :=
  (((k₂:ℤ) * u - (k₁:ℤ) * v).natAbs.divisors).filter (fun q' => Q ≤ q' ∧ q' < 2 * Q)
def bAs (k₁ k₂ q' : ℕ) (u v : ℤ) : Finset ℕ :=
  (Finset.range (q'+1)).filter (fun a : ℕ => (q':ℤ) ∣ (k₁:ℤ) * a - u ∧ (q':ℤ) ∣ (k₂:ℤ) * a - v)
def bcell (k₁ : ℕ) (h x : ℝ) (q' a : ℕ) (u : ℤ) : Set ℝ :=
  Set.Icc ((a:ℝ)/q' - h/q') ((a:ℝ)/q' + h/q') ∩
    Set.Icc ((a:ℝ)/q' - u/(q' * (k₁:ℝ)) - x/k₁) ((a:ℝ)/q' - u/(q' * (k₁:ℝ)) + x/k₁)

theorem block_cover (k₁ k₂ Q : ℕ) (F : Finset ℕ) (h x y : ℝ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hQ : 1 ≤ Q) (hF : ∀ q' ∈ F, Q ≤ q' ∧ q' < 2 * Q)
    (hcase : (k₂:ℝ) * x ≤ k₁ * y)
    (hu0 : ∀ q' ∈ F, ∀ a, Nat.Coprime a q' → ¬ q' ∣ k₁ * a)
    (hw0 : ∀ u v : ℤ, u ≠ 0 → |(u:ℝ)| ≤ 2 * Q * x + k₁ * h → (k₂:ℤ) * u - (k₁:ℤ) * v ≠ 0) :
    (⋃ q' ∈ F, ⋃ a ∈ (Finset.range (q'+1)).filter (fun a => Nat.Coprime a q'),
        Set.Icc ((a:ℝ)/q' - h/q') ((a:ℝ)/q' + h/q')) ∩ (nr k₁ x ∩ nr k₂ y) ⊆
      ⋃ u ∈ bUs (2 * Q * x + k₁ * h), ⋃ v ∈ bVs k₁ k₂ (4 * Q * k₁ * y) u,
        ⋃ q' ∈ bQs k₁ k₂ Q u v, ⋃ a ∈ bAs k₁ k₂ q' u v, bcell k₁ h x q' a u := by
  rintro t ⟨ht1, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
  obtain ⟨q', hq'mem, ht2⟩ := Set.mem_iUnion₂.mp ht1
  obtain ⟨a, hamem, ht3⟩ := Set.mem_iUnion₂.mp ht2
  obtain ⟨hQq', hq'2Q⟩ := hF q' hq'mem
  obtain ⟨harange, hcop⟩ := Finset.mem_filter.mp hamem
  have hq'1 : 1 ≤ q' := hQ.trans hQq'
  have hq'0 : (0:ℝ) < q' := by exact_mod_cast hq'1
  have hq'le : (q':ℝ) ≤ 2 * Q := by exact_mod_cast hq'2Q.le
  have hκ₁0 : (0:ℝ) < k₁ := by exact_mod_cast hk₁
  have hκ₂0 : (0:ℝ) < k₂ := by exact_mod_cast hk₂
  obtain ⟨hcore1, hcore2⟩ := real_core q' Q k₁ k₂ t a m₁ m₂ h x y hq'0 hq'le hκ₁0 hκ₂0 ht3 hm₁ hm₂
    hcase
  have hur : (((k₁:ℤ) * a - q' * m₁ : ℤ) : ℝ) = (k₁:ℝ) * a - q' * m₁ := by push_cast; ring
  have hvr : (((k₂:ℤ) * a - q' * m₂ : ℤ) : ℝ) = (k₂:ℝ) * a - q' * m₂ := by push_cast; ring
  have hune : (k₁:ℤ) * a - q' * m₁ ≠ 0 := by
    intro h0
    have h1 : (q':ℤ) ∣ ((k₁*a:ℕ):ℤ) := by
      refine ⟨m₁, ?_⟩
      push_cast
      linarith
    exact hu0 q' hq'mem a hcop (Int.natCast_dvd_natCast.mp h1)
  have huabs : |(((k₁:ℤ) * a - q' * m₁ : ℤ) : ℝ)| ≤ 2 * Q * x + k₁ * h := by
    rw [hur]; exact hcore1
  have hwint : (k₂:ℤ) * ((k₁:ℤ) * a - q' * m₁) - (k₁:ℤ) * ((k₂:ℤ) * a - q' * m₂) =
      q' * ((k₁:ℤ) * m₂ - (k₂:ℤ) * m₁) := by ring
  have hwne := hw0 ((k₁:ℤ) * a - q' * m₁) ((k₂:ℤ) * a - q' * m₂) hune huabs
  obtain ⟨hu1, hu2⟩ := abs_le.mp huabs
  have hwabs : |(k₂:ℝ) * (((k₁:ℤ) * a - q' * m₁ : ℤ) : ℝ) - k₁ * (((k₂:ℤ) * a - q' * m₂ : ℤ) : ℝ)|
      ≤ 4 * Q * k₁ * y := by
    rw [hur, hvr]; exact hcore2
  obtain ⟨hw1, hw2⟩ := abs_le.mp hwabs
  refine Set.mem_iUnion₂.mpr ⟨(k₁:ℤ) * a - q' * m₁, ?_, Set.mem_iUnion₂.mpr
    ⟨(k₂:ℤ) * a - q' * m₂, ?_, Set.mem_iUnion₂.mpr ⟨q', ?_, Set.mem_iUnion₂.mpr ⟨a, ?_, ?_⟩⟩⟩⟩
  · unfold bUs
    refine Finset.mem_erase.mpr ⟨hune, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h1 : -((k₁:ℤ) * a - q' * m₁) ≤ ⌊2 * (Q:ℝ) * x + k₁ * h⌋ :=
        Int.le_floor.mpr (by push_cast at hu1 ⊢; linarith)
      linarith
    · exact Int.le_floor.mpr hu2
  · unfold bVs
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · rw [div_le_iff₀ hκ₁0]; linarith
    · rw [le_div_iff₀ hκ₁0]; linarith
  · unfold bQs
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, hQq', hq'2Q⟩
    · exact Int.natCast_dvd.mp ⟨_, hwint⟩
    · exact Int.natAbs_ne_zero.mpr hwne
  · unfold bAs
    refine Finset.mem_filter.mpr ⟨harange, ⟨m₁, ?_⟩, ⟨m₂, ?_⟩⟩
    · ring
    · ring
  · unfold bcell
    refine ⟨ht3, ?_⟩
    have e : (a:ℝ)/q' - (((k₁:ℤ) * a - q' * m₁ : ℤ) : ℝ)/(q' * (k₁:ℝ)) = m₁ / k₁ := by
      rw [hur]; field_simp; ring
    rw [e]
    obtain ⟨he11, he12⟩ := abs_le.mp hm₁
    constructor
    · rw [← sub_div, div_le_iff₀ hκ₁0]; linarith
    · rw [← add_div, le_div_iff₀ hκ₁0]; linarith

theorem bUs_card (Xu : ℝ) (hXu0 : 0 ≤ Xu) : ((bUs Xu).card : ℝ) ≤ 2 * Xu := by
  have hF : 0 ≤ ⌊Xu⌋ := Int.floor_nonneg.mpr hXu0
  have h0mem : (0:ℤ) ∈ Finset.Icc (-⌊Xu⌋) ⌊Xu⌋ := Finset.mem_Icc.mpr ⟨by omega, hF⟩
  have hpos : 1 ≤ (Finset.Icc (-⌊Xu⌋) ⌊Xu⌋).card := Finset.card_pos.mpr ⟨0, h0mem⟩
  have h1 : ((Finset.Icc (-⌊Xu⌋) ⌊Xu⌋).card : ℝ) ≤ 2 * Xu + 1 := by
    apply int_Icc_card_le _ _ _ (by positivity)
    have h2 := Int.floor_le Xu
    push_cast; linarith
  unfold bUs
  rw [Finset.card_erase_of_mem h0mem, Nat.cast_sub hpos]
  push_cast; linarith

theorem bVs_card (k₁ k₂ : ℕ) (W : ℝ) (u : ℤ) (hk₁ : 1 ≤ k₁) (hW : 0 ≤ W) :
    ((bVs k₁ k₂ W u).card : ℝ) ≤ 2 * W / k₁ + 1 := by
  have hκ₁0 : (0:ℝ) < k₁ := by exact_mod_cast hk₁
  unfold bVs
  apply int_Icc_card_le _ _ _ (by positivity)
  have h1 := Int.floor_le (((k₂:ℝ) * u + W) / k₁)
  have h2 := Int.le_ceil (((k₂:ℝ) * u - W) / k₁)
  have e : ((k₂:ℝ) * u + W) / k₁ - ((k₂:ℝ) * u - W) / k₁ = 2 * W / k₁ := by ring
  linarith

theorem bVs_mem (k₁ k₂ : ℕ) (W : ℝ) (u v : ℤ) (hk₁ : 1 ≤ k₁) (hv : v ∈ bVs k₁ k₂ W u) :
    ((((k₂:ℤ) * u - (k₁:ℤ) * v).natAbs : ℕ) : ℝ) ≤ W := by
  have hκ₁0 : (0:ℝ) < k₁ := by exact_mod_cast hk₁
  obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
  have hv1' := Int.ceil_le.mp hv1
  have hv2' := Int.le_floor.mp hv2
  rw [div_le_iff₀ hκ₁0] at hv1'
  rw [le_div_iff₀ hκ₁0] at hv2'
  have h6 : ((((k₂:ℤ) * u - (k₁:ℤ) * v).natAbs : ℕ) : ℝ) = |(k₂:ℝ) * (u:ℝ) - k₁ * v| := by
    have e : (k₂:ℝ) * (u:ℝ) - k₁ * v = (((k₂:ℤ) * u - (k₁:ℤ) * v : ℤ) : ℝ) := by push_cast; ring
    rw [e, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [h6, abs_le]; constructor <;> linarith

theorem bcell_vol (k₁ Q : ℕ) (h x : ℝ) (q' a : ℕ) (u : ℤ) (hQ : 1 ≤ Q) (hQq' : Q ≤ q')
    (hh : 0 ≤ h) :
    volume (bcell k₁ h x q' a u) ≤ ENNReal.ofReal (min (2 * x / k₁) (2 * h / Q)) := by
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQq'r : (Q:ℝ) ≤ q' := by exact_mod_cast hQq'
  have h1 : volume (bcell k₁ h x q' a u) ≤ ENNReal.ofReal (2 * h / Q) := by
    refine (measure_mono Set.inter_subset_left).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    have e : (a:ℝ)/q' + h/q' - ((a:ℝ)/q' - h/q') = 2 * h / q' := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) hQ0 hQq'r
  have h2 : volume (bcell k₁ h x q' a u) ≤ ENNReal.ofReal (2 * x / k₁) := by
    refine (measure_mono Set.inter_subset_right).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    have e : (a:ℝ)/q' - u/(q' * (k₁:ℝ)) + x/k₁ - ((a:ℝ)/q' - u/(q' * (k₁:ℝ)) - x/k₁) =
        2 * x / k₁ := by ring
    rw [e]
  rcases min_choice (2 * x / (k₁:ℝ)) (2 * h / Q) with hm | hm
  · rw [hm]; exact h2
  · rw [hm]; exact h1

theorem block_count (p q d d' Q : ℕ) (h x y T : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hd : 1 ≤ d)
    (hQ : 1 ≤ Q) (hQp : 2 * Q ≤ p) (hQq : 2 * Q ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hh : 0 ≤ h) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, m ≤ 4 * Q * d * p → (m.divisors.card : ℝ) ≤ T) :
    volume (⋃ u ∈ bUs (2 * Q * x + ((d*p:ℕ):ℝ) * h),
        ⋃ v ∈ bVs (d*p) (d'*q) (4 * Q * ((d*p:ℕ):ℝ) * y) u,
        ⋃ q' ∈ bQs (d*p) (d'*q) Q u v, ⋃ a ∈ bAs (d*p) (d'*q) q' u v,
          bcell (d*p) h x q' a u) ≤
      ENNReal.ofReal ((Nat.gcd d d' + 1) * T * (12 * x * h) * (8 * Q * y + 1)) := by
  have hk₁ : 1 ≤ d * p := Nat.mul_pos hd hp.pos
  have hκ₁0 : (0:ℝ) < ((d*p:ℕ):ℝ) := by exact_mod_cast hk₁
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hXu0 : 0 ≤ 2 * (Q:ℝ) * x + ((d*p:ℕ):ℝ) * h := by positivity
  have hW0 : 0 ≤ 4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * y := by positivity
  have hc₀nn : 0 ≤ min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) := le_min (by positivity) (by positivity)
  have hg1nn : (0:ℝ) ≤ (Nat.gcd d d' : ℝ) + 1 := by positivity
  have hA : ∀ u v, ∀ q' ∈ bQs (d*p) (d'*q) Q u v,
      volume (⋃ a ∈ bAs (d*p) (d'*q) q' u v, bcell (d*p) h x q' a u) ≤
        ENNReal.ofReal (((Nat.gcd d d' : ℝ) + 1) * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)) := by
    intro u v q' hq'
    obtain ⟨_, hQq', hq'2Q⟩ := Finset.mem_filter.mp hq'
    have hq'1 : 1 ≤ q' := hQ.trans hQq'
    have hcp : Nat.Coprime q' p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt hq'1 (by omega)))
    have hcq : Nat.Coprime q' q :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (Nat.not_dvd_of_pos_of_lt hq'1 (by omega)))
    have hcard : ((bAs (d*p) (d'*q) q' u v).card : ℝ) ≤ (Nat.gcd d d' : ℝ) + 1 := by
      exact_mod_cast fibre_card p q d d' q' u v hq'1 hd hcp hcq
    exact vol_union_le _ _ _ _ hc₀nn hcard (fun a _ => bcell_vol (d*p) Q h x q' a u hQ hQq' hh)
  have hQv : ∀ u, ∀ v ∈ bVs (d*p) (d'*q) (4 * Q * ((d*p:ℕ):ℝ) * y) u,
      volume (⋃ q' ∈ bQs (d*p) (d'*q) Q u v, ⋃ a ∈ bAs (d*p) (d'*q) q' u v,
          bcell (d*p) h x q' a u) ≤
        ENNReal.ofReal (T * (((Nat.gcd d d' : ℝ) + 1) *
          min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q))) := by
    intro u v hv
    have h1 := bVs_mem (d*p) (d'*q) _ u v hk₁ hv
    have h2 : 4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * y ≤ ((4 * Q * d * p : ℕ) : ℝ) := by
      have h3 : 4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * y ≤ 4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hy1 (by positivity)
      have e : ((4 * Q * d * p : ℕ) : ℝ) = 4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * 1 := by push_cast; ring
      rw [e]; exact h3
    have hnat : (((d'*q:ℕ):ℤ) * u - ((d*p:ℕ):ℤ) * v).natAbs ≤ 4 * Q * d * p := by
      exact_mod_cast h1.trans h2
    have hcard : ((bQs (d*p) (d'*q) Q u v).card : ℝ) ≤ T := by
      refine le_trans ?_ (hT _ hnat)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact vol_union_le _ _ _ T (mul_nonneg hg1nn hc₀nn) hcard (fun q' hq' => hA u v q' hq')
  have hVv : ∀ u ∈ bUs (2 * Q * x + ((d*p:ℕ):ℝ) * h),
      volume (⋃ v ∈ bVs (d*p) (d'*q) (4 * Q * ((d*p:ℕ):ℝ) * y) u,
        ⋃ q' ∈ bQs (d*p) (d'*q) Q u v, ⋃ a ∈ bAs (d*p) (d'*q) q' u v,
          bcell (d*p) h x q' a u) ≤
        ENNReal.ofReal ((8 * Q * y + 1) * (T * (((Nat.gcd d d' : ℝ) + 1) *
          min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)))) := by
    intro u _
    have hcard := bVs_card (d*p) (d'*q) (4 * Q * ((d*p:ℕ):ℝ) * y) u hk₁ hW0
    have e : 2 * (4 * (Q:ℝ) * ((d*p:ℕ):ℝ) * y) / ((d*p:ℕ):ℝ) + 1 = 8 * Q * y + 1 := by
      field_simp; ring
    rw [e] at hcard
    exact vol_union_le _ _ _ _ (mul_nonneg hT0 (mul_nonneg hg1nn hc₀nn)) hcard
      (fun v hv => hQv u v hv)
  have hUv := vol_union_le (bUs (2 * Q * x + ((d*p:ℕ):ℝ) * h))
    (fun u => ⋃ v ∈ bVs (d*p) (d'*q) (4 * Q * ((d*p:ℕ):ℝ) * y) u,
        ⋃ q' ∈ bQs (d*p) (d'*q) Q u v, ⋃ a ∈ bAs (d*p) (d'*q) q' u v,
          bcell (d*p) h x q' a u)
    ((8 * Q * y + 1) * (T * (((Nat.gcd d d' : ℝ) + 1) *
          min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)))) (2 * (2 * Q * x + ((d*p:ℕ):ℝ) * h))
    (mul_nonneg (by positivity) (mul_nonneg hT0 (mul_nonneg hg1nn hc₀nn)))
    (bUs_card _ hXu0) hVv
  refine hUv.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 2 * (Q:ℝ) * x * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) ≤ 4 * x * h := by
    have h2 : min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) ≤ 2 * h / Q := min_le_right _ _
    have h3 : 2 * (Q:ℝ) * x * (2 * h / Q) = 4 * x * h := by field_simp; ring
    have h4 : 0 ≤ 2 * (Q:ℝ) * x := by positivity
    calc 2 * (Q:ℝ) * x * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)
        ≤ 2 * (Q:ℝ) * x * (2 * h / Q) := mul_le_mul_of_nonneg_left h2 h4
      _ = 4 * x * h := h3
  have h2 : ((d*p:ℕ):ℝ) * h * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) ≤ 2 * x * h := by
    have h3 : min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) ≤ 2 * x / ((d*p:ℕ):ℝ) := min_le_left _ _
    have h4 : ((d*p:ℕ):ℝ) * h * (2 * x / ((d*p:ℕ):ℝ)) = 2 * x * h := by field_simp
    have h5 : 0 ≤ ((d*p:ℕ):ℝ) * h := by positivity
    calc ((d*p:ℕ):ℝ) * h * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)
        ≤ ((d*p:ℕ):ℝ) * h * (2 * x / ((d*p:ℕ):ℝ)) := mul_le_mul_of_nonneg_left h3 h5
      _ = 2 * x * h := h4
  have h3 : (2 * (Q:ℝ) * x + ((d*p:ℕ):ℝ) * h) * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q) ≤
      6 * x * h := by rw [add_mul]; linarith
  have h4 : 0 ≤ (8 * Q * y + 1) * (T * ((Nat.gcd d d' : ℝ) + 1)) := by positivity
  calc 2 * (2 * (Q:ℝ) * x + ((d*p:ℕ):ℝ) * h) * ((8 * Q * y + 1) * (T * (((Nat.gcd d d' : ℝ) + 1) *
          min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q))))
      = 2 * ((8 * Q * y + 1) * (T * ((Nat.gcd d d' : ℝ) + 1))) *
          ((2 * (Q:ℝ) * x + ((d*p:ℕ):ℝ) * h) * min (2 * x / ((d*p:ℕ):ℝ)) (2 * h / Q)) := by ring
    _ ≤ 2 * ((8 * Q * y + 1) * (T * ((Nat.gcd d d' : ℝ) + 1))) * (6 * x * h) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Nat.gcd d d' + 1) * T * (12 * x * h) * (8 * Q * y + 1) := by ring

theorem vol_block (p q d d' Q : ℕ) (h x y T : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hd : 1 ≤ d) (hd' : 1 ≤ d') (hd'p : d' < p)
    (hQ : 1 ≤ Q) (hQp : 2 * Q ≤ p) (hQq : 2 * Q ≤ q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hh : 0 ≤ h) (hT0 : 0 ≤ T)
    (hXu : 2 * (Q:ℝ) * x + (d:ℝ) * p * h < p)
    (hcase : (d':ℝ) * q * x ≤ (d:ℝ) * p * y)
    (hT : ∀ m : ℕ, m ≤ 4 * Q * d * p → (m.divisors.card : ℝ) ≤ T) :
    volume ((⋃ q' ∈ (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d ∧ ¬ q' ∣ d'),
        ⋃ a ∈ (Finset.range (q'+1)).filter (fun a => Nat.Coprime a q'),
          Set.Icc ((a:ℝ)/q' - h/q') ((a:ℝ)/q' + h/q')) ∩
        (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y)) ≤
      ENNReal.ofReal ((Nat.gcd d d' + 1) * T * (12 * x * h) * (8 * Q * y + 1)) := by
  have e1 : (d:ℝ) * p = ((d*p:ℕ):ℝ) := by push_cast; ring
  have e2 : (d':ℝ) * q = ((d'*q:ℕ):ℝ) := by push_cast; ring
  rw [e1] at hXu hcase
  rw [e2] at hcase
  rw [e1, e2]
  have hk₁ : 1 ≤ d * p := Nat.mul_pos hd hp.pos
  have hk₂ : 1 ≤ d' * q := Nat.mul_pos hd' hq.pos
  have hF : ∀ q' ∈ (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d ∧ ¬ q' ∣ d'),
      Q ≤ q' ∧ q' < 2 * Q := fun q' hq' => Finset.mem_Ico.mp (Finset.mem_filter.mp hq').1
  have hu0 : ∀ q' ∈ (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d ∧ ¬ q' ∣ d'),
      ∀ a, Nat.Coprime a q' → ¬ q' ∣ d * p * a := by
    intro q' hq' a hcop hdvd
    obtain ⟨hI, hnd, _⟩ := Finset.mem_filter.mp hq'
    obtain ⟨hQq', hq'2Q⟩ := Finset.mem_Ico.mp hI
    have hcp : Nat.Coprime q' p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt (hQ.trans hQq') (by omega)))
    have h3 : q' ∣ d*p := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    exact hnd (Nat.Coprime.dvd_of_dvd_mul_right hcp h3)
  have hw0 : ∀ u v : ℤ, u ≠ 0 → |(u:ℝ)| ≤ 2 * Q * x + ((d*p:ℕ):ℝ) * h →
      ((d'*q:ℕ):ℤ) * u - ((d*p:ℕ):ℤ) * v ≠ 0 := by
    intro u v hune huabs h0
    have h1 : (p:ℤ) ∣ ((d'*q:ℕ):ℤ) * u := by
      refine ⟨(d:ℤ) * v, ?_⟩
      have h2 : ((d'*q:ℕ):ℤ) * u = ((d*p:ℕ):ℤ) * v := by linarith
      rw [h2]; push_cast; ring
    have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpi.dvd_or_dvd h1 with h2 | h2
    · have h3 : p ∣ d'*q := Int.natCast_dvd_natCast.mp h2
      rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
      · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h4)
    · have h3 : p ∣ u.natAbs := Int.natCast_dvd.mp h2
      have h4 : p ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hune) h3
      have h5 : (p:ℝ) ≤ |(u:ℝ)| := by
        have h6 : ((u.natAbs : ℕ) : ℝ) = |(u:ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [← h6]; exact_mod_cast h4
      linarith
  refine (measure_mono (block_cover (d*p) (d'*q) Q _ h x y hk₁ hk₂ hQ hF hcase hu0 hw0)).trans ?_
  exact block_count p q d d' Q h x y T hp hq hd hQ hQp hQq hx hy hy1 hh hT0 hT

/-! ### Part 6: the wide arcs against two progressions -/

/-- A dyadic block of arcs whose denominators divide neither `d` nor `d'`. -/
def blk (h : ℝ) (d d' Q : ℕ) : Set ℝ :=
  ⋃ q' ∈ (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d ∧ ¬ q' ∣ d'),
    ⋃ a ∈ (Finset.range (q'+1)).filter (fun a => Nat.Coprime a q'),
      Set.Icc ((a:ℝ)/q' - h/q') ((a:ℝ)/q' + h/q')

theorem blk_comm (h : ℝ) (d d' Q : ℕ) : blk h d d' Q = blk h d' d Q := by
  unfold blk
  have e : (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d ∧ ¬ q' ∣ d') =
      (Finset.Ico Q (2*Q)).filter (fun q' => ¬ q' ∣ d' ∧ ¬ q' ∣ d) :=
    Finset.filter_congr (fun q' _ => and_comm)
  rw [e]

theorem vol_blk (p q d d' Q : ℕ) (h x y T : ℝ) (M : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hd : 1 ≤ d) (hd' : 1 ≤ d') (hd'p : d' < p)
    (hdq : d < q) (hQ : 1 ≤ Q) (hQp : 2 * Q ≤ p) (hQq : 2 * Q ≤ q)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hh : 0 ≤ h) (hT0 : 0 ≤ T)
    (hXu : 2 * (Q:ℝ) + (d:ℝ) * p * h < p) (hXv : 2 * (Q:ℝ) + (d':ℝ) * q * h < q)
    (hM1 : 4 * Q * d * p ≤ M) (hM2 : 4 * Q * d' * q ≤ M)
    (hT : ∀ m : ℕ, m ≤ M → (m.divisors.card : ℝ) ≤ T) :
    volume (blk h d d' Q ∩ (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y)) ≤
      ENNReal.ofReal ((Nat.gcd d d' + 1) * T * (12 * h) * (8 * Q * (x * y) + (x + y))) := by
  have hQ0 : (0:ℝ) ≤ Q := Nat.cast_nonneg _
  have hg : (0:ℝ) ≤ (Nat.gcd d d' : ℝ) + 1 := by positivity
  have hpre : 0 ≤ ((Nat.gcd d d' : ℝ) + 1) * T * (12 * h) := by positivity
  rcases le_total ((d':ℝ) * q * x) ((d:ℝ) * p * y) with hc | hc
  · have hXu' : 2 * (Q:ℝ) * x + (d:ℝ) * p * h < p := by
      have h1 : 2 * (Q:ℝ) * x ≤ 2 * (Q:ℝ) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      linarith
    refine (vol_block p q d d' Q h x y T hp hq hpq hd hd' hd'p hQ hQp hQq hx hy hy1 hh hT0 hXu' hc
      (fun m hm => hT m (hm.trans hM1))).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : ((Nat.gcd d d' : ℝ) + 1) * T * (12 * x * h) * (8 * Q * y + 1) =
        ((Nat.gcd d d' : ℝ) + 1) * T * (12 * h) * (8 * Q * (x * y) + x) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hpre
    linarith
  · rw [blk_comm, Set.inter_comm (nr ((d:ℝ)*p) x) (nr ((d':ℝ)*q) y)]
    have hXv' : 2 * (Q:ℝ) * y + (d':ℝ) * q * h < q := by
      have h1 : 2 * (Q:ℝ) * y ≤ 2 * (Q:ℝ) * 1 := mul_le_mul_of_nonneg_left hy1 (by positivity)
      linarith
    refine (vol_block q p d' d Q h y x T hq hp (Ne.symm hpq) hd' hd hdq hQ hQq hQp hy hx hx1 hh hT0
      hXv' hc (fun m hm => hT m (hm.trans hM2))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.gcd_comm d' d]
    have e : ((Nat.gcd d d' : ℝ) + 1) * T * (12 * y * h) * (8 * Q * x + 1) =
        ((Nat.gcd d d' : ℝ) + 1) * T * (12 * h) * (8 * Q * (x * y) + y) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hpre
    linarith

theorem vol_aligned (h x T : ℝ) (B d p : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (_hT0 : 0 ≤ T) (hT : (d.divisors.card : ℝ) ≤ T) :
    volume ((⋃ q' ∈ (Finset.Icc 1 B).filter (fun q' => q' ∣ d), arcs h q') ∩ nr ((d:ℝ)*p) x) ≤
      ENNReal.ofReal (T * (8 * x * h + 12 * x / p)) := by
  rw [Set.iUnion₂_inter]
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hcard : (((Finset.Icc 1 B).filter (fun q' => q' ∣ d)).card : ℝ) ≤ T := by
    refine le_trans ?_ hT
    have hsub : (Finset.Icc 1 B).filter (fun q' => q' ∣ d) ⊆ d.divisors := by
      intro q' hq'
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq').2, by omega⟩
    exact_mod_cast Finset.card_le_card hsub
  refine vol_union_le _ _ _ T (by positivity) hcard ?_
  intro q' hq'
  obtain ⟨hI, hdvd⟩ := Finset.mem_filter.mp hq'
  have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hI).1
  have hq'd : (q':ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd hdvd
  refine (vol_arcs_nr h ((d:ℝ)*p) x q' hq'1 hh (by positivity) hx hx1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 12 * x * q' / ((d:ℝ) * p) ≤ 12 * x / p := by
    rw [div_le_div_iff₀ (by positivity) hp0]
    have h2 : 12 * x * q' * p ≤ 12 * x * d * p := by
      apply mul_le_mul_of_nonneg_right _ hp0.le
      exact mul_le_mul_of_nonneg_left hq'd (by positivity)
    linarith
  linarith

theorem wd_cover (n d d' : ℕ) :
    Set.Icc (0:ℝ) 1 ∩ wd n ⊆
      (⋃ q' ∈ (Finset.Icc 1 (cB n)).filter (fun q' => q' ∣ d), arcs ((cH n:ℝ)/n) q') ∪
      (⋃ q' ∈ (Finset.Icc 1 (cB n)).filter (fun q' => q' ∣ d'), arcs ((cH n:ℝ)/n) q') ∪
      ⋃ i ∈ Finset.range (Nat.log 2 (cB n) + 1), blk ((cH n:ℝ)/n) d d' (2^i) := by
  rintro t ⟨_, q', a, hq'1, hq'B, haq, hcop, habs⟩
  have harc : t ∈ Set.Icc ((a:ℝ)/q' - ((cH n:ℝ)/n)/q') ((a:ℝ)/q' + ((cH n:ℝ)/n)/q') := by
    rw [div_mul_eq_div_div_swap] at habs
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    constructor <;> linarith
  have hamem : a ∈ Finset.range (q'+1) := Finset.mem_range.mpr (by omega)
  by_cases h1 : q' ∣ d
  · left; left
    exact Set.mem_iUnion₂.mpr ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'1, hq'B⟩, h1⟩,
      Set.mem_iUnion₂.mpr ⟨a, hamem, harc⟩⟩
  · by_cases h2 : q' ∣ d'
    · left; right
      exact Set.mem_iUnion₂.mpr ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'1, hq'B⟩, h2⟩,
        Set.mem_iUnion₂.mpr ⟨a, hamem, harc⟩⟩
    · right
      refine Set.mem_iUnion₂.mpr ⟨Nat.log 2 q', Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Nat.log_mono_right hq'B)
      · unfold blk
        have h3 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q'
        rw [pow_succ] at h3
        exact Set.mem_iUnion₂.mpr ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.pow_log_le_self 2 (by omega), by omega⟩, h1, h2⟩,
          Set.mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨hamem, hcop⟩, harc⟩⟩

theorem sum_two_pow (m : ℕ) : ∑ i ∈ Finset.range m, (2:ℝ)^i = 2^m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- The volume bound for one pair of progressions. -/
def Vb (n p q d d' : ℕ) (x y T : ℝ) : ℝ :=
  T * (8 * x * ((cH n:ℝ)/n) + 12 * x / p) + T * (8 * y * ((cH n:ℝ)/n) + 12 * y / q) +
    ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) *
      (16 * cB n * (x * y) + ((Nat.log 2 (cB n) : ℝ) + 1) * (x + y))

theorem vol_wide (n p q d d' : ℕ) (x y T : ℝ) (M : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hd : 1 ≤ d) (hd' : 1 ≤ d') (hd'p : d' < p)
    (hdq : d < q) (hB : 1 ≤ cB n) (hBp : 2 * cB n ≤ p) (hBq : 2 * cB n ≤ q)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hT0 : 0 ≤ T)
    (hXu : 2 * (cB n:ℝ) + (d:ℝ) * p * ((cH n:ℝ)/n) < p)
    (hXv : 2 * (cB n:ℝ) + (d':ℝ) * q * ((cH n:ℝ)/n) < q)
    (hM1 : 4 * cB n * d * p ≤ M) (hM2 : 4 * cB n * d' * q ≤ M)
    (hT : ∀ m : ℕ, m ≤ M → (m.divisors.card : ℝ) ≤ T) :
    volume ((Set.Icc (0:ℝ) 1 ∩ wd n) ∩ (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y)) ≤
      ENNReal.ofReal (Vb n p q d d' x y T) := by
  have hh : 0 ≤ (cH n:ℝ)/n := by positivity
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hsub : (Set.Icc (0:ℝ) 1 ∩ wd n) ∩ (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y) ⊆
      ((⋃ q' ∈ (Finset.Icc 1 (cB n)).filter (fun q' => q' ∣ d), arcs ((cH n:ℝ)/n) q') ∩
          nr ((d:ℝ)*p) x) ∪
      ((⋃ q' ∈ (Finset.Icc 1 (cB n)).filter (fun q' => q' ∣ d'), arcs ((cH n:ℝ)/n) q') ∩
          nr ((d':ℝ)*q) y) ∪
      ⋃ i ∈ Finset.range (Nat.log 2 (cB n) + 1),
        (blk ((cH n:ℝ)/n) d d' (2^i) ∩ (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y)) := by
    rintro t ⟨ht, hE, hE'⟩
    rcases wd_cover n d d' ht with (h1 | h1) | h1
    · left; left; exact ⟨h1, hE⟩
    · left; right; exact ⟨h1, hE'⟩
    · right
      obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp h1
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hti, hE, hE'⟩
  refine (measure_mono hsub).trans ?_
  have hdM : d ≤ M := by
    have h1 : d ≤ 4 * cB n * d * p := by
      have h2 : 1 ≤ 4 * cB n * p := Nat.mul_pos (by omega) hp.pos
      calc d = 1 * d := (one_mul d).symm
        _ ≤ (4 * cB n * p) * d := Nat.mul_le_mul_right d h2
        _ = 4 * cB n * d * p := by ring
    exact h1.trans hM1
  have hd'M : d' ≤ M := by
    have h1 : d' ≤ 4 * cB n * d' * q := by
      have h2 : 1 ≤ 4 * cB n * q := Nat.mul_pos (by omega) hq.pos
      calc d' = 1 * d' := (one_mul d').symm
        _ ≤ (4 * cB n * q) * d' := Nat.mul_le_mul_right d' h2
        _ = 4 * cB n * d' * q := by ring
    exact h1.trans hM2
  have hA1 := vol_aligned ((cH n:ℝ)/n) x T (cB n) d p hd hp.pos hh hx hx1 hT0 (hT d hdM)
  have hA2 := vol_aligned ((cH n:ℝ)/n) y T (cB n) d' q hd' hq.pos hh hy hy1 hT0 (hT d' hd'M)
  have hpre : 0 ≤ ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) := by positivity
  have hblocks := vol_union_sum (Finset.range (Nat.log 2 (cB n) + 1))
    (fun i => blk ((cH n:ℝ)/n) d d' (2^i) ∩ (nr ((d:ℝ)*p) x ∩ nr ((d':ℝ)*q) y))
    (fun i => ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) *
      (8 * (2:ℝ)^i * (x * y) + (x + y)))
    (fun i _ => mul_nonneg hpre (by positivity))
    (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      have h2i : 2^i ≤ cB n :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
      have h2ir : ((2^i:ℕ):ℝ) ≤ cB n := by exact_mod_cast h2i
      have e : ((2^i:ℕ):ℝ) = (2:ℝ)^i := by push_cast; rfl
      have hb := vol_blk p q d d' (2^i) ((cH n:ℝ)/n) x y T M hp hq hpq hd hd' hd'p hdq
        Nat.one_le_two_pow (by omega) (by omega) hx hx1 hy hy1 hh hT0 (by linarith) (by linarith)
        (le_trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_right d
          (Nat.mul_le_mul_left 4 h2i))) hM1)
        (le_trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_right d'
          (Nat.mul_le_mul_left 4 h2i))) hM2) hT
      rw [e] at hb
      exact hb)
  have hbsum : ∑ i ∈ Finset.range (Nat.log 2 (cB n) + 1),
      ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) * (8 * (2:ℝ)^i * (x * y) + (x + y)) ≤
      ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) *
        (16 * cB n * (x * y) + ((Nat.log 2 (cB n) : ℝ) + 1) * (x + y)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hpre
    have hs : ∑ i ∈ Finset.range (Nat.log 2 (cB n) + 1), (8 * (2:ℝ)^i * (x * y) + (x + y)) =
        8 * (∑ i ∈ Finset.range (Nat.log 2 (cB n) + 1), (2:ℝ)^i) * (x * y) +
          ((Nat.log 2 (cB n) : ℝ) + 1) * (x + y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      push_cast; ring
    rw [hs, sum_two_pow]
    have h1 : (2:ℝ)^(Nat.log 2 (cB n) + 1) ≤ 2 * cB n := by
      have h2 : 2^(Nat.log 2 (cB n)) ≤ cB n := Nat.pow_log_le_self 2 (by omega)
      have h3 : ((2^(Nat.log 2 (cB n)) : ℕ) : ℝ) ≤ cB n := by exact_mod_cast h2
      rw [pow_succ]; push_cast at h3; linarith
    have h2 : 0 ≤ x * y := mul_nonneg hx hy
    nlinarith
  unfold Vb
  refine vol_union2 _ _ _ _ (by positivity) (mul_nonneg hpre (by positivity))
    (vol_union2 _ _ _ _ (by positivity) (by positivity) hA1 hA2)
    (hblocks.trans (ENNReal.ofReal_le_ofReal hbsum))

/-! ### Part 7: one pair of rows -/

theorem ind_inter (s t : Set ℝ) (x : ℝ) :
    (s ∩ t).indicator (fun _ => (1:ℝ)) x =
      s.indicator (fun _ => (1:ℝ)) x * t.indicator (fun _ => (1:ℝ)) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator, hs, ht]

theorem prod_sums {α β : Type*} (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) :
    (∑ a ∈ s, f a) * (∑ b ∈ t, g b) = ∑ i ∈ s ×ˢ t, f i.1 * g i.2 := by
  rw [Finset.sum_mul_sum, Finset.sum_product]

theorem jj_sum (N : ℕ) (A₁ A₂ C : ℝ) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N, (2:ℝ)^j * 2^j' *
      (A₁ * (1/2:ℝ)^j + A₂ * (1/2:ℝ)^j' + C * ((1/2:ℝ)^j * (1/2:ℝ)^j')) =
      (A₁ + A₂) * (N * (2^N - 1)) + C * (N:ℝ)^2 := by
  have h1 : ∀ j : ℕ, (2:ℝ)^j * (1/2:ℝ)^j = 1 := fun j => by rw [← mul_pow]; norm_num
  have h2 : ∀ j j' : ℕ, (2:ℝ)^j * 2^j' *
      (A₁ * (1/2:ℝ)^j + A₂ * (1/2:ℝ)^j' + C * ((1/2:ℝ)^j * (1/2:ℝ)^j')) =
      A₁ * 2^j' + A₂ * 2^j + C := by
    intro j j'
    have e1 := h1 j
    have e2 := h1 j'
    calc (2:ℝ)^j * 2^j' * (A₁ * (1/2:ℝ)^j + A₂ * (1/2:ℝ)^j' + C * ((1/2:ℝ)^j * (1/2:ℝ)^j'))
        = A₁ * 2^j' * ((2:ℝ)^j * (1/2:ℝ)^j) + A₂ * 2^j * ((2:ℝ)^j' * (1/2:ℝ)^j') +
          C * (((2:ℝ)^j * (1/2:ℝ)^j) * ((2:ℝ)^j' * (1/2:ℝ)^j')) := by ring
      _ = A₁ * 2^j' + A₂ * 2^j + C := by rw [e1, e2]; ring
  simp_rw [h2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_two_pow]
  ring

theorem gcd_sum_le (d U : ℕ) (hd : 1 ≤ d) :
    ∑ d' ∈ Finset.Icc 1 U, Nat.gcd d d' ≤ U * d.divisors.card := by
  calc ∑ d' ∈ Finset.Icc 1 U, Nat.gcd d d'
      ≤ ∑ d' ∈ Finset.Icc 1 U, ∑ g ∈ d.divisors, if g ∣ d' then g else 0 := by
        refine Finset.sum_le_sum fun d' _ => ?_
        have hmem : Nat.gcd d d' ∈ d.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d d', by omega⟩
        have h1 := Finset.single_le_sum (f := fun g => if g ∣ d' then g else 0)
          (fun g _ => Nat.zero_le _) hmem
        have h2 : (if Nat.gcd d d' ∣ d' then Nat.gcd d d' else 0) = Nat.gcd d d' :=
          ite_eq_left (Nat.gcd_dvd_right d d')
        rw [← h2]; exact h1
    _ = ∑ g ∈ d.divisors, ∑ d' ∈ Finset.Icc 1 U, if g ∣ d' then g else 0 := Finset.sum_comm
    _ ≤ ∑ _g ∈ d.divisors, U := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have h1 : ((Finset.Icc 1 U).filter (fun d' => g ∣ d')).card = U / g := by
          have h2 := Nat.Ioc_filter_dvd_card_eq_div U g
          have h3 : Finset.Ioc 0 U = Finset.Icc 1 U := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
          rwa [h3] at h2
        rw [h1]; exact Nat.div_mul_le_self U g
    _ = U * d.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The bound for one pair of rows. -/
def PB (n p q : ℕ) (T : ℝ) : ℝ :=
  (Real.log n)^2 * ((cU n:ℝ) * ((cU n:ℝ) * (T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) *
      (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
    (cU n:ℝ) * (T + 1) * (T * ((cH n:ℝ)/n) * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2))))

theorem pair_sum (n p q : ℕ) (T : ℝ) (hT1 : 1 ≤ T) (hB : 1 ≤ cB n)
    (hTd : ∀ d ∈ Finset.Icc 1 (cU n), (d.divisors.card : ℝ) ≤ T) :
    ∑ d ∈ Finset.Icc 1 (cU n), ∑ d' ∈ Finset.Icc 1 (cU n), (Real.log n)^2 *
      ∑ j ∈ Finset.range (Nat.log 2 (cB n) + 2), ∑ j' ∈ Finset.range (Nat.log 2 (cB n) + 2),
        (2:ℝ)^j * 2^j' * Vb n p q d d' ((1/2:ℝ)^j) ((1/2:ℝ)^j') T ≤ PB n p q T := by
  have hh : 0 ≤ (cH n:ℝ)/n := by positivity
  have hw0 : 0 ≤ 16 * ((cH n:ℝ)/n) + 12 / (p:ℝ) + 12 / (q:ℝ) := by positivity
  have hBn1 : (1:ℝ) ≤ cB n := by exact_mod_cast hB
  have hlam0 : (0:ℝ) ≤ (Nat.log 2 (cB n) : ℝ) := Nat.cast_nonneg _
  have hNlam : ((Nat.log 2 (cB n) + 2 : ℕ) : ℝ) = (Nat.log 2 (cB n) : ℝ) + 2 := by push_cast; ring
  have hN0 : (0:ℝ) ≤ ((Nat.log 2 (cB n) + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow : (2:ℝ)^(Nat.log 2 (cB n) + 2) ≤ 4 * (cB n:ℝ) := by
    have h2 : 2^(Nat.log 2 (cB n)) ≤ cB n := Nat.pow_log_le_self 2 (by omega)
    have h3 : ((2^(Nat.log 2 (cB n)) : ℕ) : ℝ) ≤ cB n := by exact_mod_cast h2
    rw [pow_add]; push_cast at h3; linarith
  have hT0 : 0 ≤ T := by linarith
  have hb0 : 0 ≤ T * ((cH n:ℝ)/n) * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2) := by
    positivity
  have hdd : ∀ d d' : ℕ,
      (∑ j ∈ Finset.range (Nat.log 2 (cB n) + 2), ∑ j' ∈ Finset.range (Nat.log 2 (cB n) + 2),
        (2:ℝ)^j * 2^j' * Vb n p q d d' ((1/2:ℝ)^j) ((1/2:ℝ)^j') T) ≤
      T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) * (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)) +
        ((Nat.gcd d d' : ℝ) + 1) *
          (T * ((cH n:ℝ)/n) * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2)) := by
    intro d d'
    have hg10 : (0:ℝ) ≤ (Nat.gcd d d' : ℝ) + 1 := by positivity
    have hVb : ∀ x y : ℝ, Vb n p q d d' x y T =
        (T * (8 * ((cH n:ℝ)/n) + 12 / p) + ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) *
            ((Nat.log 2 (cB n) : ℝ) + 1)) * x +
        (T * (8 * ((cH n:ℝ)/n) + 12 / q) + ((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) *
            ((Nat.log 2 (cB n) : ℝ) + 1)) * y +
        (((Nat.gcd d d' : ℝ) + 1) * T * (12 * ((cH n:ℝ)/n)) * (16 * cB n)) * (x * y) := by
      intro x y; unfold Vb; ring
    simp_rw [hVb]
    rw [jj_sum]
    have hA : 0 ≤ T * (8 * ((cH n:ℝ)/n) + 12 / (p:ℝ)) + ((Nat.gcd d d' : ℝ) + 1) * T *
        (12 * ((cH n:ℝ)/n)) * ((Nat.log 2 (cB n) : ℝ) + 1) +
        (T * (8 * ((cH n:ℝ)/n) + 12 / (q:ℝ)) + ((Nat.gcd d d' : ℝ) + 1) * T *
        (12 * ((cH n:ℝ)/n)) * ((Nat.log 2 (cB n) : ℝ) + 1)) := by positivity
    have hS : (2:ℝ)^(Nat.log 2 (cB n) + 2) - 1 ≤ 4 * (cB n:ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hN0) hA
    refine (add_le_add h1 le_rfl).trans ?_
    rw [hNlam]
    have h2 : 0 ≤ ((Nat.gcd d d' : ℝ) + 1) * T * ((cH n:ℝ)/n) * (cB n:ℝ) *
        ((Nat.log 2 (cB n) : ℝ) + 2) := by positivity
    have h3 : ((Nat.gcd d d' : ℝ) + 1) * T * ((cH n:ℝ)/n) * (cB n:ℝ) *
        ((Nat.log 2 (cB n) : ℝ) + 2) * (96 * ((Nat.log 2 (cB n) : ℝ) + 1) +
          192 * ((Nat.log 2 (cB n) : ℝ) + 2)) ≤
        ((Nat.gcd d d' : ℝ) + 1) * T * ((cH n:ℝ)/n) * (cB n:ℝ) *
        ((Nat.log 2 (cB n) : ℝ) + 2) * (288 * ((Nat.log 2 (cB n) : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    linarith
  have hd : ∀ d ∈ Finset.Icc 1 (cU n), ∑ d' ∈ Finset.Icc 1 (cU n), (Real.log n)^2 *
      ∑ j ∈ Finset.range (Nat.log 2 (cB n) + 2), ∑ j' ∈ Finset.range (Nat.log 2 (cB n) + 2),
        (2:ℝ)^j * 2^j' * Vb n p q d d' ((1/2:ℝ)^j) ((1/2:ℝ)^j') T ≤
      (Real.log n)^2 * ((cU n:ℝ) * (T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) *
          (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
        (cU n:ℝ) * (T + 1) * (T * ((cH n:ℝ)/n) *
          (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2))) := by
    intro d hdm
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdm).1
    have hg : ∑ d' ∈ Finset.Icc 1 (cU n), ((Nat.gcd d d' : ℝ) + 1) ≤ (cU n:ℝ) * (T + 1) := by
      have h1 := gcd_sum_le d (cU n) hd1
      have h2 : (∑ d' ∈ Finset.Icc 1 (cU n), (Nat.gcd d d' : ℝ)) ≤ (cU n:ℝ) * T := by
        calc (∑ d' ∈ Finset.Icc 1 (cU n), (Nat.gcd d d' : ℝ))
            = ((∑ d' ∈ Finset.Icc 1 (cU n), Nat.gcd d d' : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ((cU n * d.divisors.card : ℕ) : ℝ) := by exact_mod_cast h1
          _ = (cU n:ℝ) * (d.divisors.card : ℝ) := by push_cast; ring
          _ ≤ (cU n:ℝ) * T := mul_le_mul_of_nonneg_left (hTd d hdm) (Nat.cast_nonneg _)
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      linarith
    calc ∑ d' ∈ Finset.Icc 1 (cU n), (Real.log n)^2 *
          ∑ j ∈ Finset.range (Nat.log 2 (cB n) + 2), ∑ j' ∈ Finset.range (Nat.log 2 (cB n) + 2),
            (2:ℝ)^j * 2^j' * Vb n p q d d' ((1/2:ℝ)^j) ((1/2:ℝ)^j') T
        ≤ ∑ d' ∈ Finset.Icc 1 (cU n), (Real.log n)^2 *
            (T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) *
              (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)) +
            ((Nat.gcd d d' : ℝ) + 1) *
              (T * ((cH n:ℝ)/n) * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2))) :=
          Finset.sum_le_sum fun d' _ => mul_le_mul_of_nonneg_left (hdd d d') (sq_nonneg _)
      _ = (Real.log n)^2 * ((cU n:ℝ) * (T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) *
              (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
            (∑ d' ∈ Finset.Icc 1 (cU n), ((Nat.gcd d d' : ℝ) + 1)) *
              (T * ((cH n:ℝ)/n) * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, ← Finset.sum_mul]
          simp only [Nat.add_sub_cancel]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have h5 := mul_le_mul_of_nonneg_right hg hb0
          linarith
  calc ∑ d ∈ Finset.Icc 1 (cU n), ∑ d' ∈ Finset.Icc 1 (cU n), (Real.log n)^2 *
        ∑ j ∈ Finset.range (Nat.log 2 (cB n) + 2), ∑ j' ∈ Finset.range (Nat.log 2 (cB n) + 2),
          (2:ℝ)^j * 2^j' * Vb n p q d d' ((1/2:ℝ)^j) ((1/2:ℝ)^j') T
      ≤ ∑ _d ∈ Finset.Icc 1 (cU n), (Real.log n)^2 * ((cU n:ℝ) *
          (T * (16 * ((cH n:ℝ)/n) + 12 / p + 12 / q) *
          (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
        (cU n:ℝ) * (T + 1) * (T * ((cH n:ℝ)/n) *
          (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2))) := Finset.sum_le_sum hd
    _ = PB n p q T := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        unfold PB; ring

theorem pair_integral (n p q : ℕ) (T : ℝ) (M : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ cL n) (hB : 1 ≤ cB n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ≤ n) (hqn : q ≤ n)
    (hUp : cU n < p) (hUq : cU n < q) (hBp : 2 * cB n ≤ p) (hBq : 2 * cB n ≤ q)
    (hXp : 2 * (cB n:ℝ) + (cU n:ℝ) * p * ((cH n:ℝ)/n) < p)
    (hXq : 2 * (cB n:ℝ) + (cU n:ℝ) * q * ((cH n:ℝ)/n) < q)
    (hM : 4 * cB n * cU n * n ≤ M) (hT1 : 1 ≤ T)
    (hT : ∀ m : ℕ, m ≤ M → (m.divisors.card : ℝ) ≤ T) :
    ∫ t in Set.Icc (0:ℝ) 1 ∩ wd n, ‖rowR n p t‖ * ‖rowR n q t‖ ≤ PB n p q T := by
  have hJ : cB n ≤ 2^(Nat.log 2 (cB n) + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cB n)).le
  have hT0 : 0 ≤ T := by linarith
  have hh : 0 ≤ (cH n:ℝ)/n := by positivity
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hmeas : MeasurableSet (Set.Icc (0:ℝ) 1 ∩ wd n) :=
    measurableSet_Icc.inter (GoldbachTransitionSquare.wide_measurable _ _ _)
  have hcont : Continuous (fun t => ‖rowR n p t‖ * ‖rowR n q t‖) :=
    (rowR_continuous n p).norm.mul (rowR_continuous n q).norm
  have hmain := integral_le_of_indicators
    ((Finset.Icc 1 (cU n) ×ˢ Finset.range (Nat.log 2 (cB n) + 1 + 1)) ×ˢ
      (Finset.Icc 1 (cU n) ×ˢ Finset.range (Nat.log 2 (cB n) + 1 + 1)))
    (Set.Icc (0:ℝ) 1 ∩ wd n) hmeas Set.inter_subset_left
    (fun t => ‖rowR n p t‖ * ‖rowR n q t‖) hcont
    (fun i : (ℕ × ℕ) × (ℕ × ℕ) => (Real.log n)^2 * ((2:ℝ)^i.1.2 * 2^i.2.2))
    (fun i : (ℕ × ℕ) × (ℕ × ℕ) => Vb n p q i.1.1 i.2.1 ((1/2:ℝ)^i.1.2) ((1/2:ℝ)^i.2.2) T)
    (fun i : (ℕ × ℕ) × (ℕ × ℕ) =>
      nr ((i.1.1:ℝ)*p) ((1/2:ℝ)^i.1.2) ∩ nr ((i.2.1:ℝ)*q) ((1/2:ℝ)^i.2.2))
    (fun i _ => by positivity)
    (fun i _ => (nr_measurable _ _).inter (nr_measurable _ _))
    (fun i _ => by unfold Vb; positivity)
    (fun t _ => by
      have h1 := row_bound n p hn hL hp.pos hpn t (Nat.log 2 (cB n) + 1) hJ
      have h2 := row_bound n q hn hL hq.pos hqn t (Nat.log 2 (cB n) + 1) hJ
      have hnn : 0 ≤ Real.log n * ∑ d ∈ Finset.Icc 1 (cU n),
          ∑ j ∈ Finset.range (Nat.log 2 (cB n) + 1 + 1),
            (2:ℝ)^j * (nr ((d:ℝ)*p) ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t :=
        (norm_nonneg _).trans h1
      refine (mul_le_mul h1 h2 (norm_nonneg _) hnn).trans (le_of_eq ?_)
      have eA := Finset.sum_product' (Finset.Icc 1 (cU n))
        (Finset.range (Nat.log 2 (cB n) + 1 + 1))
        (fun d j => (2:ℝ)^j * (nr ((d:ℝ)*p) ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t)
      have eB := Finset.sum_product' (Finset.Icc 1 (cU n))
        (Finset.range (Nat.log 2 (cB n) + 1 + 1))
        (fun d j => (2:ℝ)^j * (nr ((d:ℝ)*q) ((1/2:ℝ)^j)).indicator (fun _ => (1:ℝ)) t)
      rw [← eA, ← eB, mul_mul_mul_comm, prod_sums, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ind_inter]; ring)
    (fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_product.mp hi
      obtain ⟨hd, _⟩ := Finset.mem_product.mp hi1
      obtain ⟨hd', _⟩ := Finset.mem_product.mp hi2
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hd'1, hd'U⟩ := Finset.mem_Icc.mp hd'
      have hdUr : (i.1.1:ℝ) ≤ cU n := by exact_mod_cast hdU
      have hd'Ur : (i.2.1:ℝ) ≤ cU n := by exact_mod_cast hd'U
      have hX1 : 2 * (cB n:ℝ) + (i.1.1:ℝ) * p * ((cH n:ℝ)/n) < p := by
        have h3 : (i.1.1:ℝ) * p * ((cH n:ℝ)/n) ≤ (cU n:ℝ) * p * ((cH n:ℝ)/n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdUr hp0.le) hh
        linarith
      have hX2 : 2 * (cB n:ℝ) + (i.2.1:ℝ) * q * ((cH n:ℝ)/n) < q := by
        have h3 : (i.2.1:ℝ) * q * ((cH n:ℝ)/n) ≤ (cU n:ℝ) * q * ((cH n:ℝ)/n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd'Ur hq0.le) hh
        linarith
      have hM1 : 4 * cB n * i.1.1 * p ≤ M :=
        le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hdU) hpn) hM
      have hM2 : 4 * cB n * i.2.1 * q ≤ M :=
        le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd'U) hqn) hM
      exact vol_wide n p q i.1.1 i.2.1 ((1/2:ℝ)^i.1.2) ((1/2:ℝ)^i.2.2) T M hp hq hpq hd1 hd'1
        (by omega) (by omega) hB hBp hBq (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hT0 hX1 hX2 hM1 hM2 hT)
  refine hmain.trans (le_trans (le_of_eq ?_) (pair_sum n p q T hT1 hB (fun d hd => hT d ?_)))
  · rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  · have hdU := (Finset.mem_Icc.mp hd).2
    have h1 : d ≤ 4 * cB n * cU n * n := by
      calc d ≤ cU n := hdU
        _ = 1 * cU n * 1 := by ring
        _ ≤ (4 * cB n) * cU n * n := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hn
    exact h1.trans hM

/-! ### Part 8: all pairs of rows -/

theorem total_le (n D : ℕ) (T : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ cL n) (hB : 1 ≤ cB n)
    (hUB : cU n ≤ cB n) (hF1 : 4 * cB n ≤ n.sqrt) (hF2 : 2 * cU n * cH n ≤ n)
    (hF3 : 4 * cB n * cU n ≤ n) (hT1 : 1 ≤ T)
    (hT : ∀ m : ℕ, m ≤ n * n → (m.divisors.card : ℝ) ≤ T) :
    ‖∫ t in Set.Icc (0:ℝ) 1 ∩ wd n,
      (∑ pq ∈ prs n D, rowR n pq.1 t * rowR n pq.2 t) * ph (-(n:ℝ)*t)‖ ≤
    ∑ pq ∈ (prs n D).filter (fun pq => pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n),
      PB n pq.1 pq.2 T := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have onS : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Set.Icc (0:ℝ) 1 ∩ wd n) := fun hg =>
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.inter_subset_left
  have hcontp : ∀ pq : ℕ × ℕ, Continuous (fun t => ‖rowR n pq.1 t‖ * ‖rowR n pq.2 t‖) :=
    fun pq => (rowR_continuous n pq.1).norm.mul (rowR_continuous n pq.2).norm
  have hcontf : Continuous (fun t =>
      (∑ pq ∈ prs n D, rowR n pq.1 t * rowR n pq.2 t) * ph (-(n:ℝ)*t)) :=
    (continuous_finsetSum _ fun pq _ => (rowR_continuous n pq.1).mul (rowR_continuous n pq.2)).mul
      (ph_continuous.comp (by fun_prop))
  have hUH : (cU n:ℝ) * (cH n:ℝ) ≤ n / 2 := by
    have h1 : ((2 * cU n * cH n : ℕ) : ℝ) ≤ n := by exact_mod_cast hF2
    push_cast at h1; linarith
  have hprime : ∀ p ∈ bigP n, p.Prime ∧ p ≤ n ∧ cU n < p ∧ 2 * cB n ≤ p ∧
      2 * (cB n:ℝ) + (cU n:ℝ) * p * ((cH n:ℝ)/n) < p := by
    intro p hp
    obtain ⟨hpr, hps, hpp⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hpr)
    have h4B : 4 * cB n < p := lt_of_le_of_lt hF1 hps
    have h4Br : 4 * (cB n:ℝ) < p := by exact_mod_cast h4B
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    refine ⟨hpp, hpn, by omega, by omega, ?_⟩
    have h1 : (cU n:ℝ) * p * ((cH n:ℝ)/n) ≤ p / 2 := by
      have e : (cU n:ℝ) * p * ((cH n:ℝ)/n) = ((cU n:ℝ) * (cH n:ℝ)) * p / n := by ring
      rw [e, div_le_iff₀ hn0]
      have h2 := mul_le_mul_of_nonneg_right hUH hp0.le
      linarith
    linarith
  have hM : 4 * cB n * cU n * n ≤ n * n := Nat.mul_le_mul_right n hF3
  have hpair : ∀ pq ∈ prs n D, ∫ t in Set.Icc (0:ℝ) 1 ∩ wd n, ‖rowR n pq.1 t‖ * ‖rowR n pq.2 t‖ ≤
      if pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n then PB n pq.1 pq.2 T else 0 := by
    intro pq hpq
    obtain ⟨hmem, hne, _⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hmem
    obtain ⟨hpp, hpn, hUp, hBp, hXp⟩ := hprime pq.1 hp
    obtain ⟨hqp, hqn, hUq, hBq, hXq⟩ := hprime pq.2 hq
    by_cases hact : pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n
    · rw [ite_eq_left hact]
      exact pair_integral n pq.1 pq.2 T (n*n) hn hL hB hpp hqp hne hpn hqn hUp hUq hBp hBq hXp hXq
        hM hT1 hT
    · rw [ite_eq_right hact]
      have hz : ∀ t, ‖rowR n pq.1 t‖ * ‖rowR n pq.2 t‖ = 0 := by
        intro t
        rcases not_and_or.mp hact with h | h
        · rw [row_zero n pq.1 (by omega) t, norm_zero, zero_mul]
        · rw [row_zero n pq.2 (by omega) t, norm_zero, mul_zero]
      simp only [hz, integral_zero, le_refl]
  calc ‖∫ t in Set.Icc (0:ℝ) 1 ∩ wd n,
        (∑ pq ∈ prs n D, rowR n pq.1 t * rowR n pq.2 t) * ph (-(n:ℝ)*t)‖
      ≤ ∫ t in Set.Icc (0:ℝ) 1 ∩ wd n,
        ‖(∑ pq ∈ prs n D, rowR n pq.1 t * rowR n pq.2 t) * ph (-(n:ℝ)*t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc (0:ℝ) 1 ∩ wd n, ∑ pq ∈ prs n D, ‖rowR n pq.1 t‖ * ‖rowR n pq.2 t‖ := by
        refine integral_mono (onS hcontf.norm)
          (onS (continuous_finsetSum _ fun pq _ => hcontp pq)) (fun t => ?_)
        rw [norm_mul, ph_norm, mul_one]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun pq _ => norm_mul _ _
    _ = ∑ pq ∈ prs n D, ∫ t in Set.Icc (0:ℝ) 1 ∩ wd n, ‖rowR n pq.1 t‖ * ‖rowR n pq.2 t‖ :=
        integral_finsetSum _ (fun pq _ => onS (hcontp pq))
    _ ≤ ∑ pq ∈ prs n D,
        if pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n then PB n pq.1 pq.2 T else 0 :=
        Finset.sum_le_sum hpair
    _ = _ := (Finset.sum_filter _ _).symm

theorem PB_nonneg (n p q : ℕ) (T : ℝ) (hT0 : 0 ≤ T) : 0 ≤ PB n p q T := by
  unfold PB; positivity

theorem sum_pairs (n D : ℕ) (T : ℝ) (hn : 1 ≤ n) (hT0 : 0 ≤ T) :
    ∑ pq ∈ (prs n D).filter (fun pq => pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n),
      PB n pq.1 pq.2 T ≤
    (2*(D:ℝ)+1) * ((Real.log n)^2 * ((cU n:ℝ) * ((cU n:ℝ) * (T * 16 *
        (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
      (cU n:ℝ) * (T + 1) * (T * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2)))) *
        (((cH n:ℝ)/n) * ((n / (cL n + 1) : ℕ):ℝ)) +
      2 * ((Real.log n)^2 * ((cU n:ℝ) * ((cU n:ℝ) * (T * 12 *
        (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)))))) * (1 + Real.log n)) := by
  -- the active primes
  set Pact : Finset ℕ := (bigP n).filter (fun p => p * (cL n + 1) ≤ n) with hPact
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh : 0 ≤ (cH n:ℝ)/n := by positivity
  -- PB = α + β/p + β/q
  set α : ℝ := (Real.log n)^2 * ((cU n:ℝ) * ((cU n:ℝ) * (T * 16 *
        (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))) +
      (cU n:ℝ) * (T + 1) * (T * (288 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)^2)))) *
        ((cH n:ℝ)/n) with hα
  set β : ℝ := (Real.log n)^2 * ((cU n:ℝ) * ((cU n:ℝ) * (T * 12 *
        (4 * cB n * ((Nat.log 2 (cB n) + 2 : ℕ):ℝ))))) with hβ
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hPBeq : ∀ p q : ℕ, PB n p q T = (α + β * (1 / (p:ℝ))) + β * (1 / (q:ℝ)) := by
    intro p q; unfold PB; rw [hα, hβ]; ring
  have hsub : (prs n D).filter (fun pq => pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n) ⊆
      GoldbachTransitionSquare.closePairs Pact D := by
    intro pq hpq
    obtain ⟨h1, hact1, hact2⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hmem, _, hD⟩ := Finset.mem_filter.mp h1
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hmem
    unfold GoldbachTransitionSquare.closePairs
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, hact1⟩, Finset.mem_filter.mpr ⟨hq, hact2⟩⟩, hD⟩
  have hcard : (Pact.card : ℝ) ≤ ((n / (cL n + 1) : ℕ):ℝ) := by
    have hsubI : Pact ⊆ Finset.Icc 1 (n / (cL n + 1)) := by
      intro p hp
      obtain ⟨hpb, hact⟩ := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp hpb).2.2
      exact Finset.mem_Icc.mpr ⟨hpp.pos, (Nat.le_div_iff_mul_le (by omega)).mpr hact⟩
    have h1 := Finset.card_le_card hsubI
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  have hharm : ∑ p ∈ Pact, (1 / (p:ℝ)) ≤ 1 + Real.log n := by
    have hsubI : Pact ⊆ Finset.Icc 1 n := by
      intro p hp
      obtain ⟨hpb, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, _, hpp⟩ := Finset.mem_filter.mp hpb
      exact Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hpr)⟩
    have h1 : ∑ p ∈ Pact, (1 / (p:ℝ)) ≤ ∑ p ∈ Finset.Icc 1 n, (1 / (p:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun p _ _ => by positivity)
    -- the harmonic bound, as in `wide_row_energy` of the module of Ziyu Yin
    have h2 : ∑ p ∈ Finset.Icc 1 n, (p:ℝ)⁻¹ ≤ 1 + Real.log n := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log n
    simp only [one_div] at h1 ⊢
    exact h1.trans h2
  have hleft := GoldbachTransitionSquare.closePairs_left Pact D
    (fun p => α + β * (1 / (p:ℝ))) (fun p _ => by positivity)
  have hright := GoldbachTransitionSquare.closePairs_right Pact D
    (fun p => β * (1 / (p:ℝ))) (fun p _ => by positivity)
  have hD0 : (0:ℝ) ≤ 2 * (D:ℝ) + 1 := by positivity
  calc ∑ pq ∈ (prs n D).filter (fun pq => pq.1 * (cL n + 1) ≤ n ∧ pq.2 * (cL n + 1) ≤ n),
        PB n pq.1 pq.2 T
      ≤ ∑ pq ∈ GoldbachTransitionSquare.closePairs Pact D, PB n pq.1 pq.2 T :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pq _ _ => PB_nonneg n _ _ T hT0)
    _ = ∑ pq ∈ GoldbachTransitionSquare.closePairs Pact D, (α + β * (1 / (pq.1:ℝ))) +
          ∑ pq ∈ GoldbachTransitionSquare.closePairs Pact D, β * (1 / (pq.2:ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun pq _ => hPBeq pq.1 pq.2
    _ ≤ (2*(D:ℝ)+1) * ∑ p ∈ Pact, (α + β * (1 / (p:ℝ))) +
          (2*(D:ℝ)+1) * ∑ p ∈ Pact, β * (1 / (p:ℝ)) := add_le_add hleft hright
    _ = (2*(D:ℝ)+1) * (α * Pact.card + 2 * β * ∑ p ∈ Pact, (1 / (p:ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ (2*(D:ℝ)+1) * (α * ((n / (cL n + 1) : ℕ):ℝ) + 2 * β * (1 + Real.log n)) := by
        apply mul_le_mul_of_nonneg_left _ hD0
        have h1 := mul_le_mul_of_nonneg_left hcard hα0
        have h2 := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 2 * β)
        linarith
    _ = _ := by rw [hα, hβ]; ring

/-! ### Part 9: bookkeeping in powers of `X = n^(1/768)` and the main estimate.
The device of writing every size as a power of one small root of `n` follows
`Conjectures.Goldbach.BlueType2B2LargePrimeCap` (shihaoyang0423). -/

def Xr (n : ℕ) : ℝ := (n:ℝ)^(1/768:ℝ)

theorem Xr_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Xr n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem Xr_pow (n : ℕ) (a : ℕ) : Xr n ^ a = (n:ℝ)^((a:ℝ)/768) := by
  unfold Xr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

/-- Binary logarithm comparison. The text is that of the private lemma `log2_le_four_log` of
`Conjectures.Goldbach.Type2FixedTargetReciprocalError` (Ziyu Yin). -/
theorem log2_four (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have square : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logarithm := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) square
  rw [Real.log_pow] at logarithm
  norm_num at logarithm
  have divided := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have multiplied := mul_le_mul_of_nonneg_left h2
    (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [logarithm, divided, multiplied]

theorem final_arith (X lg U B N T hc C₁ Dr : ℝ) (hX : 1 ≤ X) (hC₁ : 1 ≤ C₁) (hlg0 : 0 ≤ lg)
    (hlg : lg ≤ 768*X) (hU0 : 0 ≤ U) (hU : U ≤ X^48) (hB0 : 0 ≤ B) (hB : B ≤ X^256)
    (hN0 : 0 ≤ N) (hN : N ≤ 3074 * X) (hT1 : 1 ≤ T) (hT : T ≤ C₁ * X^6) (hhc0 : 0 ≤ hc)
    (hhc : hc ≤ 256*3072^2 * X^66) (hD : 0 ≤ Dr) :
    Dr * (lg^2 * (U * (U * (T * 16 * (4 * B * N)) + U * (T+1) * (T * (288 * B * N^2)))) * hc +
      2 * (lg^2 * (U * (U * (T * 12 * (4 * B * N))))) * (1 + lg)) ≤
    (768^2 * 16 * 4 * 3074 * (256*3072^2) * C₁ + 768^2 * 2 * 288 * 3074^2 * (256*3072^2) * C₁^2 +
      2 * 768^2 * 12 * 4 * 3074 * 769 * C₁) * Dr * X^456 := by
  have hT0 : 0 ≤ T := by linarith
  have hC0 : 0 ≤ C₁ := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hT' : T + 1 ≤ 2 * (C₁ * X^6) := by linarith
  have hlg' : 1 + lg ≤ 769 * X := by linarith
  have h1 : X^427 ≤ X^456 := pow_le_pow_right₀ hX (by norm_num)
  have h2 : X^434 ≤ X^456 := pow_le_pow_right₀ hX (by norm_num)
  have h3 : X^362 ≤ X^456 := pow_le_pow_right₀ hX (by norm_num)
  calc Dr * (lg^2 * (U * (U * (T * 16 * (4 * B * N)) + U * (T+1) * (T * (288 * B * N^2)))) * hc +
      2 * (lg^2 * (U * (U * (T * 12 * (4 * B * N))))) * (1 + lg))
      ≤ Dr * ((768*X)^2 * (X^48 * (X^48 * (C₁*X^6 * 16 * (4 * X^256 * (3074*X))) +
          X^48 * (2*(C₁*X^6)) * (C₁*X^6 * (288 * X^256 * (3074*X)^2)))) * (256*3072^2*X^66) +
        2 * ((768*X)^2 * (X^48 * (X^48 * (C₁*X^6 * 12 * (4 * X^256 * (3074*X)))))) * (769*X)) := by
        gcongr
    _ = Dr * (768^2 * 16 * 4 * 3074 * (256*3072^2) * C₁ * X^427 +
          768^2 * 2 * 288 * 3074^2 * (256*3072^2) * C₁^2 * X^434 +
          2 * 768^2 * 12 * 4 * 3074 * 769 * C₁ * X^362) := by ring
    _ ≤ Dr * (768^2 * 16 * 4 * 3074 * (256*3072^2) * C₁ * X^456 +
          768^2 * 2 * 288 * 3074^2 * (256*3072^2) * C₁^2 * X^456 +
          2 * 768^2 * 12 * 4 * 3074 * 769 * C₁ * X^456) := by gcongr
    _ = _ := by ring

theorem num_big (X : ℝ) (hX : 1 ≤ X) (h : 23346660468288651264 ≤ X^768) :
    512 * 3072^2 ≤ X^384 ∧ 16 ≤ X^256 := by
  have hX0 : 0 ≤ X := by linarith
  constructor
  · have e : (X ^ 384)^2 = X^768 := by rw [← pow_mul]
    have e2 : ((512:ℝ) * 3072^2)^2 = 23346660468288651264 := by norm_num
    have hnr : ((512:ℝ) * 3072^2)^2 ≤ (X ^ 384)^2 := by rw [e, e2]; exact h
    exact (pow_le_pow_iff_left₀ (a := (512:ℝ) * 3072^2) (b := X ^ 384) (n := 2)
      (by positivity) (pow_nonneg hX0 _) two_ne_zero).mp hnr
  · have e : (X ^ 256)^3 = X^768 := by rw [← pow_mul]
    have h4096 : ((16:ℝ))^3 ≤ (X ^ 256)^3 := by
      rw [e]; refine le_trans ?_ h; norm_num
    exact (pow_le_pow_iff_left₀ (a := (16:ℝ)) (b := X ^ 256) (n := 3)
      (by norm_num) (pow_nonneg hX0 _) three_ne_zero).mp h4096

theorem num_H (X B l : ℝ) (_hX : 0 ≤ X) (_hB0 : 0 ≤ B) (hB : B ≤ X^256) (hl0 : 0 ≤ l)
    (hl : l ≤ 3072 * X) : 256 * B * l^2 ≤ 256 * 3072^2 * X^258 := by
  calc 256 * B * l^2 ≤ 256 * X ^ 256 * (3072 * X)^2 := by gcongr
    _ = 256 * 3072^2 * X ^ 258 := by ring

theorem num_F1 (X B : ℝ) (hX : 0 ≤ X) (hB0 : 0 ≤ B) (hB : B ≤ X^256) (h16 : 16 ≤ X^256) :
    (4 * B)^2 ≤ X^768 := by
  calc (4 * B)^2 ≤ (4 * X ^ 256)^2 := by gcongr
    _ = 16 * X ^ 512 := by ring
    _ ≤ X ^ 256 * X ^ 512 := mul_le_mul_of_nonneg_right h16 (pow_nonneg hX _)
    _ = X ^ 768 := by ring

theorem num_F2 (X U H : ℝ) (hX : 1 ≤ X) (_hU0 : 0 ≤ U) (hU : U ≤ X^48) (hH0 : 0 ≤ H)
    (hH : H ≤ 256*3072^2 * X^258) (hbig : 512 * 3072^2 ≤ X^384) : 2 * U * H ≤ X^768 := by
  have hX0 : 0 ≤ X := by linarith
  have h462 : X^384 ≤ X^462 := pow_le_pow_right₀ hX (by norm_num)
  calc 2 * U * H ≤ 2 * X ^ 48 * (256 * 3072^2 * X ^ 258) := by gcongr
    _ = (512 * 3072^2) * X ^ 306 := by ring
    _ ≤ X ^ 462 * X ^ 306 := mul_le_mul_of_nonneg_right (hbig.trans h462) (pow_nonneg hX0 _)
    _ = X ^ 768 := by ring

theorem num_F3 (X B U : ℝ) (hX : 1 ≤ X) (_hB0 : 0 ≤ B) (hB : B ≤ X^256) (hU0 : 0 ≤ U)
    (hU : U ≤ X^48) (h16 : 16 ≤ X^256) : 4 * B * U ≤ X^768 := by
  have hX0 : 0 ≤ X := by linarith
  have h1 : (4:ℝ) ≤ X^256 := by linarith
  have h2 : X^560 ≤ X^768 := pow_le_pow_right₀ hX (by norm_num)
  calc 4 * B * U ≤ 4 * X ^ 256 * X ^ 48 := by gcongr
    _ = 4 * X ^ 304 := by ring
    _ ≤ X ^ 256 * X ^ 304 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hX0 _)
    _ = X ^ 560 := by ring
    _ ≤ X ^ 768 := h2

theorem num_T (X C τ m : ℝ) (hX : 1 ≤ X) (hC : 1 ≤ C) (hτ0 : 0 ≤ τ) (h1 : τ^256 ≤ C * m)
    (h2 : m ≤ X^768 * X^768) : τ ≤ C * X^6 := by
  have hX0 : 0 ≤ X := by linarith
  have hC0 : 0 ≤ C := by linarith
  have h3 : τ^256 ≤ (C * X ^ 6)^256 := by
    calc τ^256 ≤ C * m := h1
      _ ≤ C * (X^768 * X^768) := mul_le_mul_of_nonneg_left h2 hC0
      _ = C * X ^ 1536 := by ring
      _ ≤ C^256 * X ^ 1536 :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) (pow_nonneg hX0 _)
      _ = (C * X ^ 6)^256 := by rw [mul_pow, ← pow_mul]
  exact (pow_le_pow_iff_left₀ (a := τ) (b := C * X ^ 6) (n := 256) hτ0
    (mul_nonneg hC0 (pow_nonneg hX0 _)) (by norm_num)).mp h3

theorem num_hc (X Y H nr L1 cd : ℝ) (hY : 0 < Y) (hn : 0 < nr) (hH0 : 0 ≤ H)
    (hH : H ≤ 256*3072^2 * X^66 * Y) (hL : Y ≤ L1) (hcd : cd ≤ nr / L1) :
    (H / nr) * cd ≤ 256 * 3072^2 * X^66 := by
  have h1 : cd ≤ nr / Y := hcd.trans (div_le_div_of_nonneg_left hn.le hY hL)
  have h3 : (H / nr) * cd ≤ (H / nr) * (nr / Y) :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg hH0 hn.le)
  have e : (H / nr) * (nr / Y) = H / Y := by
    field_simp
  rw [e] at h3
  refine h3.trans ?_
  rw [div_le_iff₀ hY]
  exact hH

/-- The divisor bound in the form used below, from `divisorPower` of
`Conjectures.Goldbach.Type2FixedTargetReciprocalError` (Ziyu Yin). -/
theorem div_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, 1 ≤ n → m ≤ n * n →
    (m.divisors.card : ℝ) ≤ C * Xr n ^ 6 := by
  obtain ⟨C, hC1, hCdiv⟩ := GoldbachTransitionSquare.divisorPower 256 (by norm_num)
  refine ⟨C, hC1, fun n m hn hm => ?_⟩
  have hX1 : 1 ≤ Xr n := Xr_ge_one n hn
  have x768 : Xr n ^ 768 = n := by rw [Xr_pow]; norm_num
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  · have h1 := hCdiv m hpos
    have h2 : (m:ℝ) ≤ Xr n ^ 768 * Xr n ^ 768 := by
      rw [x768]; exact_mod_cast hm
    exact num_T (Xr n) C _ m hX1 hC1 (Nat.cast_nonneg _) h1 h2

theorem main : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ D : ℕ,
    ‖∫ t in (Set.Icc (0 : ℝ) 1 ∩ wd n),
      (∑ pq ∈ prs n D, rowR n pq.1 t * rowR n pq.2 t) * ph (-(n : ℝ)*t)‖ ≤
        K*(2*(D : ℝ)+1)*(n : ℝ)^(19/32 : ℝ) := by
  obtain ⟨C, hC1, hdiv⟩ := div_bound
  have hC0 : 0 < C := by linarith
  refine ⟨768^2 * 16 * 4 * 3074 * (256*3072^2) * C + 768^2 * 2 * 288 * 3074^2 * (256*3072^2) * C^2 +
      2 * 768^2 * 12 * 4 * 3074 * 769 * C, by positivity, 23346660468288651264, by norm_num,
    fun n hn D => ?_⟩
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hnbig : (23346660468288651264:ℝ) ≤ n := by exact_mod_cast hn
  clear hn
  have hn1 : 1 ≤ n := by omega
  have hT : ∀ m : ℕ, m ≤ n * n → (m.divisors.card : ℝ) ≤ C * Xr n ^ 6 :=
    fun m hm => hdiv n m hn1 hm
  clear hdiv
  have hnr1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hX1 : 1 ≤ Xr n := Xr_ge_one n hn1
  have hX0 : 0 ≤ Xr n := by linarith
  have x768 : Xr n ^ 768 = n := by rw [Xr_pow]; norm_num
  have x256 : Xr n ^ 256 = (n:ℝ)^(1/3:ℝ) := by rw [Xr_pow]; norm_num
  have x192 : Xr n ^ 192 = (n:ℝ)^(1/4:ℝ) := by rw [Xr_pow]; norm_num
  have x48 : Xr n ^ 48 = (n:ℝ)^(1/16:ℝ) := by rw [Xr_pow]; norm_num
  have hBle : (cB n:ℝ) ≤ Xr n ^ 256 := by rw [x256]; exact Nat.floor_le (by positivity)
  have hUle : (cU n:ℝ) ≤ Xr n ^ 48 := by rw [x48]; exact Nat.floor_le (by positivity)
  have hY0 : (0:ℝ) < (n:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hn0 _
  have hYL : (n:ℝ)^(1/4:ℝ) ≤ ((cL n + 1 : ℕ):ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hL : 1 ≤ cL n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnr1 (by norm_num))
  have hB : 1 ≤ cB n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnr1 (by norm_num))
  have hUB : cU n ≤ cB n :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hnr1 (by norm_num))
  have hlg0 : 0 ≤ Real.log n := Real.log_nonneg hnr1
  have hlg : Real.log n ≤ 768 * Xr n :=
    (Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ) < 1/768)).trans_eq
      (by unfold Xr; ring)
  have hell : (Nat.log 2 (n+2) : ℝ) ≤ 3072 * Xr n := by
    have h1 := log2_four n hn2
    linarith
  rw [← x768] at hnbig
  obtain ⟨hbig, h16⟩ := num_big (Xr n) hX1 hnbig
  have hH : (cH n:ℝ) ≤ 256 * 3072^2 * Xr n ^ 258 := by
    have h1 := num_H (Xr n) (cB n) (Nat.log 2 (n+2) : ℝ) hX0 (Nat.cast_nonneg _) hBle
      (Nat.cast_nonneg _) hell
    unfold cH; push_cast; exact h1
  have hF1 : 4 * cB n ≤ n.sqrt := by
    apply Nat.le_sqrt'.mpr
    have h1 := num_F1 (Xr n) (cB n) hX0 (Nat.cast_nonneg _) hBle h16
    rw [x768] at h1
    exact_mod_cast h1
  have hF2 : 2 * cU n * cH n ≤ n := by
    have h1 := num_F2 (Xr n) (cU n) (cH n) hX1 (Nat.cast_nonneg _) hUle (Nat.cast_nonneg _) hH hbig
    rw [x768] at h1
    exact_mod_cast h1
  have hF3 : 4 * cB n * cU n ≤ n := by
    have h1 := num_F3 (Xr n) (cB n) (cU n) hX1 (Nat.cast_nonneg _) hBle (Nat.cast_nonneg _) hUle h16
    rw [x768] at h1
    exact_mod_cast h1
  have hT1 : 1 ≤ C * Xr n ^ 6 := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hX1)
  have hBn : cB n ≤ n + 2 := by
    have h1 : (cB n:ℝ) ≤ n := by
      calc (cB n:ℝ) ≤ Xr n ^ 256 := hBle
        _ ≤ Xr n ^ 768 := pow_le_pow_right₀ hX1 (by norm_num)
        _ = n := x768
    have h2 : cB n ≤ n := by exact_mod_cast h1
    omega
  have hN : ((Nat.log 2 (cB n) + 2 : ℕ):ℝ) ≤ 3074 * Xr n := by
    have h1 : Nat.log 2 (cB n) ≤ Nat.log 2 (n+2) := Nat.log_mono_right hBn
    have h2 : (Nat.log 2 (cB n) : ℝ) ≤ (Nat.log 2 (n+2) : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  have hH' : (cH n:ℝ) ≤ 256 * 3072^2 * Xr n ^ 66 * (n:ℝ)^(1/4:ℝ) := by
    rw [← x192]
    calc (cH n:ℝ) ≤ 256 * 3072^2 * Xr n ^ 258 := hH
      _ = 256 * 3072^2 * Xr n ^ 66 * Xr n ^ 192 := by ring
  have hhc : ((cH n:ℝ)/n) * ((n / (cL n + 1) : ℕ):ℝ) ≤ 256 * 3072^2 * Xr n ^ 66 :=
    num_hc (Xr n) ((n:ℝ)^(1/4:ℝ)) (cH n) n ((cL n + 1 : ℕ):ℝ) _ hY0 hn0 (Nat.cast_nonneg _) hH'
      hYL Nat.cast_div_le
  have hhc0 : 0 ≤ ((cH n:ℝ)/n) * ((n / (cL n + 1) : ℕ):ℝ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn0.le) (Nat.cast_nonneg _)
  have hD0 : (0:ℝ) ≤ 2*(D:ℝ)+1 := by
    have h1 : (0:ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  have h1 := total_le n D (C * Xr n ^ 6) hn1 hL hB hUB hF1 hF2 hF3 hT1 hT
  have h2 := sum_pairs n D (C * Xr n ^ 6) hn1 (by linarith)
  have h3 := final_arith (Xr n) (Real.log n) (cU n) (cB n) ((Nat.log 2 (cB n) + 2 : ℕ):ℝ)
    (C * Xr n ^ 6) (((cH n:ℝ)/n) * ((n / (cL n + 1) : ℕ):ℝ)) C (2*(D:ℝ)+1) hX1 hC1 hlg0 hlg
    (Nat.cast_nonneg _) hUle (Nat.cast_nonneg _) hBle (Nat.cast_nonneg _) hN hT1 le_rfl
    hhc0 hhc hD0
  have e456 : Xr n ^ 456 = (n:ℝ)^(19/32:ℝ) := by rw [Xr_pow]; norm_num
  rw [← e456]
  exact h1.trans (h2.trans h3)

end
end BNA

theorem Conjectures.Goldbach.BlueType2B2NearPrimeArcCancellation : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ)^(1/16 : ℝ)⌋₊
    let L := fun n : ℕ => ⌊(n : ℝ)^(1/4 : ℝ)⌋₊
    let B := fun n : ℕ => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B n * (Nat.log 2 (n+2))^2
    let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t-(a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
    let P := fun n : ℕ => (Finset.range (n+1)).filter (fun p => n.sqrt < p ∧ Nat.Prime p)
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let C := fun n p a : ℕ =>
      if L n < a ∧ U n < p ∧ a*p ≤ n
      then (((∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * Real.log p : ℝ) : ℂ)
      else 0
    let R := fun n p : ℕ => fun t : ℝ =>
      ∑ a ∈ Finset.range (B n+1), C n p a * e ((a : ℝ)*p*t)
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ D : ℕ, 1 ≤ D → D ≤ ⌊(n : ℝ)^(3/8 : ℝ)⌋₊ →
        let A := ((P n).product (P n)).filter (fun pq : ℕ × ℕ =>
          pq.1 ≠ pq.2 ∧ |(pq.1 : ℤ)-pq.2| ≤ D)
        ‖∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide n),
          (∑ pq ∈ A, R n pq.1 t * R n pq.2 t) * e (-(n : ℝ)*t)‖ ≤
            K*(2*(D : ℝ)+1)*(n : ℝ)^(19/32 : ℝ)) := by
  obtain ⟨K, hK, N₀, h64, est⟩ := BNA.main
  exact ⟨K, hK, N₀, h64, fun n hn _ D _ _ => est n hn D⟩
