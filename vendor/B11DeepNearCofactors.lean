import Mathlib
import Conjectures.Goldbach.Type2ClosePairDivisorMass
import Conjectures.Goldbach.B13BilateralVaughanReduction

/-
The near-cofactor estimate splits the circle into the full integral and the wide arcs.
Dyadic rectangles keep the strict boundary; averaging short translations gives a square
mean estimate for each common divisor. The complementary pairs are bounded by their
Ramanujan sums, including the zero frequency. Public inputs are identified below.
-/

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

abbrev Ticket := Σ _ : ℕ, Σ _ : ℕ, ℕ
def tickets (n U B : ℕ) : Finset Ticket :=
  (range (n+1)).sigma fun m =>
    (m.divisors.filter (fun a => U < a ∧ a ≤ B ∧ U < m/a)).sigma fun a =>
      a.divisors.filter fun d => d ≤ U

def cof (r : Ticket) := r.1 / r.2.1
def negmu (d : ℕ) : ℝ := -((ArithmeticFunction.moebius d : ℤ) : ℝ)
def wt (r : Ticket) : ℝ := negmu r.2.2 * ArithmeticFunction.vonMangoldt (cof r)
def short (U a : ℕ) : ℂ := ∑ d ∈ a.divisors.filter (fun d => d ≤ U), (negmu d : ℂ)
def coef (n U B p a : ℕ) : ℂ :=
  if U < a ∧ a ≤ B ∧ U < p ∧ a*p ≤ n then
    short U a * (ArithmeticFunction.vonMangoldt p : ℂ) else 0

theorem reindex (n U B : ℕ) (hb : B ≤ n) (Z : ℕ → ℕ → ℂ) :
    (∑ r ∈ tickets n U B, (wt r : ℂ) * Z r.1 (cof r)) =
      ∑ p ∈ Icc 1 n, ∑ a ∈ range (B+1), coef n U B p a * Z (a*p) p := by
  let f (a p : ℕ) := if U < a ∧ a ≤ B ∧ U < p then
      short U a * (ArithmeticFunction.vonMangoldt p : ℂ) * Z (a*p) p else 0
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, f a (m/a) := by
      rw [tickets, sum_sigma]
      have eq : range (n+1) = insert 0 (Icc 1 n) := by
        ext i; simp only [mem_range,mem_insert,mem_Icc]; omega
      rw [eq, sum_insert (by simp)]
      simp only [Nat.divisors_zero, filter_empty, sum_sigma, sum_empty, zero_add]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun a ha => ?_
      dsimp only [f]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp only [wt, cof, short, Complex.ofReal_mul, sum_mul]
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n/a), f a p := finite_divisor_hyperbola n f
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 n, coef n U B p a * Z (a*p) p := by
      refine sum_congr rfl fun a ha => ?_
      have h : Icc 1 (n/a) = (Icc 1 n).filter fun p => a*p ≤ n := by
        ext p
        simp only [mem_Icc, mem_filter, mul_comm a p, ← Nat.le_div_iff_mul_le (mem_Icc.mp ha).1]
        have := Nat.div_le_self n a
        omega
      rw [h, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold f coef
      by_cases ht : a * p ≤ n <;> simp only [ht, ite_true, ite_false, and_true, and_false, ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      have eq : Icc 1 B = (Icc 1 n).filter fun a => a ≤ B := by
        ext a; simp only [mem_filter,mem_Icc]; omega
      have eq' : range (B+1) = insert 0 (Icc 1 B) := by
        ext i; simp only [mem_range,mem_insert,mem_Icc]; omega
      rw [eq', sum_insert (by simp), eq, sum_filter]
      simp only [coef, not_lt_zero, false_and, ite_false, zero_mul, zero_add]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : a ≤ B <;> simp [h]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

def tone (r : Ticket) (x : ℝ) : ℂ := (wt r : ℂ) * mode (r.1 : ℤ) x

theorem row_test (n U B : ℕ) (hb : B ≤ n) (x : ℝ) (Z : ℕ → ℂ) :
    ∑ r ∈ tickets n U B, tone r x * Z (cof r) =
    ∑ p ∈ Icc 1 n, row (B+1) p (coef n U B p) x * Z p := by
  simp only [tone, mul_assoc]
  rw [reindex n U B hb (fun m p => mode (m : ℤ) x * Z p)]
  refine sum_congr rfl fun p _ => ?_
  rw [row, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have e : mode ((a*p:ℕ):ℤ) x = mode a (p*x) := by
    unfold mode frequency
    push_cast
    congr 1
    ring
  rw [e, mul_assoc]

def picked (D : ℕ) (r s : Ticket) := ((cof r : ℤ) - cof s).natAbs ≤ D
instance (D : ℕ) (r s : Ticket) : Decidable (picked D r s) := by unfold picked; infer_instance

def edges (n D : ℕ) := closePairs (Icc 1 n) D

theorem row_pair (n U B D : ℕ) (hb : B ≤ n) (x : ℝ) :
    (∑ r ∈ tickets n U B, ∑ s ∈ tickets n U B,
      if picked D r s then tone r x * tone s x else 0) =
    ∑ i ∈ edges n D, row (B+1) i.1 (coef n U B i.1) x * row (B+1) i.2 (coef n U B i.2) x := by
  classical
  let P (p q : ℕ) : ℂ := if |(p:ℤ)-q| ≤ D then 1 else 0
  let R (p : ℕ) := row (B+1) p (coef n U B p) x
  calc
    _ = ∑ r ∈ tickets n U B, tone r x *
        (∑ s ∈ tickets n U B, tone s x * P (cof r) (cof s)) := by
      simp only [mul_sum]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      simp only [picked, P, mul_ite, mul_one, mul_zero]
      have h : |(cof r:ℤ)-cof s| ≤ (D:ℤ) ↔ ((cof r:ℤ)-cof s).natAbs ≤ D := by
        rw [← Int.natCast_natAbs, Int.ofNat_le]
      simp only [h]
    _ = ∑ p ∈ Icc 1 n, R p * (∑ q ∈ Icc 1 n, R q * P p q) := by
      simp_rw [row_test n U B hb x]
      exact row_test n U B hb x (fun p => ∑ q ∈ Icc 1 n, R q * P p q)
    _ = _ := by
      rw [edges, closePairs, sum_filter, sum_product]
      simp only [P, R, mul_sum, mul_ite, mul_one, mul_zero]

def kernel (W : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0:ℝ)..1, W.indicator (fun x => phase ((h:ℝ)*x)) t

def mass (n U B D : ℕ) (W : Set ℝ) : ℂ :=
  ∑ r ∈ tickets n U B, ∑ s ∈ tickets n U B,
    if picked D r s then (wt r:ℂ) * (wt s:ℂ) * kernel W ((r.1 : ℤ)+s.1-n) else 0

theorem kernel_set (W : Set ℝ) (hw : MeasurableSet W) (h : ℤ) :
    kernel W h = ∫ t in Set.Icc (0:ℝ) 1 ∩ W, mode h t := by
  have e : (fun x => phase ((h:ℝ)*x)) = mode h := by
    funext x
    unfold phase mode frequency
    push_cast
    congr 1
    ring
  rw [kernel, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    e, MeasureTheory.setIntegral_indicator hw]

theorem line (n U B D : ℕ) (hb : B ≤ n) (W : Set ℝ) (hw : MeasurableSet W) :
    mass n U B D W = arcRows W (edges n D) (B+1) n (coef n U B) := by
  classical
  let J := Set.Icc (0:ℝ) 1 ∩ W
  let f (r s : Ticket) (t : ℝ) :=
    (if picked D r s then tone r t * tone s t else 0) * mode (-(n:ℤ)) t
  have hi (r s : Ticket) : IntegrableOn (f r s) J := by
    have hc : Continuous (f r s) := by
      unfold f tone mode frequency
      split_ifs <;> fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.inter_subset_left
  calc
    _ = ∑ r ∈ tickets n U B, ∑ s ∈ tickets n U B, ∫ t in J, f r s t := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases h : picked D r s
      · rw [if_pos h, kernel_set W hw, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_Icc.inter hw) ?_
        intro t _
        simp only [f, h, ite_true, tone, mode, frequency]
        push_cast
        rw [show ((r.1:ℂ)+s.1-n)*(2*Real.pi*Complex.I)*t =
            (r.1:ℂ)*(2*Real.pi*Complex.I)*t + (s.1:ℂ)*(2*Real.pi*Complex.I)*t +
              (-(n:ℂ))*(2*Real.pi*Complex.I)*t by ring, Complex.exp_add, Complex.exp_add]
        ring
      · simp [h, f]
    _ = ∫ t in J, ∑ r ∈ tickets n U B, ∑ s ∈ tickets n U B, f r s t := by
      rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => hi r s)]
      exact sum_congr rfl fun r _ => (integral_finsetSum _ fun s _ => hi r s).symm
    _ = _ := by
      unfold arcRows pairRows
      simp only [f, J, ← sum_mul, row_pair n U B D hb]
end NearB11
end
end

section
/- The divisor-growth estimate and its use with powers of n follow
   GoldbachFirstCorner.nearPair_bound (Type2ClosePairDivisorMass, Apache-2.0).
   We use the full von Mangoldt weight and the larger 23/32 cutoff. -/
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

open Filter Topology
def dp (n : ℕ) : ℕ := ⌊(n:ℝ)^(23/32:ℝ)⌋₊
def widePart (n : ℕ) := arcRows (deep n)ᶜ (edges n (dp n)) (cutoffL n + 1) n
  (coef n (cutoffU n) (cutoffL n))
def fullPart (n : ℕ) := ∫ t in (0:ℝ)..1,
  pairRows (edges n (dp n)) (cutoffL n + 1) n (coef n (cutoffU n) (cutoffL n)) t

theorem coef_le {n U B p a T : ℕ} (hn : 1 ≤ n) (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    ‖coef n U B p a‖ ≤ (T:ℝ) * Real.log n := by
  have ln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold coef
  split
  next h =>
    have ha : 0 < a := Nat.zero_lt_of_lt h.1
    have hp : 0 < p := Nat.zero_lt_of_lt h.2.2.1
    have han : a ≤ n := (Nat.le_mul_of_pos_right a hp).trans h.2.2.2
    have hpn : p ≤ n := (Nat.le_mul_of_pos_left p ha).trans h.2.2.2
    have hs : ‖short U a‖ ≤ (T : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ a.divisors.filter (fun d => d ≤ U), (1:ℝ) := by
          refine sum_le_sum fun d _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, negmu, abs_neg]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (card_filter_le _ _).trans (ht a ha han)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_mul hs (ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpn)))
      ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  next => rw [norm_zero]; positivity

theorem firstBand_le (n : ℕ) (hn : 1 ≤ n) : cutoffL n ≤ n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold cutoffL
  exact Nat.floor_le_of_le (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le h (show (1/4:ℝ) ≤ 1 by norm_num))

theorem full_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖fullPart n‖ ≤ C*(n:ℝ)^(501/512:ℝ) := by
  obtain ⟨K, hK, hτ⟩ := divisorPower 512 (by decide)
  let d : ℝ := 1 / 512
  have hd : 0 < d := by norm_num [d]
  have hk : 0 < K := zero_lt_one.trans_le hK
  let V := K ^ d
  have v : 0 < V := Real.rpow_pos_of_pos hk _
  refine ⟨(1+6*V)*(512*V)^2, by positivity, fun n hn => ?_⟩
  let X := (n:ℝ)^d
  have hx : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast hn) hd.le
  have hx0 := zero_lt_one.trans_le hx
  have powX (k : ℕ) : X^k = (n : ℝ)^((k:ℝ)/512) := by
    dsimp [X,d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have lb : (cutoffL n:ℝ) ≤ X^128 := by
    rw [powX, show ((128:ℕ):ℝ)/512 = (1/4:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have ld : (dp n:ℝ) ≤ X^368 := by
    rw [powX, show ((368:ℕ):ℝ)/512 = (23/32:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have prod : cutoffL n * dp n ≤ n := by
    have h : (cutoffL n:ℝ) * dp n ≤ (n:ℝ) := calc
      _ ≤ X^128 * X^368 := mul_le_mul lb ld (by positivity) (by positivity)
      _ = X^496 := by ring
      _ ≤ X^512 := pow_le_pow_right₀ hx (by decide)
      _ = _ := by rw [powX]; norm_num
    exact_mod_cast h
  let T := ⌊V * X⌋₊
  have ht (m : ℕ) (hm : 0 < m) (hlim : m ≤ n) : m.divisors.card ≤ T := by
    have h := (hτ m hm).trans (mul_le_mul_of_nonneg_left
      (show (m:ℝ) ≤ n by exact_mod_cast hlim) hk.le)
    have hp := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 512) h hd.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      Real.mul_rpow hk.le (Nat.cast_nonneg _),
      show ((512:ℕ):ℝ)*d = 1 by norm_num [d], Real.rpow_one] at hp
    exact Nat.le_floor hp
  have t : (T:ℝ) ≤ V * X := Nat.floor_le (by positivity)
  have log : Real.log n ≤ 512 * X := by
    apply (Real.log_le_rpow_div (Nat.cast_nonneg _) hd).trans
    change X / d ≤ _
    unfold d; exact le_of_eq (by ring)
  let c := coef n (cutoffU n) (cutoffL n)
  have hw : ∀ p ∈ Icc 1 n, ∀ a ≤ cutoffL n, ‖c p a‖ ≤ 512*V*X^2 := by
    intro p _ a _
    exact (coef_le hn ht).trans ((mul_le_mul t log
      (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)).trans_eq (by ring))
  have hz : ∀ p, c p 0 = 0 := by simp [c,coef]
  have h := Conjectures.Goldbach.Type2ClosePairDivisorMass n (cutoffL n) (dp n) T
    (Icc 1 n) c _ (fun m hm he => ht m hm (he.trans prod)) hz hw
  refine h.trans ?_
  have hD : 2*(dp n:ℝ)+1 ≤ 3*X^368 := by linarith [one_le_pow₀ hx (n:=368)]
  have hL : (cutoffL n:ℝ)^2 ≤ X^497 := calc
    _ ≤ (X^128)^2 := by gcongr
    _ = X^256 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  rw [Nat.cast_min]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
  push_cast
  calc
    _ ≤ (X^497 + 2*X^128*(3*X^368)*(V*X))*(512*V*X^2)^2 := by gcongr
    _ = (1+6*V)*(512*V)^2 * X^501 := by ring
    _ = _ := by rw [powX]; norm_num

theorem sublinear {f : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ K*(n:ℝ)^(1-δ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ ε * n := by
  obtain ⟨K, _, hK⟩ := h
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => K * (n:ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x:=K)).mul hp
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_lt_const hε] with n hn hsmall
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  calc
    _ ≤ K * (n:ℝ)^(1-δ) := hK n hn
    _ = K * (n:ℝ)^(-δ) * n := by
      rw [mul_assoc, show 1-δ = -δ+1 by ring, Real.rpow_add hpos, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hpos.le

theorem finish (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → ‖widePart n‖ ≤ ε*n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖mass n (cutoffU n) (cutoffL n) (dp n) (deep n)‖ ≤ ε*(n:ℝ) := by
  intro ε he
  have hh : 0 < ε/2 := by positivity
  have hf := sublinear (f:=fullPart) (δ:=11/512) (by norm_num)
    (by rw [show (1:ℝ)-11/512=501/512 by norm_num]; exact full_saving) _ hh
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,hf,h _ hh] with n hn hn1 hn2
  intro even
  have hw : MeasurableSet (deep n) := (wide_measurable ..).compl
  rw [line _ _ _ _ (firstBand_le n hn) (deep n) hw]
  have e := arcRows_partition (deep n)ᶜ hw.compl
    (edges n (dp n)) (cutoffL n + 1) n (coef n (cutoffU n) (cutoffL n))
  rw [compl_compl] at e
  rw [eq_sub_of_add_eq e]
  exact (norm_sub_le _ _).trans ((add_le_add hn1 (hn2 even)).trans_eq (by ring))

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

def badH (n a b : ℕ) (z : ℕ × ℕ) : ℤ :=
  ((a*z.1 : ℕ):ℤ) + ((b*z.2 : ℕ):ℤ) - n

def badCode (n D a b d : ℕ) (z : ℕ × ℕ) : Bool × ℕ × ℕ :=
  (decide (0 ≤ badH n a b z),
   (badH n a b z).natAbs / ((a.gcd b).lcm d) + 1,
   (z.1+D-z.2) / ((a+b)/(a.gcd b)))

theorem badCode_mem {n D a b d : ℕ} {z : ℕ × ℕ} (hz : z ∈ edges n D)
    (ha : a*z.1 ≤ n) (hb : b*z.2 ≤ n) :
    badCode n D a b d z ∈ (univ : Finset Bool) ×ˢ
      (Icc 1 (n+1) ×ˢ range (2*D/((a+b)/(a.gcd b))+1)) := by
  have hclose : |(z.1:ℤ)-z.2| ≤ D := (mem_filter.mp hz).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp hclose
  have hH : (badH n a b z).natAbs ≤ n := by unfold badH; omega
  have hZ : z.1+D-z.2 ≤ 2*D := by omega
  refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, mem_range.mpr ?_⟩⟩
  · exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans hH)
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right hZ)

private theorem bucket_same {x y m : ℕ} (he : x / m = y / m)
    (hm : x ≡ y [MOD m]) : x = y := by
  change Nat.mod x m = Nat.mod y m at hm
  have hx : Nat.mod x m + m*(x/m) = x := Nat.mod_add_div x m
  rw [hm,he] at hx
  exact hx.symm.trans (Nat.mod_add_div y m)

private theorem bucket_lcm {u v c d : ℕ}
    (hc : (c:ℤ) ∣ (v:ℤ)-u) (hu : d ∣ u) (hv : d ∣ v) :
    u ≡ v [MOD c.lcm d] := by
  have aux : ∀ {x y : ℕ}, x ≤ y → (c:ℤ) ∣ (y:ℤ)-x → d ∣ x → d ∣ y →
      x ≡ y [MOD c.lcm d] := by
    intro x y hxy he hx hy
    have hn : c ∣ y-x := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub hxy]; exact he
    apply Nat.modEq_iff_dvd.mpr
    rw [← Int.ofNat_sub hxy]
    exact Int.natCast_dvd_natCast.mpr (Nat.lcm_dvd_iff.mpr ⟨hn, Nat.dvd_sub hy hx⟩)
  rcases le_total u v with h|h
  · exact aux h hc hu hv
  · exact (aux h (by simpa only [neg_sub] using (dvd_neg.mpr hc)) hv hu).symm

theorem h_gcd {n a b : ℕ} (z : ℕ × ℕ) : ((a.gcd b:ℕ):ℤ) ∣ badH n a b z + (n:ℤ) := by
  unfold badH; rw [sub_add_cancel, ← Nat.cast_add]
  exact Int.natCast_dvd_natCast.mpr (dvd_add
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) z.1)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) z.2))

private theorem bucket_h {n a b d : ℕ} {x y : ℕ × ℕ}
    (hx : d ∣ (badH n a b x).natAbs) (hy : d ∣ (badH n a b y).natAbs)
    (hs : decide (0 ≤ badH n a b x) = decide (0 ≤ badH n a b y))
    (hj : (badH n a b x).natAbs / ((a.gcd b).lcm d) + 1 =
          (badH n a b y).natAbs / ((a.gcd b).lcm d) + 1) :
    badH n a b x = badH n a b y := by
  have hsg : 0 ≤ badH n a b x ↔ 0 ≤ badH n a b y := by simpa using hs
  have hdiff := dvd_sub (h_gcd (n:=n) (a:=a) (b:=b) y) (h_gcd (n:=n) (a:=a) (b:=b) x)
  rw [add_sub_add_right_eq_sub] at hdiff
  have hc : ((a.gcd b:ℕ):ℤ) ∣ ((badH n a b y).natAbs:ℤ) - (badH n a b x).natAbs := by
    by_cases hx0 : 0 ≤ badH n a b x
    · rw [show ((badH n a b y).natAbs:ℤ) - (badH n a b x).natAbs =
          badH n a b y - badH n a b x by omega]; exact hdiff
    · rw [show ((badH n a b y).natAbs:ℤ) - (badH n a b x).natAbs =
          -(badH n a b y - badH n a b x) by omega]; exact dvd_neg.mpr hdiff
  have hm := bucket_same (Nat.add_right_cancel hj) (bucket_lcm hc hx hy)
  omega

theorem badCode_inj {n D a b d : ℕ} (ha : 0<a) (S : Finset (ℕ × ℕ))
    (hed : ∀ z ∈ S, z ∈ edges n D)
    (hd : ∀ z ∈ S, d ∣ (badH n a b z).natAbs) :
    Set.InjOn (badCode n D a b d) (↑S : Set (ℕ × ℕ)) := by
  intro x hx y hy he
  simp only [badCode, Prod.mk.injEq] at he
  have heq := bucket_h (hd x hx) (hd y hy) he.1 he.2.1
  unfold badH at heq
  push_cast at heq
  have near (z : ℕ × ℕ) (hz : z ∈ S) : z.2 ≤ z.1 + D := by
    have h : |(z.1:ℤ)-z.2| ≤ D := (mem_filter.mp (hed z hz)).2
    have := (abs_le.mp h).1
    omega
  have nx := near x hx
  have ny := near y hy
  let c := a.gcd b
  let R := (a+b)/c
  let V := a/c
  have hc : (c:ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  have hg : (a+b).gcd a = a.gcd b := by
    apply Nat.dvd_antisymm
    · have hh := Nat.gcd_dvd_right (a+b) a
      refine Nat.dvd_gcd hh ?_
      simpa using Nat.dvd_sub (Nat.gcd_dvd_left (a+b) a) hh
    · exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
        (Nat.gcd_dvd_left a b)
  have cop : R.Coprime V := by
    have hh := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a (show 0<a+b by omega))
    rw [hg] at hh
    exact hh
  have hv : (c:ℤ)*V = a := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
  have hr : (c:ℤ)*R = (a:ℤ)+b := by
    exact_mod_cast (Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))
  have hm : (x.1+D-x.2) ≡ (y.1+D-y.2) [MOD R] := by
    apply Nat.ModEq.cancel_right_of_coprime cop
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(x.2:ℤ)-y.2, ?_⟩
    simp only [Nat.cast_mul, Int.ofNat_sub nx, Int.ofNat_sub ny, Nat.cast_add]
    apply mul_left_cancel₀ hc
    calc
      _ = ((y.1:ℤ)+D-y.2-((x.1:ℤ)+D-x.2)) * ((c:ℤ)*V) := by ring
      _ = ((c:ℤ)*R) * ((x.2:ℤ)-y.2) := by rw [hv,hr]; linarith only [heq]
      _ = _ := by ring
  have hz := bucket_same he.2.2 hm
  have hu : (x.1:ℤ)+y.2 = (y.1:ℤ)+x.2 := by omega
  have hdif := congrArg (fun t : ℤ => (a:ℤ)*t) hu
  have hy2 : (x.2:ℤ) = y.2 := by
    apply mul_left_cancel₀ (by positivity : (a:ℤ)+b ≠ 0)
    linarith only [hdif,heq]
  apply Prod.ext <;> omega

def badSet (U B K q : ℕ) := (Ioc U B).filter fun a => a < a.gcd q * K

theorem bad_card (U B K q : ℕ) (hq : 0 < q) :
    (badSet U B K q).card ≤ q.divisors.card * K := by
  let f (a : ℕ) := (a.gcd q, a/(a.gcd q))
  refine le_trans ?_ (show (q.divisors ×ˢ range K).card ≤ _ by simp)
  apply card_le_card_of_injOn f
  · intro a ha
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩,mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_right a hq)).mpr
      ((mem_filter.mp ha).2.trans_eq (Nat.mul_comm ..))
  · intro a _ b _ e
    have h := congrArg (fun z : ℕ × ℕ => z.1*z.2) e
    simpa only [f, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h

theorem bad_one (U B K : ℕ) (hk : K ≤ U) : badSet U B K 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hu,hbad⟩ := mem_filter.mp ha
  have e := (mem_Ioc.mp hu).1
  simp only [Nat.gcd_one_right,one_mul] at hbad
  omega

theorem sum_gcdQ (n Q : ℕ) (hn : 0<n) :
    (∑ q ∈ Icc 1 Q, (q.gcd n : ℝ)) ≤ (n.divisors.card:ℝ) * Q := by
  have eq : Icc 1 Q = (range (Q+1)).filter fun q => q ≠ 0 := by
    ext q; simp only [mem_Icc, mem_filter, mem_range]; omega
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ n.divisors, if d ∣ q then (d:ℝ) else 0 := by
      refine sum_le_sum fun q _ => ?_
      have mem : q.gcd n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, hn.ne'⟩
      have h := single_le_sum (s := n.divisors) (f := fun d => if d ∣ q then (d:ℝ) else 0)
        (fun _ _ => by split_ifs <;> positivity) mem
      simpa only [ite_eq_left (Nat.gcd_dvd_left q n)] using h
    _ ≤ ∑ _ ∈ n.divisors, (Q:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter, eq, filter_filter, sum_const, Nat.card_multiples', nsmul_eq_mul]
      exact_mod_cast Nat.div_mul_le_self Q d
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic

def width (n H q : ℕ) : ℝ := (H:ℝ) / (q*n:ℝ)

def charge (n H a b q d : ℕ) (z : ℕ × ℕ) : ℝ :=
  (d:ℝ)*|sineKernel (width n H q) (badH n a b z)|

theorem gcd_charge {n a b q d : ℕ} {z : ℕ × ℕ}
    (hq : 0 < q) (hd : d ∣ q) (hz : d ∣ (badH n a b z).natAbs) :
    (a.gcd b).gcd d ≤ q.gcd n := by
  let e := (a.gcd b).gcd d
  have he : e ∣ d := Nat.gcd_dvd_right _ _
  have h1 := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (a.gcd b) d))
    (h_gcd (a:=a) (b:=b) (n:=n) z)
  have h2 : (e:ℤ) ∣ badH n a b z := by
    have h := Int.natCast_dvd_natCast.mpr (dvd_trans he hz)
    rw [Int.natCast_natAbs, dvd_abs] at h
    exact h
  have h3 : (e:ℤ) ∣ (n:ℤ) := by simpa using dvd_sub h1 h2
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hq)
    (Nat.dvd_gcd (dvd_trans he hd) (Int.natCast_dvd_natCast.mp h3))

theorem charge_code {n a b q d H D : ℕ} {z : ℕ × ℕ}
    (hn : 0<n) (ha : 0<a) (small : 2*H*a ≤ n)
    (hq : 0 < q) (hd : d ∣ q) (hz : d ∣ (badH n a b z).natAbs) :
    charge n H a b q d z ≤
      2*(q.gcd n:ℝ)/(a.gcd b:ℝ) * ((badCode n D a b d z).2.1:ℝ)⁻¹ := by
  let c := a.gcd b
  let l := c.lcm d
  let h := badH n a b z
  let t := h.natAbs / l
  let g := q.gcd n
  let s := |sineKernel (width n H q) (h:ℝ)|
  have cp : 0<c := Nat.gcd_pos_of_pos_left b ha
  have gp : 0<g := Nat.gcd_pos_of_pos_left n hq
  have hs : 0 ≤ s := abs_nonneg _
  have hw : 0 ≤ width n H q := by unfold width; positivity
  have hg : (1:ℝ) ≤ g := by exact_mod_cast gp
  have bound : (d:ℝ)*s*c ≤ g := by
    apply le_trans _ hg
    have dc : d ≤ q := Nat.le_of_dvd hq hd
    have ca : c ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
    calc
      _ ≤ (q:ℝ)*(2*width n H q)*a := by
        gcongr
        exact abs_sineKernel_le _ _ hw
      _ = (2*(H:ℝ)*a)/n := by unfold width; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast small)
  have term : (d:ℝ)*s*c*t ≤ g := by
    have dt : (d:ℝ)*c = (c.gcd d:ℝ)*l := by
      exact_mod_cast ((Nat.mul_comm d c).trans (Nat.gcd_mul_lcm c d).symm)
    have lt : (l:ℝ)*t ≤ |(h:ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast Nat.mul_div_le h.natAbs l
    calc
      _ = ((d:ℝ)*c)*(s*t) := by ring
      _ = (c.gcd d:ℝ) * (s * (l*t:ℝ)) := by rw [dt]; ring
      _ ≤ (c.gcd d:ℝ) * (s * |(h:ℝ)|) := by gcongr
      _ ≤ (c.gcd d:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (abs_sineKernel_mul_abs_le _ _ hw)
      _ ≤ _ := by exact_mod_cast gcd_charge hq hd hz
  change (d:ℝ)*s ≤ 2*(g:ℝ)/c * ((t+1:ℕ):ℝ)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  push_cast
  linarith only [bound,term]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic


def harm (n : ℕ) : ℝ := 1 + Real.log ((n:ℝ)+1)
def badCost (n U D q : ℕ) : ℝ := 4 * harm n * (q.gcd n:ℝ) * (2*(D:ℝ)/((U:ℝ)+1)+1)
theorem harm_pos (n : ℕ) : 0 < harm n :=
  by unfold harm; linarith [Real.log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)]
theorem badCost_nn (n U D q : ℕ) : 0 ≤ badCost n U D q := by
  have := harm_pos n
  unfold badCost; positivity

theorem ratio {a b U D : ℕ} (ha : U<a) :
    ((↑(2*D/((a+b)/a.gcd b)):ℝ)+1) / (a.gcd b:ℝ) ≤ 2*(D:ℝ)/((U:ℝ)+1)+1 := by
  let c := a.gcd b
  let R := (a+b)/c
  let k := 2*D/R
  have hp : 0 < a := by omega
  have cp : 0 < c := Nat.gcd_pos_of_pos_left b hp
  have he : c*R = a+b := Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have bound : k*(U+1) ≤ 2*D*c := calc
    _ ≤ k*(a+b) := Nat.mul_le_mul_left _ (by omega)
    _ = k*R*c := by rw [← he]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  change ((k:ℝ)+1)/c ≤ _
  rw [add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast bound
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast cp)

theorem charge_sum {n a b q d H D U : ℕ}
    (hn : 0<n) (ha : U<a) (small : 2*H*a ≤ n)
    (hq : 0 < q) (hd : d ∣ q)
    (S : Finset (ℕ × ℕ)) (hed : ∀ z ∈ S, z ∈ edges n D)
    (hs : ∀ z ∈ S, a*z.1 ≤ n ∧ b*z.2 ≤ n)
    (hdv : ∀ z ∈ S, d ∣ (badH n a b z).natAbs) :
    ∑ z ∈ S, charge n H a b q d z ≤ badCost n U D q := by
  let c := a.gcd b
  let k := 2*D/((a+b)/c)
  let K := 2*(q.gcd n:ℝ)/(c:ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  have hap : 0<a := by omega
  have hh := harm_pos n
  let T := (univ : Finset Bool) ×ˢ (Icc 1 (n+1) ×ˢ range (k+1))
  calc
    _ ≤ ∑ t ∈ T, K * (t.2.1:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn _ (badCode_inj hap S hed hdv)
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact badCode_mem (hed z hz) (hs z hz).1 (hs z hz).2
      · intro z hz
        exact charge_code hn hap small hq hd (hdv z hz)
      · intro y _ _
        positivity
    _ = 2 * ((k:ℝ)+1) * K * (∑ t ∈ Icc 1 (n+1), (t:ℝ)⁻¹) := by
      simp only [T, sum_product, sum_const, card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, card_univ, Fintype.card_bool, Nat.cast_ofNat]
      simp only [← mul_sum]
      ring
    _ ≤ 2 * ((k:ℝ)+1) * K * harm n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [harm, Nat.cast_add, Nat.cast_one] using sum_inverse_Icc_le (n+1)
    _ = 4 * harm n * (q.gcd n:ℝ) * (((k:ℝ)+1)/(c:ℝ)) := by unfold K; ring
    _ ≤ badCost n U D q := mul_le_mul_of_nonneg_left (ratio ha) (by positivity)

def arcCoeff (n H q : ℕ) (h : ℤ) : ℂ :=
  ramanujan q h * (sineKernel (width n H q) (h:ℝ) : ℂ)
theorem ram_charge {n H a b q : ℕ} (hq : 1 < q) (z : ℕ × ℕ) :
    ‖arcCoeff n H q (badH n a b z)‖ ≤ ∑ e ∈ q.divisors,
      if q/e ∣ (badH n a b z).natAbs then charge n H a b q (q/e) z else 0 := by
  haveI : NeZero q := ⟨by omega⟩
  let h := badH n a b z
  have eh : ‖ramanujan q h‖ = ‖ramanujan q (h.natAbs:ℤ)‖ := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 h with h1|h1
    · rw [abs_of_nonneg h1]
    · rw [abs_of_nonpos h1, norm_ramanujan_neg]
  unfold arcCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (eh.le.trans (norm_ramanujan_le_divisor_sum hq h.natAbs))
    (abs_nonneg _)).trans ?_
  rw [sum_mul]
  simp only [ite_mul, zero_mul, charge, h, le_refl]

theorem arc_sum {n H a b q D U : ℕ}
    (hn : 0<n) (ha : U<a) (small : 2*H*a ≤ n) (hq : 1<q)
    (S : Finset (ℕ × ℕ)) (hed : ∀ z ∈ S, z ∈ edges n D)
    (hs : ∀ z ∈ S, a*z.1 ≤ n ∧ b*z.2 ≤ n) :
    ∑ z ∈ S, ‖arcCoeff n H q (badH n a b z)‖ ≤ (q.divisors.card:ℝ)*badCost n U D q := by
  refine (sum_le_sum (s:=S) fun z _ => ram_charge (n:=n) (a:=a) (b:=b) (H:=H) hq z).trans ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  rw [← sum_filter]
  exact charge_sum hn ha small (by omega) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)) _
    (fun z hz => hed z (mem_filter.mp hz).1) (fun z hz => hs z (mem_filter.mp hz).1)
    (fun z hz => (mem_filter.mp hz).2)

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic


def badValue (n U B D H K q : ℕ) : ℂ :=
  ∑ z ∈ edges n D, ∑ a ∈ badSet U B K q, ∑ b ∈ badSet U B K q,
    coef n U B z.1 a * coef n U B z.2 b * arcCoeff n H q (badH n a b z)

theorem bad_ab {n U B D H q a b T : ℕ}
    (hn : 1 ≤ n) (hq : 1<q) (ha : U<a) (small : 2*H*a ≤ n)
    (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    ‖∑ z ∈ edges n D,
      coef n U B z.1 a * coef n U B z.2 b * arcCoeff n H q (badH n a b z)‖ ≤
      ((T:ℝ)*Real.log n)^2 * ((q.divisors.card:ℝ)*badCost n U D q) := by
  let S := (edges n D).filter (fun z => a*z.1 ≤ n ∧ b*z.2 ≤ n)
  have sup : S ⊆ edges n D := filter_subset _ _
  have eq : ∀ z ∈ edges n D, z ∉ S →
      coef n U B z.1 a * coef n U B z.2 b * arcCoeff n H q (badH n a b z) = 0 := by
    intro z hz h
    by_cases h1 : a*z.1 ≤ n
    · have h2 : ¬ b*z.2 ≤ n := fun h2 => h (mem_filter.mpr ⟨hz,h1,h2⟩)
      simp [coef,h2]
    · simp [coef,h1]
  rw [← sum_subset sup eq]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arc_sum hn ha small hq S
    (fun z hz => sup hz) (fun z hz => (mem_filter.mp hz).2)) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul, norm_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (coef_le hn ht) (coef_le hn ht)
    (norm_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn))))
    (norm_nonneg _)

theorem bad_q {n U B D H q K T : ℕ}
    (hn : 1 ≤ n) (hq : 1≤q) (hqn : q≤n) (hk : K ≤ U) (small : 2*H*B ≤ n)
    (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    ‖badValue n U B D H K q‖ ≤
      (((T:ℝ)*K)^2 * ((T:ℝ)*Real.log n)^2 * T) * badCost n U D q := by
  have hc := badCost_nn n U D q
  rcases eq_or_lt_of_le hq with eq|q1
  · subst q
    simp only [badValue, bad_one U B K hk, sum_empty, sum_const_zero, norm_zero]
    positivity
  let S := badSet U B K q
  have tq : (q.divisors.card:ℝ) ≤ T := by exact_mod_cast ht q hq hqn
  have hs : (S.card:ℝ) ≤ (T:ℝ)*K := by
    exact_mod_cast (bad_card U B K q hq).trans (Nat.mul_le_mul_right K (ht q hq hqn))
  unfold badValue
  rw [sum_comm]
  simp_rw [sum_comm (s:=edges n D) (t:=badSet U B K q)]
  calc
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, ((T:ℝ)*Real.log n)^2 * ((q.divisors.card:ℝ)*badCost n U D q) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      obtain ⟨ha1, haB⟩ := mem_Ioc.mp (mem_filter.mp ha).1
      exact (norm_sum_le _ _).trans (sum_le_sum fun b _ =>
        bad_ab hn q1 ha1 ((Nat.mul_le_mul_left _ haB).trans small) ht)
    _ = (S.card:ℝ)^2 * ((T:ℝ)*Real.log n)^2 * q.divisors.card * badCost n U D q := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

def badBudget (n U D Q K T : ℕ) : ℝ :=
  ((T:ℝ)*K)^2 * ((T:ℝ)*Real.log n)^2 * T *
  (4*harm n*(2*(D:ℝ)/((U:ℝ)+1)+1)) * (T*Q:ℝ)

theorem both_bad {n U B D H Q K T : ℕ}
    (hn : 1 ≤ n) (hQ : Q≤n) (hk : K ≤ U) (small : 2*H*B ≤ n)
    (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    ‖∑ q ∈ Icc 1 Q, badValue n U B D H K q‖ ≤ badBudget n U D Q K T := by
  let C := ((T:ℝ)*K)^2 * ((T:ℝ)*Real.log n)^2 * T *
    (4*harm n*(2*(D:ℝ)/((U:ℝ)+1)+1))
  have hh := harm_pos n
  have cp : 0 ≤ C := by unfold C; positivity
  have t : (n.divisors.card:ℝ) ≤ T := by exact_mod_cast ht n hn le_rfl
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, C * (q.gcd n:ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      refine (bad_q hn (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hQ) hk small ht).trans_eq ?_
      unfold C badCost; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_gcdQ n Q hn).trans
        (mul_le_mul_of_nonneg_right t (by positivity))) cp

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier

/- Center separation and uniqueness adapted from the arc geometry in
   B13BilateralVaughanReduction (Apache-2.0), with the same reduced fractions. -/
theorem centerSep {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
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

theorem centerEq {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hb : b.Coprime r) (he : a*r=b*q) : q=r ∧ a=b := by
  have h₁ : q ∣ a*r := he ▸ Nat.dvd_mul_left q b
  have h₂ : r ∣ b*q := he.symm ▸ Nat.dvd_mul_left r a
  have eq := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left h₁) (hb.symm.dvd_of_dvd_mul_left h₂)
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩



def cell (n H q u : ℕ) : Set ℝ :=
  Set.Icc (0:ℝ) 1 ∩ {x : ℝ | |x - (u:ℝ)/q| ≤ width n H q}

theorem cell_meas (n H q u : ℕ) : MeasurableSet (cell n H q u) :=
  measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const)

theorem cell_sub (n H q u : ℕ) : cell n H q u ⊆ Set.Icc (0:ℝ) 1 :=
  Set.inter_subset_left

theorem width_bound {n Q H q r : ℕ} (hn : 0<n) (hq : 0<q) (hr : 0<r)
    (hqQ : q≤Q) (hrQ : r≤Q) (hsep : 2*H*Q<n) :
    width n H q + width n H r < 1/((q:ℝ)*r) := by
  have h : H*r+H*q < n := by
    nlinarith only [hsep, Nat.mul_le_mul_left H hqQ, Nat.mul_le_mul_left H hrQ]
  unfold width
  field_simp
  rw [← Nat.mul_add] at h
  exact_mod_cast h

theorem cell_unique {n Q H q r u v : ℕ} {t : ℝ}
    (hn : 0<n) (hsep : 2*H*Q<n) (hq : q ∈ Icc 1 Q) (hr : r ∈ Icc 1 Q)
    (hu : u ∈ numSet q) (hv : v ∈ numSet r)
    (hx : t ∈ cell n H q u) (hy : t ∈ cell n H r v) : q = r ∧ u = v := by
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr1,hrQ⟩ := mem_Icc.mp hr
  apply centerEq hq1 hr1 (mem_filter.mp hu).2 (mem_filter.mp hv).2
  by_contra he
  have h1 : |t-(u:ℝ)/q| ≤ width n H q := hx.2
  have h2 : |t-(v:ℝ)/r| ≤ width n H r := hy.2
  rw [abs_sub_comm] at h1
  exact (not_lt_of_ge ((centerSep hq1 hr1 he).trans
    ((abs_sub_le _ t _).trans (add_le_add h1 h2)))) (width_bound hn hq1 hr1 hqQ hrQ hsep)

def cells {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n H q : ℕ) (f : ℝ → E) : E :=
  ∑ u ∈ numSet q, ∫ t in cell n H q u, f t

theorem cell_integrable {E : Type} [NormedAddCommGroup E] (n H q u : ℕ)
    {f : ℝ → E} (hf : Continuous f) : IntegrableOn f (cell n H q u) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (cell_sub ..)

theorem split_wide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n Q H : ℕ} (hn : 0<n) (hsep : 2*H*Q<n) {f : ℝ → E} (hf : Continuous f) :
    (∫ t in Set.Icc (0:ℝ) 1 ∩ GoldbachTransitionSquare.wide n Q H, f t) =
    ∑ q ∈ Icc 1 Q, cells n H q f := by
  classical
  let J := Set.Icc (0:ℝ) 1 ∩ GoldbachTransitionSquare.wide n Q H
  let s := (Icc 1 Q).sigma numSet
  let A : (Σ _ : ℕ, ℕ) → Set ℝ := fun i => cell n H i.1 i.2
  have eq : J = ⋃ i ∈ s, A i := by
    ext t
    simp only [J,Set.mem_inter_iff,GoldbachTransitionSquare.wide,Set.mem_ofPred_eq,
      Set.mem_iUnion,s,mem_sigma,A,cell,width,numSet,mem_Icc,mem_filter,mem_range]
    constructor
    · rintro ⟨ht,q,u,hq,hQ,hu,hc,hx⟩
      exact ⟨⟨q,u⟩, ⟨⟨hq,hQ⟩, Nat.lt_succ_of_le hu,hc⟩,ht,hx⟩
    · rintro ⟨⟨q,u⟩,⟨⟨hq,hQ⟩,hu,hc⟩,ht,hx⟩
      exact ⟨ht,q,u,hq,hQ,Nat.le_of_lt_succ hu,hc,hx⟩
  have pair : (s:Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint A := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨q,u⟩ := i
    obtain ⟨r,v⟩ := j
    obtain ⟨hq,hu⟩ := mem_sigma.mp hi
    obtain ⟨hr,hv⟩ := mem_sigma.mp hj
    obtain ⟨e1,e2⟩ := cell_unique hn hsep hq hr hu hv hx hy
    exact hne (by simp_all only)
  change (∫ t in J, f t) = _
  rw [eq, integral_biUnion_finset s (fun i _ => cell_meas n H i.1 i.2) pair
    (fun _ _ => cell_integrable _ _ _ _ hf)]
  rw [show s = (Icc 1 Q).sigma numSet from rfl, sum_sigma]
  rfl

theorem cell_full {n H q u : ℕ} (hn : 0<n) (hH : H≤n) (hq : 1<q) (hu : u ∈ numSet q) :
    cell n H q u = Set.Icc (-width n H q + (u:ℝ)/q) (width n H q + (u:ℝ)/q) := by
  have hcop := (mem_filter.mp hu).2
  have huq : u ≤ q := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu).1)
  have up : 0 < u := Nat.pos_of_ne_zero (by intro e; subst u; simp at hcop; omega)
  have ul : u+1 ≤ q := by
    by_contra! ne
    have e : u = q := by omega
    subst u; simp at hcop; omega
  have hw : width n H q ≤ 1/(q:ℝ) := by
    unfold width
    field_simp
    exact_mod_cast hH
  have u1 : 1/(q:ℝ) ≤ (u:ℝ)/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast up) (by positivity)
  have u2 : (u:ℝ)/q+1/q ≤ 1 := by
    rw [← add_div, div_le_one (by positivity)]
    exact_mod_cast ul
  ext t
  simp only [cell,Set.mem_inter_iff,Set.mem_Icc,Set.mem_ofPred_eq,abs_le]
  constructor
  · rintro ⟨_,h₁,h₂⟩; constructor <;> linarith
  · rintro ⟨h₁,h₂⟩; constructor <;> constructor <;> linarith

theorem cells_mode {n H q : ℕ} (hn : 0<n) (hH : H≤n) (hq : 1<q) (k : ℤ) :
    cells n H q (mode k) = arcCoeff n H q k := by
  unfold cells arcCoeff ramanujan
  rw [sum_mul]
  refine sum_congr rfl fun u hu => ?_
  have hw : 0 ≤ width n H q := by unfold width; positivity
  rw [cell_full hn hH hq hu, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_comp_add_right,
    ← phase_integral_symmetric, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold mode frequency DyadicMixedB4Geometric.phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


theorem cells_sum {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Finset ι} {f : ι → ℝ → E} (n H q : ℕ) (hf : ∀ i ∈ s, Continuous (f i)) :
    cells n H q (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cells n H q (f i) := by
  unfold cells
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => integral_finsetSum _ fun i hi => cell_integrable _ _ _ _ (hf i hi)

theorem cells_sub {f g : ℝ → ℂ} (n H q : ℕ) (hf : Continuous f) (hg : Continuous g) :
    cells n H q (fun x => f x - g x) = cells n H q f - cells n H q g := by
  unfold cells
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => integral_sub (cell_integrable _ _ _ _ hf) (cell_integrable _ _ _ _ hg)

theorem cells_mul (n H q : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    cells n H q (fun x => c * f x) = c * cells n H q f := by
  unfold cells
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

def pol (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (p : ℕ) (t : ℝ) :=
  ∑ a ∈ A, c p a * mode ((a*p:ℕ):ℤ) t

def cross (n D : ℕ) (f : ℕ → ℝ → ℂ) (t : ℝ) :=
  (∑ z ∈ edges n D, f z.1 t * f z.2 t) * mode (-(n:ℤ)) t

theorem pol_cont (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (p : ℕ) : Continuous (pol A c p) := by
  unfold pol mode frequency; fun_prop

theorem cross_cont (n D : ℕ) {f : ℕ → ℝ → ℂ} (hf : ∀ p, Continuous (f p)) : Continuous (cross n D f) := by
  unfold cross
  exact (continuous_finsetSum _ fun i _ => (hf _).mul (hf _)).mul (continuous_mode _)

theorem pol_row (n U B p : ℕ) : pol (Ioc U B) (coef n U B) p = row (B+1) p (coef n U B p) := by
  funext t
  unfold pol row
  have e (a : ℕ) : mode ((a*p:ℕ):ℤ) t = mode a (p*t) := by
    unfold mode frequency
    push_cast
    congr 1; ring
  simp_rw [e]
  refine sum_subset (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp ha).2)) ?_
  intro a ha h
  have h1 : ¬ U < a := fun e => h (mem_Ioc.mpr ⟨e,Nat.le_of_lt_succ (mem_range.mp ha)⟩)
  simp [coef,h1]

theorem cross_expand (n D : ℕ) (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (t : ℝ) :
    cross n D (pol A c) t = ∑ z ∈ edges n D, ∑ a ∈ A, ∑ b ∈ A,
      c z.1 a * c z.2 b * mode (badH n a b z) t := by
  unfold cross pol
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  unfold mode frequency badH
  push_cast
  rw [show ((a:ℂ)*z.1+b*z.2-n)*(2*Real.pi*Complex.I)*t =
    (a:ℂ)*z.1*(2*Real.pi*Complex.I)*t + (b:ℂ)*z.2*(2*Real.pi*Complex.I)*t +
      (-(n:ℂ))*(2*Real.pi*Complex.I)*t by ring, Complex.exp_add, Complex.exp_add]
  ring

theorem bad_exact {n H q U K : ℕ} (hn : 0<n) (hH : H≤n) (hq : 1≤q) (hk : K ≤ U) (B D : ℕ) :
    cells n H q (cross n D (pol (badSet U B K q) (coef n U B))) = badValue n U B D H K q := by
  rcases eq_or_lt_of_le hq with hq'|hq'
  · subst q
    simp [cells, badValue, bad_one U B K hk, cross, pol]
  rw [show cross n D (pol (badSet U B K q) (coef n U B)) = _ from
    funext (cross_expand n D (badSet U B K q) (coef n U B))]
  unfold badValue
  rw [cells_sum n H q (by intros; unfold mode frequency; fun_prop)]
  refine sum_congr rfl fun z _ => ?_
  rw [cells_sum n H q (by intros; unfold mode frequency; fun_prop)]
  refine sum_congr rfl fun a _ => ?_
  rw [cells_sum n H q (by intros; unfold mode frequency; fun_prop)]
  refine sum_congr rfl fun b _ => ?_
  rw [cells_mul, cells_mode hn hH hq']

def remnant (n U B D H K q : ℕ) := cells n H q (fun t =>
  cross n D (pol (Ioc U B) (coef n U B)) t -
  cross n D (pol (badSet U B K q) (coef n U B)) t)

theorem wide_estimate {n U B D H Q K T : ℕ} (hn : 0<n)
    (hQ : 0<Q) (hQn : Q≤n) (hsep : 2*H*Q<n)
    (hk : K ≤ U) (small : 2*H*B ≤ n)
    (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    ‖arcRows (GoldbachTransitionSquare.wide n Q H) (edges n D) (B+1) n (coef n U B)‖ ≤
      (∑ q ∈ Icc 1 Q, ‖remnant n U B D H K q‖) + badBudget n U D Q K T := by
  have hH : H ≤ n := le_trans (by nlinarith) hsep.le
  have e : pairRows (edges n D) (B+1) n (coef n U B) =
      cross n D (pol (Ioc U B) (coef n U B)) := by
    funext t; simp only [pairRows, cross, pol_row]
  rw [arcRows, e, split_wide hn hsep (cross_cont _ _ (fun _ => pol_cont ..))]
  have split (q : ℕ) (hq : q ∈ Icc 1 Q) :
      cells n H q (cross n D (pol (Ioc U B) (coef n U B))) =
      remnant n U B D H K q + badValue n U B D H K q := by
    unfold remnant
    rw [cells_sub _ _ _ (cross_cont _ _ (fun _ => pol_cont ..)) (cross_cont _ _ (fun _ => pol_cont ..)),
      bad_exact hn hH (mem_Icc.mp hq).1 hk, sub_add_cancel]
  rw [sum_congr rfl split, sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (norm_sum_le ..) (both_bad hn hQn hk small ht))

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier

theorem good_center_inj {a g q r u v : ℕ}
    (hg : 0 < g) (hq : 0 < q) (_hr : 0 < r)
    (hu : u.Coprime q) (hv : v.Coprime r)
    (haq : a.gcd q = g) (har : a.gcd r = g)
    (hc : u / (q / g) = v / (r / g))
    (he : (Nat.mod (a * u) q) * r = (Nat.mod (a * v) r) * q) : q = r ∧ u = v := by
  have gu : Nat.gcd (Nat.mod (a * u) q) q = g := by
    refine (Nat.gcd_rec q (a*u)).symm.trans ?_
    rw [hu.gcd_mul_right_cancel_right a, Nat.gcd_comm q a, haq]
  have gv : Nat.gcd (Nat.mod (a * v) r) r = g := by
    refine (Nat.gcd_rec r (a*v)).symm.trans ?_
    rw [hv.gcd_mul_right_cancel_right a, Nat.gcd_comm r a, har]
  have hgr : g * r = g * q := by
    calc
      _ = Nat.gcd ((Nat.mod (a*u) q)*r) (q*r) := by rw [Nat.gcd_mul_right, gu]
      _ = Nat.gcd ((Nat.mod (a*v) r)*q) (r*q) := by rw [he, Nat.mul_comm q r]
      _ = _ := by rw [Nat.gcd_mul_right, gv]
  have hrq : r = q := Nat.eq_of_mul_eq_mul_left hg hgr
  subst r
  have hm : a*u ≡ a*v [MOD q] := Nat.eq_of_mul_eq_mul_right hq he
  have ht := Nat.ModEq.cancel_left_div_gcd hq hm
  rw [Nat.gcd_comm q a, haq] at ht
  change Nat.mod u (q/g) = Nat.mod v (q/g) at ht
  have hs : Nat.mod u (q/g) + q/g*(u/(q/g)) = u := Nat.mod_add_div u (q/g)
  rw [ht, hc] at hs
  exact ⟨rfl, hs.symm.trans (Nat.mod_add_div v (q/g))⟩

theorem good_color_le {a g q u : ℕ} (hg : 0 < g) (hq : 0 < q)
    (haq : a.gcd q = g) (hu : u ≤ q) : u / (q/g) ≤ g := by
  have hd : g ∣ q := by rw [← haq]; exact Nat.gcd_dvd_right a q
  have hp := Nat.div_pos (Nat.le_of_dvd hq hd) hg
  calc
    _ ≤ q / (q/g) := Nat.div_le_div_right hu
    _ = (g * (q/g)) / (q/g) := congrArg (fun x : ℕ => x / (q/g)) (Nat.mul_div_cancel' hd).symm
    _ = g := Nat.mul_div_cancel g hp

def expanded (n H q u : ℕ) (h : ℝ) :=
  Set.Icc ((u:ℝ)/q - width n H q - h) ((u:ℝ)/q + width n H q)

def cent (a q u : ℕ) : ℝ := ((Nat.mod (a*u) q:ℕ):ℝ)/q

def mapped (n H a q u : ℕ) (h : ℝ) :=
  Set.Icc (cent a q u - (a:ℝ)*(width n H q+h)) (cent a q u + a*width n H q)

def tight (n H Q B : ℕ) (h : ℝ) : Prop :=
  ∀ q ∈ Icc 1 Q, ∀ r ∈ Icc 1 Q,
    (B:ℝ) * (width n H q + width n H r + 2*h) < 1/((q:ℝ)*r)

theorem good_sep {n H Q B a g q r u v : ℕ} {h : ℝ}
    (ht : tight n H Q B h) (hh : 0≤h) (ha : a≤B) (hg : 0<g)
    (hq : q∈Icc 1 Q) (hr : r∈Icc 1 Q)
    (hu : u ∈ numSet q) (hv : v ∈ numSet r)
    (haq : a.gcd q = g) (har : a.gcd r = g)
    (hc : u / (q / g) = v / (r / g)) {x : ℝ}
    (hx : x ∈ mapped n H a q u h) (hy : x ∈ mapped n H a r v h) : q = r ∧ u = v := by
  have hq' := (mem_Icc.mp hq).1
  have hr' := (mem_Icc.mp hr).1
  apply good_center_inj hg hq' hr' (mem_filter.mp hu).2 (mem_filter.mp hv).2 haq har hc
  by_contra ne
  have hs : 1/((q:ℝ)*r) ≤ |cent a q u - cent a r v| := centerSep hq' hr' ne
  have hh' : 0 ≤ (a:ℝ) * h := by positivity
  have hlim : (a:ℝ) * (width n H q + width n H r + 2*h) < 1/((q:ℝ)*r) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
      (by unfold width; positivity)) (ht q hq r hr)
  apply (not_lt_of_ge hs)
  refine lt_of_le_of_lt (abs_le.mpr ?_) hlim
  rw [mapped,Set.mem_Icc] at hx hy
  constructor <;> linarith

theorem mapped_sub {n H Q B a q u : ℕ} {h : ℝ} (ht : tight n H Q B h) (hh : 0≤h)
    (ha : a≤B) (hq : q∈Icc 1 Q) : mapped n H a q u h ⊆ Set.Icc (-1:ℝ) 2 := by
  have hq' : 0<q := (mem_Icc.mp hq).1
  have e : cent a q u ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (Nat.mod_lt (a*u) hq').le)
  have e0 : 0 ≤ cent a q u := by unfold cent; positivity
  have h0 : 0 ≤ width n H q := by unfold width; positivity
  have eh : (a:ℝ)*(width n H q + h) ≤ 1 := by
    refine le_trans ?_ ((ht q hq q hq).le.trans ((div_le_one (by positivity)).mpr ?_))
    · gcongr <;> linarith
    · exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq'.ne' hq'.ne'))
  intro t hmem
  obtain ⟨l,r⟩ := Set.mem_Icc.mp hmem
  exact ⟨by linarith,by nlinarith⟩

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier

theorem map_integral {n H a q u : ℕ} {h : ℝ} (ha : 0<a) (hq : 0<q) (hh : 0≤h)
    {f : ℝ → ℝ} (fp : Function.Periodic f 1) :
    (∫ t in expanded n H q u h, f ((a:ℝ)*t)) =
    (a:ℝ)⁻¹ * ∫ x in mapped n H a q u h, f x := by
  have hw : 0 ≤ width n H q := by unfold width; positivity
  let k := a*u/q
  have e (x : ℝ) : f ((a:ℝ)*x) = f ((a:ℝ)*x - k) := by
    have g : Function.Periodic f (k:ℝ) := by simpa using fp.nsmul k
    exact (g.sub_eq _).symm
  have e1 : (a:ℝ)*((u:ℝ)/q) - k = cent a q u := by
    have hmod := Nat.mod_add_div (a*u) q
    have hcast : (↑(Nat.mod (a*u) q):ℝ) + (q:ℝ)*k = (a:ℝ)*u := by exact_mod_cast hmod
    unfold cent
    field_simp
    linarith
  have hl : (u:ℝ)/q - width n H q - h ≤ (u:ℝ)/q + width n H q := by linarith
  have hr : cent a q u - (a:ℝ)*(width n H q + h) ≤ cent a q u + (a:ℝ)*width n H q := by
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hw
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hh
    linarith
  rw [expanded, mapped, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
  rw [intervalIntegral.integral_congr (fun x _ => e x)]
  rw [intervalIntegral.integral_comp_mul_sub f (by positivity : (a:ℝ) ≠ 0), smul_eq_mul]
  rw [show (a:ℝ)*(u/q - width n H q - h) - k =
      cent a q u - (a:ℝ)*(width n H q+h) by rw [← e1];ring,
    show (a:ℝ)*(u/q + width n H q) - k =
      cent a q u + (a:ℝ)*width n H q by rw [← e1];ring]

abbrev Frac := Σ _ : ℕ, ℕ
def color (g : ℕ) (i : Frac) := i.2 / (i.1/g)
def charts (S : Finset ℕ) := S.sigma numSet

theorem color_mass {n H Q B a g : ℕ} {h : ℝ} {S : Finset ℕ}
    (ht : tight n H Q B h) (hh : 0≤h) (ha : a≤B) (hg : 0<g)
    (hs : ∀ q ∈ S, q ∈ Icc 1 Q ∧ a.gcd q = g)
    {f : ℝ → ℝ} (hf : Continuous f) (fn : ∀ x, 0 ≤ f x)
    (k : ℕ) :
    (∑ i ∈ (charts S).filter (fun i => color g i = k),
      ∫ x in mapped n H a i.1 i.2 h, f x) ≤ ∫ x in (-1:ℝ)..2, f x := by
  let T := (charts S).filter (fun i => color g i = k)
  let I : Frac → Set ℝ := fun i => mapped n H a i.1 i.2 h
  have sub (i : Frac) (hi : i ∈ T) : I i ⊆ Set.Icc (-1:ℝ) 2 :=
    mapped_sub ht hh ha (hs _ (mem_sigma.mp (mem_filter.mp hi).1).1).1
  have pair : (T : Set Frac).PairwiseDisjoint I := by
    rintro ⟨q,u⟩ hi ⟨r,v⟩ hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hi',ei⟩ := mem_filter.mp hi
    obtain ⟨hj',ej⟩ := mem_filter.mp hj
    obtain ⟨hqs,hu⟩ := mem_sigma.mp hi'
    obtain ⟨hrs,hv⟩ := mem_sigma.mp hj'
    obtain ⟨e1,e2⟩ := good_sep ht hh ha hg (hs _ hqs).1 (hs _ hrs).1 hu hv
      (hs _ hqs).2 (hs _ hrs).2 (ei.trans ej.symm) hx hy
    exact hne (by simp_all only)
  have hc : IntegrableOn f (Set.Icc (-1:ℝ) 2) := hf.continuousOn.integrableOn_compact isCompact_Icc
  change (∑ i ∈ T, ∫ x in I i, f x) ≤ _
  rw [← integral_biUnion_finset T (s:=I) (fun _ _ => measurableSet_Icc)
    pair (fun i hi => hc.mono_set (sub i hi)),
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set hc (Filter.Eventually.of_forall fn)
  exact Filter.Eventually.of_forall (fun x hx => by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact sub i hi hx)

theorem expanded_mass {n H Q B a g : ℕ} {h : ℝ} {S : Finset ℕ}
    (ht : tight n H Q B h) (hh : 0≤h) (ha : a≤B) (hap : 0<a) (hg : 0<g)
    (hs : ∀ q ∈ S, q ∈ Icc 1 Q ∧ a.gcd q = g)
    {f : ℝ → ℝ} (hf : Continuous f) (fn : ∀ x, 0 ≤ f x) (fp : Function.Periodic f 1) :
    (∑ q ∈ S, ∑ u ∈ numSet q, ∫ t in expanded n H q u h, f ((a:ℝ)*t)) ≤
      6*(g:ℝ)/a * (∫ x in (0:ℝ)..1, f x) := by
  have colors : ∀ i ∈ charts S, color g i ∈ range (g+1) := by
    intro i hi
    obtain ⟨hq,hu⟩ := mem_sigma.mp hi
    obtain ⟨hq',hga⟩ := hs _ hq
    exact mem_range.mpr (Nat.lt_succ_of_le (good_color_le hg (mem_Icc.mp hq').1 hga
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu).1))))
  let w : Frac → ℝ := fun i => ∫ x in mapped n H a i.1 i.2 h, f x
  have nn : 0 ≤ ∫ x in (0:ℝ)..1, f x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => fn x
  calc
    _ = (a:ℝ)⁻¹ * ∑ i ∈ charts S, w i := by
      rw [charts, sum_sigma,mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [mul_sum]
      exact sum_congr rfl fun u _ => map_integral hap (mem_Icc.mp (hs _ hq).1).1 hh fp
    _ ≤ (a:ℝ)⁻¹ * ∑ _i ∈ range (g+1), (∫ x in (-1:ℝ)..2, f x) := by
      rw [← sum_fiberwise_of_maps_to colors w]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => color_mass ht hh ha hg hs hf fn k)
        (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,
        B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.integral_three_periods hf fp]
      push_cast
      rw [show (a:ℝ)⁻¹ * (((g:ℝ)+1)*(3*(∫ x in (0:ℝ)..1, f x))) =
        ((g:ℝ)+1)*3/a*(∫ x in (0:ℝ)..1, f x) by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith [(show (1:ℝ)≤g by exact_mod_cast hg)]) (by positivity)) nn

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

theorem shift_box {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {l r h : ℝ} (hl : l ≤ r) (hh : 0 ≤ h) :
    h * (∫ x in l..r, f x) ≤ ∫ z in (l-h)..r, ∫ b in (0:ℝ)..h, f (z+b) := by
  have hL : l-h ≤ r := by linarith
  let F : ℝ → ℝ → ℝ := fun b z => f (z+b)
  have hc : Continuous (Function.uncurry F) := hf.comp (continuous_snd.add continuous_fst)
  have hi : IntegrableOn (Function.uncurry F) (Set.uIoc 0 h ×ˢ Set.uIoc (l-h) r) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hI : IntervalIntegrable (fun b => ∫ z in (l-h)..r, F b z) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh, IntegrableOn]
    simp_rw [intervalIntegral.integral_of_le hL]
    rw [Set.uIoc_of_le hh, Set.uIoc_of_le hL, IntegrableOn,
      Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  calc
    _ = ∫ _b in (0:ℝ)..h, (∫ x in l..r, f x) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ ∫ b in (0:ℝ)..h, ∫ z in (l-h)..r, F b z := by
      refine intervalIntegral.integral_mono_on hh intervalIntegrable_const hI ?_
      intro b hb
      dsimp [F]
      rw [intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_mono_interval (by linarith [hb.2]) hl (by linarith [hb.1])
        (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
    _ = _ := intervalIntegral_intervalIntegral_swap (F:=F) hi

def cube (X : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ p ∈ X, c p * mode (p:ℤ) t
theorem cube_cont (X : Finset ℕ) (c : ℕ → ℂ) : Continuous (cube X c) := by
  unfold cube mode frequency; fun_prop

theorem cube_period (X : Finset ℕ) (c : ℕ → ℂ) : Function.Periodic (fun t => ‖cube X c t‖^2) 1 := by
  intro t
  have e (p : ℕ) : mode (p:ℤ) (t+1) = mode (p:ℤ) t := periodic_mode _ t
  simp only [cube,e]

theorem cube_eval (X : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖cube X c t‖^2) = ∑ p ∈ X, ‖c p‖^2 := by
  let N := X.sup id + 1
  let z (j : ℕ) := if j ∈ X then c j else 0
  have sub : X ⊆ range N := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hp))
  have filt : (range N).filter (fun i => i ∈ X) = X := filter_mem_eq_inter.trans
    (inter_eq_right.mpr sub)
  have e (t : ℝ) : cube X c t = ∑ j ∈ range N, z j * mode j t := by
    simp only [cube,z,ite_mul,zero_mul,← sum_filter, filt]
  simp_rw [e]
  rw [parseval_real N z]
  simp only [z,apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    ← sum_filter, filt]

theorem fiber_period (A : Finset ℕ) (c : ℕ → ℂ) {g P : ℕ} (hg : 0<g) (hp : 0<P)
    (hd : ∀ a ∈ A, g ∣ a) {h : ℝ} (hh : 0≤h) (hl : h ≤ 1 / ((g:ℝ)*P)) :
    (∫ β in (0:ℝ)..h, ‖cube A c (P*β)‖^2) ≤ 1 / ((g:ℝ)*P) * ∑ a ∈ A, ‖c a‖^2 := by
  let C := A.image (fun a => a/g)
  let v (j : ℕ) := c (g*j)
  have inj : Set.InjOn (fun a => a/g) (A:Set ℕ) := by
    intro a ha b hb eq
    simpa only [Nat.mul_div_cancel' (hd _ ha), Nat.mul_div_cancel' (hd _ hb)] using
      congrArg (fun i => g*i) eq
  have e (β : ℝ) : cube A c (P*β) = cube C v ((g:ℝ)*P*β) := by
    unfold cube C
    rw [sum_image inj]
    refine sum_congr rfl fun a ha => ?_
    simp only [v,Nat.mul_div_cancel' (hd _ ha)]
    have eq : (g:ℂ) * ↑(a/g:ℕ) = a := by exact_mod_cast Nat.mul_div_cancel' (hd _ ha)
    have aux (k : ℕ) (he : (g:ℂ)*k = a) :
        mode (a:ℤ) (P*β) = mode (k:ℤ) ((g:ℝ)*P*β) := by
      unfold mode frequency
      push_cast
      rw [← he]
      congr 1; ring
    rw [aux _ eq]
  have eq : ∑ i ∈ C, ‖v i‖^2 = ∑ a ∈ A, ‖c a‖^2 := by
    unfold C
    rw [sum_image inj]
    exact sum_congr rfl fun a ha => by simp only [v,Nat.mul_div_cancel' (hd _ ha)]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left (fun x => ‖cube C v x‖^2) (by positivity : (g:ℝ)*P ≠ 0),
    mul_zero, smul_eq_mul, one_div, ← eq, ← cube_eval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : (g:ℝ)*P*h ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hl
  exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hi
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    ((((cube_cont C v).norm.pow 2) : Continuous (fun x => ‖cube C v x‖^2)).intervalIntegrable _ _)

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

open B13BilateralVaughanReductionProof
open DyadicMixedB4Geometric DyadicMixedB4ArcCenters DyadicMixedB4ProgressionApprox

def wave (b : ℝ) (j : ℕ) := DyadicMixedB4Geometric.phase (-(j:ℝ)*b)

theorem wave_step {b h : ℝ} (hb : 0 ≤ b) (bh : b ≤ h) (j : ℕ) :
    ‖wave b j - wave b (j+1)‖ ≤ 8*h := by
  unfold wave
  rw [norm_sub_rev, Nat.cast_add, Nat.cast_one, show -((j:ℝ)+1)*b = -(j:ℝ)*b + -b by ring,
    phase_add, ← mul_sub_one, norm_mul, norm_phase', one_mul]
  apply (norm_phase_sub_one_le _).trans
  rw [abs_neg, abs_of_nonneg hb]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) bh hb (by norm_num)

theorem prefix_formula (w : ℕ → ℂ) (k M : ℕ) (hk : k ≤ M) :
    w k = w M + ∑ j ∈ range M, if k ≤ j then w j - w (j+1) else 0 := by
  induction M with
  | zero => have : k = 0 := by omega
            simp [this]
  | succ m ih =>
    by_cases h : k ≤ m
    · rw [sum_range_succ, if_pos h, ← add_assoc, add_comm (w (m+1))]
      linear_combination ih h
    · have he : k = m+1 := by omega
      rw [sum_eq_zero (fun j hj => if_neg (show ¬k ≤ j by have := mem_range.mp hj; omega)), he, add_zero]

def block (A X : Finset ℕ) (c : ℕ → ℕ → ℂ) (t : ℝ) := ∑ p ∈ X, pol A c p t
theorem block_cont (A X : Finset ℕ) (c : ℕ → ℕ → ℂ) : Continuous (block A X c) := by
  exact continuous_finsetSum _ fun p _ => pol_cont A c p

def maskC (c : ℕ → ℕ → ℂ) (P j a p : ℕ) := if a*(P-p) ≤ j then c p a else 0
def partialBox (A X : Finset ℕ) (c : ℕ → ℕ → ℂ) (P : ℕ) (z b : ℝ) (j : ℕ) :=
  cube A (fun a => cube X (maskC c P j a) (a*z)) (P*b)

theorem shift_term (z b : ℝ) (a p P : ℕ) (hp : p≤P) :
    mode ((a*p:ℕ):ℤ) (z+b) =
      wave b (a*(P-p)) * (mode (p:ℤ) (a*z) * mode (a:ℤ) (P*b)) := by
  unfold wave DyadicMixedB4Geometric.phase mode frequency
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_sub hp]
  ring

theorem block_shift {A X : Finset ℕ} {P M : ℕ}
    (hp : ∀ p ∈ X, p≤P) (hw : ∀ a ∈ A, ∀ p ∈ X, a*(P-p) ≤ M)
    (c : ℕ → ℕ → ℂ) (z b : ℝ) :
    block A X c (z+b) = wave b M * partialBox A X c P z b M +
      ∑ j ∈ range M, (wave b j - wave b (j+1)) * partialBox A X c P z b j := by
  unfold block pol partialBox cube
  simp only [sum_mul, mul_sum]
  rw [sum_comm (s:=X), sum_comm (s:=range M), ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s:=range M), ← sum_add_distrib]
  refine sum_congr rfl fun p hx => ?_
  rw [shift_term z b a p P (hp p hx), prefix_formula (wave b) _ _ (hw a ha p hx)]
  simp only [maskC, if_pos (hw a ha p hx), add_mul, mul_add, sum_mul, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun j _ => ?_
    split <;> ring

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

open B13BilateralVaughanReductionProof.DyadicMixedB4Geometric
def price (M : ℕ) (h : ℝ) (j : ℕ) : ℝ := if j = M then 2 else 128*h^2*M
theorem price_nn (M : ℕ) (h : ℝ) (j : ℕ) : 0 ≤ price M h j := by unfold price; split <;> positivity
theorem price_sum {M : ℕ} {h : ℝ} (hh : 0≤h) (hs : h*M ≤ 1) :
    ∑ j ∈ range (M+1), price M h j ≤ 130 := by
  rw [sum_range_succ, sum_congr (f:=price M h) rfl (g:=fun _ => 128*h^2*M)
    (fun j hj => if_neg (ne_of_lt (mem_range.mp hj))), sum_const, nsmul_eq_mul,card_range,
    price,if_pos rfl]
  nlinarith [show (h*M)^2 ≤ 1 from pow_le_one₀ (by positivity) hs]

theorem wave_sq {M : ℕ} {b h : ℝ} (hb : 0≤b) (bh : b≤h) (v : ℕ → ℂ) :
    ‖wave b M * v M + ∑ j ∈ range M, (wave b j - wave b (j+1))*v j‖^2 ≤
    ∑ j ∈ range (M+1), price M h j * ‖v j‖^2 := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ)) (fun j=>‖v j‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] at hs
  have he : ‖∑ j ∈ range M, (wave b j - wave b (j+1))*v j‖ ≤
      8*h*(∑ j ∈ range M, ‖v j‖) := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (wave_step hb bh j) (norm_nonneg _))
  rw [sum_range_succ, sum_congr (f:= fun j => price M h j * ‖v j‖^2) rfl (g:= fun j => 128*h^2*M*‖v j‖^2)
    (fun j hj => by rw [price,if_neg (ne_of_lt (mem_range.mp hj))]),
    ← mul_sum,price,if_pos rfl]
  have hn := (norm_add_le (wave b M*v M) _).trans (add_le_add_right he _)
  rw [norm_mul, wave, norm_phase',one_mul] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  nlinarith only [sq_nonneg (‖v M‖ - 8*h*∑ j ∈ range M, ‖v j‖),
    mul_le_mul_of_nonneg_left hs (sq_nonneg h)]

def traceSq (X : Finset ℕ) (c : ℕ → ℕ → ℂ) (P j a : ℕ) (z : ℝ) :=
  ‖cube X (maskC c P j a) (a*z)‖^2

theorem trace_cont (X : Finset ℕ) (c : ℕ → ℕ → ℂ) (P j a : ℕ) :
    Continuous (traceSq X c P j a) := by
    exact ((cube_cont X (maskC c P j a)).comp (continuous_const.mul continuous_id)).norm.pow 2

theorem avg_shift {A X : Finset ℕ} {P M g : ℕ} {h : ℝ}
    (hg : 0<g) (hp : 0<P) (hd : ∀ a ∈ A, g ∣ a)
    (hx : ∀ p ∈ X, p≤P) (hw : ∀ a ∈ A, ∀ p ∈ X, a*(P-p) ≤ M)
    (hh : 0≤h) (hl : h ≤ 1/((g:ℝ)*P)) (c : ℕ → ℕ → ℂ) (z : ℝ) :
    (∫ b in (0:ℝ)..h, ‖block A X c (z+b)‖^2) ≤
      ∑ j ∈ range (M+1), price M h j * (1/((g:ℝ)*P)) * ∑ a ∈ A, traceSq X c P j a z := by
  have hc (j : ℕ) : Continuous (fun b => ‖partialBox A X c P z b j‖^2) := by
    exact ((cube_cont A (fun a => cube X (maskC c P j a) (a*z))).comp (continuous_const.mul continuous_id)).norm.pow 2
  calc
    _ ≤ ∫ b in (0:ℝ)..h, ∑ j ∈ range (M+1), price M h j * ‖partialBox A X c P z b j‖^2 := by
      refine intervalIntegral.integral_mono_on hh
        ((((block_cont A X c).comp (continuous_const.add continuous_id)).norm.pow 2 : Continuous (fun b => ‖block A X c (z+b)‖^2)).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)).intervalIntegrable _ _) ?_
      intro b hb
      rw [block_shift hx hw]
      exact wave_sq hb.1 hb.2 _
    _ ≤ _ := by
      rw [intervalIntegral.integral_finsetSum (f:=fun j b => price M h j * ‖partialBox A X c P z b j‖^2) fun j _ =>
        (continuous_const.mul (hc j)).intervalIntegrable _ _]
      refine sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_assoc (price _ _ _) (1/_)]
      exact mul_le_mul_of_nonneg_left (fiber_period A _ hg hp hd hh hl) (price_nn _ _ _)

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


theorem lift_cell {h : ℝ} (hh : 0≤h) (n H q u : ℕ)
    {f W : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    (hc : Continuous W) (hw : ∀ z, (∫ b in (0:ℝ)..h, f (z+b)) ≤ W z) :
    h * (∫ t in cell n H q u, f t) ≤ ∫ t in expanded n H q u h, W t := by
  let l := (u:ℝ)/q-width n H q
  let r := (u:ℝ)/q+width n H q
  have h0 : 0 ≤ width n H q := by unfold width; positivity
  have lr : l≤r := by dsimp [l,r]; linarith
  have lr' : l-h≤r := by linarith
  have sub : cell n H q u ⊆ Set.Icc l r := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := abs_le.mp (show |t - (u:ℝ)/q| ≤ width n H q from ht.2)
    constructor <;> dsimp [l,r] <;> linarith
  have hI : IntegrableOn f (Set.Icc l r) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hW : IntegrableOn W (Set.Icc (l-h) r) := hc.continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ ≤ h * (∫ x in l..r, f x) := by
      rw [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (Filter.Eventually.of_forall hp)
        (Filter.Eventually.of_forall fun _ ht => sub ht)) hh
    _ ≤ _ := by
      apply (shift_box hf hp lr hh).trans
      rw [intervalIntegral.integral_of_le lr', ← integral_Icc_eq_integral_Ioc]
      by_cases hi : IntegrableOn (fun z => ∫ b in (0:ℝ)..h, f (z+b)) (Set.Icc (l-h) r)
      · exact integral_mono hi hW hw
      · rw [integral_undef hi]
        exact integral_nonneg fun x => (intervalIntegral.integral_nonneg hh
          (fun b _ => hp (x+b))).trans (hw x)

theorem local_sq {A X : Finset ℕ} {P M g : ℕ} {h : ℝ}
    (hg : 0<g) (hp : 0<P) (hd : ∀ a ∈ A, g ∣ a)
    (hx : ∀ p ∈ X, p≤P) (hw : ∀ a ∈ A, ∀ p ∈ X, a*(P-p) ≤ M)
    (hh : 0≤h) (hl : h ≤ 1/((g:ℝ)*P)) (c : ℕ → ℕ → ℂ) (n H q u : ℕ) :
    h * (∫ t in cell n H q u, ‖block A X c t‖^2) ≤
      ∑ j ∈ range (M+1), price M h j * (1/((g:ℝ)*P)) *
        ∑ a ∈ A, ∫ z in expanded n H q u h, traceSq X c P j a z := by
  let V := expanded n H q u h
  have i (j a : ℕ) : IntegrableOn (traceSq X c P j a) V :=
    (trace_cont _ _ _ _ _).continuousOn.integrableOn_compact isCompact_Icc
  have s (j : ℕ) : IntegrableOn (fun z => ∑ a ∈ A, traceSq X c P j a z) V :=
    integrable_finsetSum _ fun a _ => i j a
  refine (lift_cell hh n H q u (W:=fun z => ∑ j ∈ range (M+1), price M h j * (1/((g:ℝ)*P)) * ∑ a ∈ A, traceSq X c P j a z) (f:=fun t => ‖block A X c t‖^2) ((block_cont A X c).norm.pow 2)
    (fun t => sq_nonneg _) (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun a _ => trace_cont X c P j a)) (avg_shift hg hp hd hx hw hh hl c)).trans_eq ?_
  rw [integral_finsetSum _ fun j _ => (s j).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun a _ => i j a]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


def slice (A : Finset ℕ) (g q : ℕ) := A.filter fun a => a.gcd q = g
def groupLoss (A X : Finset ℕ) (g : ℕ) (c : ℕ → ℕ → ℂ) : ℝ :=
  ∑ a ∈ A, 6*(g:ℝ)/a * ∑ p ∈ X, ‖c p a‖^2

theorem sum_traces {A X : Finset ℕ} {P j n H Q B g : ℕ} {h : ℝ}
    (ht : tight n H Q B h) (hh : 0≤h)
    (hg : 0<g) (ha : ∀ a ∈ A, 0<a ∧ a≤B) (c : ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ∑ u ∈ numSet q, ∑ a ∈ slice A g q,
      ∫ z in expanded n H q u h, traceSq X c P j a z) ≤ groupLoss A X g c := by
  simp_rw [sum_comm (s:=numSet _) (t:=slice _ _ _), slice, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha' => ?_
  rw [← sum_filter]
  let v := maskC c P j a
  have hs (q : ℕ) (hq : q ∈ (Icc 1 Q).filter (fun q => a.gcd q = g)) := mem_filter.mp hq
  refine (expanded_mass ht hh (ha a ha').2 (ha a ha').1 hg hs (f:=fun t => ‖cube X v t‖^2)
    ((cube_cont X v).norm.pow 2) (fun t => sq_nonneg _) (cube_period X v)).trans ?_
  rw [cube_eval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun p _ => by unfold v maskC; split <;> simp

def cellSq (n H q : ℕ) (A X : Finset ℕ) (c : ℕ → ℕ → ℂ) :=
  cells n H q (fun t => ‖block A X c t‖^2)

theorem cellSq_nn (n H q : ℕ) (A X : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    0 ≤ cellSq n H q A X c := by
  unfold cellSq cells
  exact sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem group_box {A X : Finset ℕ} {P M n H Q B g : ℕ} {h : ℝ}
    (ht : tight n H Q B h) (hg : 0<g) (hp : 0<P) (hd : ∀ a ∈ A, g ∣ a)
    (ha : ∀ a ∈ A, 0<a ∧ a≤B)
    (hx : ∀ p ∈ X, p≤P) (hw : ∀ a ∈ A, ∀ p ∈ X, a*(P-p) ≤ M)
    (hh : 0≤h) (hl : h ≤ 1/((g:ℝ)*P)) (hs : h*M ≤ 1) (c : ℕ → ℕ → ℂ) :
    h * (∑ q ∈ Icc 1 Q, cellSq n H q (slice A g q) X c) ≤
      130 * (1/((g:ℝ)*P)) * groupLoss A X g c := by
  have hloss : 0 ≤ groupLoss A X g c := by unfold groupLoss; positivity
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ u ∈ numSet q, ∑ j ∈ range (M+1),
        price M h j * (1/((g:ℝ)*P)) * ∑ a ∈ slice A g q,
          ∫ z in expanded n H q u h, traceSq X c P j a z := by
      unfold cellSq cells
      rw [mul_sum]
      refine sum_le_sum fun q _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun u _ => local_sq hg hp (fun a hq => hd a (mem_filter.mp hq).1)
        hx (fun a hq => hw a (mem_filter.mp hq).1) hh hl c n H q u
    _ ≤ (∑ j ∈ range (M+1), price M h j) * (1/((g:ℝ)*P)) * groupLoss A X g c := by
      simp_rw [sum_comm (s:=numSet _) (t:=range (M+1))]
      rw [sum_comm, sum_mul, sum_mul]
      refine sum_le_sum fun j _ => ?_
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_traces ht hh hg ha c)
        (mul_nonneg (price_nn _ _ _) (by positivity))
    _ ≤ _ := by gcongr; exact price_sum hh hs

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


def reserve (U B K g : ℕ) := (Ioc U B).filter fun a => g ∣ a ∧ g*K ≤ a
def bill (K M : ℕ) (c : ℕ → ℕ → ℂ) (p a : ℕ) :=
  (1/(K:ℝ)+(M:ℝ)/((a:ℝ)*p))*‖c p a‖^2
theorem bill_nn (K M : ℕ) (c : ℕ → ℕ → ℂ) (p a : ℕ) : 0 ≤ bill K M c p a := by
  unfold bill; positivity

theorem group_total {X : Finset ℕ} {P M n U H Q B g K : ℕ}
    (ht : ∀ h : ℝ, 0≤h → h ≤ 1/(M:ℝ) → tight n H Q B h)
    (hg : 0<g) (hp : 0<P) (hm : 0<M) (hk : 0<K)
    (hx : ∀ p ∈ X, 0<p ∧ p≤P) (hw : ∀ a ∈ Ioc U B, ∀ p ∈ X, a*(P-p) ≤ M)
    (c : ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, cellSq n H q (slice (reserve U B K g) g q) X c) ≤
      780 * ∑ a ∈ reserve U B K g, ∑ p ∈ X, bill K M c p a := by
  let h := 1/((M:ℝ)+(g:ℝ)*P)
  have hp' : 0<h := by unfold h; positivity
  have he : h ≤ 1/(M:ℝ) := one_div_le_one_div_of_le (by positivity) (by simp; positivity)
  have hgp : h ≤ 1/((g:ℝ)*P) := one_div_le_one_div_of_le (by positivity) (by simp)
  have hM := (le_div_iff₀ (by positivity : (0:ℝ)<M)).mp he
  have b := group_box (A:=reserve U B K g) (ht h hp'.le he) hg hp
    (fun a ha => (mem_filter.mp ha).2.1)
    (fun a ha => by have := mem_Ioc.mp (mem_filter.mp ha).1; omega)
    (fun p hp => (hx p hp).2)
    (fun a ha => hw a (mem_filter.mp ha).1) hp'.le hgp hM c
  apply le_of_mul_le_mul_left _ hp'
  refine b.trans ?_
  unfold groupLoss
  rw [← mul_assoc h, mul_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hal,_,hka⟩ := mem_filter.mp ha
  have ha0 : 0<a := Nat.zero_lt_of_lt (mem_Ioc.mp hal).1
  have hga : (g:ℝ)/a ≤ 1/K :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using
      (show (g:ℝ)*K ≤ a by exact_mod_cast hka))
  rw [← mul_assoc, mul_sum, mul_sum]
  refine sum_le_sum fun p hp₀ => ?_
  obtain ⟨hp1,hpp⟩ := hx p hp₀
  have hm' : (M:ℝ)/((a:ℝ)*P) ≤ (M:ℝ)/((a:ℝ)*p) := by gcongr
  unfold bill
  rw [← mul_assoc (h*780)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ = h*780*((g:ℝ)/a+(M:ℝ)/((a:ℝ)*P)) := by
      unfold h; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hga hm') (by positivity)

def goodSet (U B K q : ℕ) := (Ioc U B).filter fun a => a.gcd q * K ≤ a

theorem good_by_gcd {q U B K : ℕ} (hq : 0<q) (X : Finset ℕ) (c : ℕ → ℕ → ℂ) (t : ℝ) :
    block (goodSet U B K q) X c t =
    ∑ g ∈ q.divisors, block (slice (reserve U B K g) g q) X c t := by
  have hh : ∀ a ∈ goodSet U B K q, a.gcd q ∈ q.divisors :=
    fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q,hq.ne'⟩
  unfold block pol
  rw [sum_comm (s:=q.divisors)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun g _ => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [slice,reserve,goodSet,mem_filter]
  by_cases he : a.gcd q = g
  · subst g; simp [Nat.gcd_dvd_left]
  · simp [he]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic


theorem coef_budget {n U B K M T : ℕ} (hn : 1 ≤ n)
    (ht : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T) :
    (∑ p ∈ Icc 1 n, ∑ a ∈ Ioc U B, bill K M (coef n U B) p a) ≤
      ((T:ℝ)*Real.log n)^2 * ((n:ℝ)/K*harm n + M*(harm n)^2) := by
  let C := ((T:ℝ)*Real.log n)^2
  have hc : 0 ≤ C := sq_nonneg _
  have hh := harm_pos n
  have hs (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
      (∑ a ∈ S, (a:ℝ)⁻¹) ≤ harm n := by
    have hsub : S ⊆ Icc 1 (n+1) := hS.trans (Icc_subset_Icc_right (Nat.le_succ n))
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simpa only [harm,Nat.cast_add,Nat.cast_one] using sum_inverse_Icc_le (n+1)
  calc
    _ ≤ ∑ p ∈ Icc 1 n, C * ((n:ℝ)/K + M*harm n) * (p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      let S := (Ioc U B).filter (fun a => a*p ≤ n)
      have hp1 : 0 < p := (mem_Icc.mp hp).1
      have hsub : S ⊆ Icc 1 (n/p) := by
        intro a ha
        obtain ⟨hm,hmul⟩ := mem_filter.mp ha
        exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hm).1,
          (Nat.le_div_iff_mul_le hp1).mpr hmul⟩
      have hcard : (S.card:ℝ) ≤ (n:ℝ)/p := by
        have hnat : S.card ≤ n/p := by simpa using card_le_card hsub
        exact (Nat.cast_le.mpr hnat).trans Nat.cast_div_le
      have hsum := hs S (hsub.trans (Icc_subset_Icc_right (Nat.div_le_self n p)))
      have hz : ∀ a ∈ Ioc U B, a ∉ S → bill K M (coef n U B) p a = 0 := by
        intro a ha hna
        have h : ¬ a*p ≤ n := fun h => hna (mem_filter.mpr ⟨ha,h⟩)
        simp [bill,coef,h]
      rw [← sum_subset (show S ⊆ Ioc U B from filter_subset _ _) hz]
      calc
        _ ≤ ∑ a ∈ S, C * (1/(K:ℝ) + ((M:ℝ)*(p:ℝ)⁻¹)*(a:ℝ)⁻¹) := by
          refine sum_le_sum fun a _ => ?_
          have hcp : ‖coef n U B p a‖^2 ≤ C := pow_le_pow_left₀ (norm_nonneg _) (coef_le hn ht) 2
          unfold bill
          refine (mul_le_mul_of_nonneg_left hcp (by positivity)).trans_eq ?_
          simp only [div_eq_mul_inv,mul_inv_rev]; ring
        _ = C * ((S.card:ℝ)*(1/(K:ℝ)) + ((M:ℝ)*(p:ℝ)⁻¹)*(∑ a ∈ S, (a:ℝ)⁻¹)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        _ ≤ C * (((n:ℝ)/p)*(1/(K:ℝ)) + ((M:ℝ)*(p:ℝ)⁻¹)*harm n) := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right hcard (by positivity))
            (mul_le_mul_of_nonneg_left hsum (by positivity))) hc
        _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = C * ((n:ℝ)/K + M*harm n) * (∑ p ∈ Icc 1 n, (p:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ C * ((n:ℝ)/K + M*harm n) * harm n :=
      mul_le_mul_of_nonneg_left (hs (Icc 1 n) (fun _ h => h)) (by positivity)
    _ = _ := by unfold C; ring

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


theorem sum_csq {ι : Type} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ i ∈ s, v i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖v i‖)

theorem cells_mono {f v : ℝ → ℝ} (n H q : ℕ) (hf : Continuous f) (hv : Continuous v)
    (h : ∀ t, f t ≤ v t) : cells n H q f ≤ cells n H q v := by
  unfold cells
  exact sum_le_sum fun u _ => integral_mono (cell_integrable _ _ _ _ hf)
    (cell_integrable _ _ _ _ hv) h

theorem cells_scale (n H q : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    cells n H q (fun t => a * f t) = a * cells n H q f := by
  unfold cells
  rw [mul_sum]
  exact sum_congr rfl fun u _ => integral_const_mul _ _

theorem cells_add {f v : ℝ → ℝ} (n H q : ℕ) (hf : Continuous f) (hv : Continuous v) :
    cells n H q (fun t => f t + v t) = cells n H q f + cells n H q v := by
  unfold cells
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => integral_add (cell_integrable _ _ _ _ hf)
    (cell_integrable _ _ _ _ hv)

theorem one_modulus {n U B K H q T Q : ℕ} (hq : q ∈ Icc 1 Q) (hT : q.divisors.card ≤ T)
    (X : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    cellSq n H q (goodSet U B K q) X c ≤
    (T:ℝ) * ∑ g ∈ Icc 1 Q, cellSq n H q (slice (reserve U B K g) g q) X c := by
  have hq1 := (mem_Icc.mp hq).1
  have sub : q.divisors ⊆ Icc 1 Q := fun g hg => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hg, (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hg)).trans
      (mem_Icc.mp hq).2⟩
  let E (g : ℕ) (t : ℝ) := ‖block (slice (reserve U B K g) g q) X c t‖^2
  have u (g : ℕ) : Continuous (E g) := (block_cont _ X c).norm.pow 2
  change cells n H q _ ≤ (T:ℝ) * ∑ g ∈ Icc 1 Q, cells n H q (E g)
  rw [← cells_sum (f:=E) n H q (fun g _ => u g), ← cells_scale]
  apply cells_mono _ _ _ ((block_cont _ X c).norm.pow 2) (continuous_const.mul (continuous_finsetSum _ fun g _ => u g))
  intro t
  simp only [Pi.pow_apply,Pi.mul_apply]
  rw [good_by_gcd hq1]
  refine (sum_csq _ _).trans ?_
  exact mul_le_mul (Nat.cast_le.mpr hT)
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem sum_reserves {U B K Q T : ℕ} (hT : ∀ m : ℕ, 0 < m → m ≤ B → m.divisors.card ≤ T)
    (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ g ∈ Icc 1 Q, ∑ a ∈ reserve U B K g, f a) ≤ (T:ℝ) * ∑ a ∈ Ioc U B, f a := by
  simp_rw [reserve, sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have a1 := Nat.zero_lt_of_lt (mem_Ioc.mp ha).1
  let S := (Icc 1 Q).filter (fun g => g ∣ a ∧ g*K ≤ a)
  have sub : S ⊆ a.divisors := fun g hg => Nat.mem_divisors.mpr ⟨(mem_filter.mp hg).2.1,a1.ne'⟩
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sub).trans (hT a a1 (mem_Ioc.mp ha).2))) (hf _)

theorem good_total {X : Finset ℕ} {P M n U H Q B K T : ℕ}
    (ht : ∀ h : ℝ, 0≤h → h ≤ 1/(M:ℝ) → tight n H Q B h)
    (hp : 0<P) (hm : 0<M) (hk : 0<K) (hQ : Q≤n) (hB : B≤n)
    (hT : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T)
    (hx : ∀ p ∈ X, 0<p ∧ p≤P) (hw : ∀ a ∈ Ioc U B, ∀ p ∈ X, a*(P-p) ≤ M)
    (c : ℕ → ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, cellSq n H q (goodSet U B K q) X c) ≤
      780*(T:ℝ)^2 * ∑ p ∈ X, ∑ a ∈ Ioc U B, bill K M c p a := by
  let F (a : ℕ) := ∑ p ∈ X, bill K M c p a
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (T:ℝ)*∑ g ∈ Icc 1 Q, cellSq n H q (slice (reserve U B K g) g q) X c :=
      sum_le_sum fun q hq => one_modulus hq (hT q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hQ)) X c
    _ ≤ (T:ℝ) * ∑ g ∈ Icc 1 Q, 780 * ∑ a ∈ reserve U B K g, F a := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun g hg =>
        group_total ht (mem_Icc.mp hg).1 hp hm hk hx hw c) (by positivity)
    _ ≤ (T:ℝ) * (780 * (T * ∑ a ∈ Ioc U B, F a)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_reserves (fun m h1 h2 => hT m h1 (h2.trans hB)) F
          (fun a => sum_nonneg fun p _ => bill_nn _ _ _ _ _)) (by positivity)) (by positivity)
    _ = _ := by unfold F; rw [sum_comm]; ring

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11


private lemma halfStep (x y : ℕ) (z : ℂ) :
    (if y < x then z else 0) =
    (if x = y+1 ∧ Nat.mod y 2 = 0 then z else 0) +
    (if y/2 < x/2 then z else 0) := by
  have yr : Nat.mod y 2 + 2*(y/2) = y := Nat.mod_add_div y 2
  have ys : Nat.mod y 2 < 2 := Nat.mod_lt y (by decide)
  by_cases h : y/2 < x/2
  · have h₁ : y < x := by omega
    have h₂ : ¬ (x = y+1 ∧ Nat.mod y 2 = 0) := by omega
    simp only [if_pos h₁, if_neg h₂, if_pos h, zero_add]
  · have he : y < x ↔ x = y+1 ∧ Nat.mod y 2 = 0 := by omega
    simp only [he, if_neg h, add_zero]

private lemma halfSteps (x y K : ℕ) (z : ℂ) :
    (if y < x then z else 0) =
      (∑ j ∈ range K, if x/2^j = y/2^j+1 ∧ Nat.mod (y/2^j) 2 = 0 then z else 0) +
      (if y/2^K < x/2^K then z else 0) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [ih, sum_range_succ, add_assoc]
    simp only [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [halfStep (x/2^k) (y/2^k) z]

theorem strict_steps {L x y : ℕ} (hx : x < L) (z : ℂ) :
    (if y < x then z else 0) =
      ∑ j ∈ range (Nat.log 2 L+1),
        if x/2^j = y/2^j+1 ∧ Nat.mod (y/2^j) 2 = 0 then z else 0 := by
  have hs : x < 2^(Nat.log 2 L+1) :=
    hx.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  rw [halfSteps x y (Nat.log 2 L+1) z, Nat.div_eq_of_lt hs,
      if_neg (Nat.not_lt_zero _), add_zero]

abbrev Key := ℕ × ℕ × ℕ
def keyF (L j p : ℕ) : Key := (p/L+1, ((Nat.mod p L))/2^j, 0)
def keyG (L j r : ℕ) : Key := (r/L, ((Nat.mod r L))/2^j+1, Nat.mod (((Nat.mod r L))/2^j) 2)
def keyD (L p : ℕ) : Key := (p/L,0,0)

theorem key_cond (L j p r : ℕ) :
    keyG L j r = keyF L j p ↔
      r/L = p/L+1 ∧ ((Nat.mod p L))/2^j = ((Nat.mod r L))/2^j+1 ∧ Nat.mod (((Nat.mod r L))/2^j) 2 = 0 := by
  simp only [keyG, keyF, Prod.mk.injEq]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,b.symm,c⟩

theorem adjacent_steps {L : ℕ} (hl : 0 < L) (p r : ℕ) (z : ℂ) :
    (if r/L = p/L+1 ∧ (Nat.mod r L) < (Nat.mod p L) then z else 0) =
      ∑ j ∈ range (Nat.log 2 L + 1),
        if keyG L j r = keyF L j p then z else 0 := by
  by_cases h : r/L = p/L+1
  · simp only [key_cond, h, true_and]
    exact strict_steps (y := (Nat.mod r L)) (Nat.mod_lt p hl) z
  · simp [key_cond,h]

def keys (S : Finset ℕ) (f g : ℕ → Key) := S.image f ∪ S.image g
def fiber (S : Finset ℕ) (f : ℕ → Key) (b : Key) := S.filter fun p => f p = b

theorem fiber_product (S : Finset ℕ) (f g : ℕ → Key) (u v : ℕ → ℂ) :
    (∑ p ∈ S, ∑ r ∈ S, if g r = f p then u p * v r else 0) =
    ∑ b ∈ keys S f g, (∑ p ∈ fiber S f b, u p) * (∑ r ∈ fiber S g b, v r) := by
  let F (p : ℕ) := ∑ r ∈ S, if g r = f p then u p * v r else 0
  have h : ∀ p ∈ S, f p ∈ keys S f g :=
    fun p hp => mem_union_left _ (mem_image_of_mem f hp)
  refine (sum_fiberwise_of_maps_to h F).symm.trans ?_
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  unfold F
  rw [(mem_filter.mp hp).2, mul_sum, fiber, sum_filter]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11


theorem lowBlocks {p r D L : ℕ} (hl : L=D+1) (hlt : p/L<r/L) :
    (|(p:ℤ)-r| ≤ (D:ℤ)) ↔ r/L=p/L+1 ∧ (Nat.mod r L)<(Nat.mod p L) := by
  have hl0 : 0<L := by omega
  have a : Nat.mod p L + L*(p/L) = p := Nat.mod_add_div p L
  have b : Nat.mod r L + L*(r/L) = r := Nat.mod_add_div r L
  have c : Nat.mod p L < L := Nat.mod_lt p hl0
  have d : Nat.mod r L < L := Nat.mod_lt r hl0
  rw [abs_le]
  by_cases h : r/L=p/L+1
  · have e : L*(r/L) = L*(p/L)+L := by rw [h,Nat.mul_succ]
    omega
  · have e := Nat.mul_le_mul_left L (show p/L+2 ≤ r/L by omega)
    rw [Nat.mul_add,Nat.mul_two] at e
    omega

theorem close_terms {D L : ℕ} (hl : L=D+1) (p r : ℕ) (z : ℂ) :
    (if |(p:ℤ)-r| ≤ (D:ℤ) then z else 0) =
    (if keyD L r = keyD L p then z else 0) +
    (if r/L = p/L+1 ∧ (Nat.mod r L) < (Nat.mod p L) then z else 0) +
    (if p/L = r/L+1 ∧ (Nat.mod p L) < (Nat.mod r L) then z else 0) := by
  have eq : keyD L r = keyD L p ↔ r/L = p/L := by simp [keyD]
  simp only [eq]
  rcases lt_trichotomy (p/L) (r/L) with h | h | h
  · have h' : ¬ (p/L = r/L+1 ∧ (Nat.mod p L) < (Nat.mod r L)) := by omega
    simp only [lowBlocks hl h,if_neg h.ne',if_neg h',zero_add,add_zero]
  · have hl0 : 0<L := by omega
    have a := Nat.mod_add_div p L
    have b := Nat.mod_add_div r L
    have c := Nat.mod_lt p hl0
    have d := Nat.mod_lt r hl0
    have k := congrArg (L*·) h
    have he : |(p:ℤ)-r| ≤ (D:ℤ) := by rw [abs_le]; omega
    simp [he,h]
  · have h' : ¬ (r/L = p/L+1 ∧ (Nat.mod r L) < (Nat.mod p L)) := by omega
    rw [abs_sub_comm]
    simp only [lowBlocks hl h, if_neg h.ne, if_neg h',zero_add]

def rect (S : Finset ℕ) (f g : ℕ → Key) (u : ℕ → ℂ) :=
  ∑ b ∈ keys S f g, (∑ p ∈ fiber S f b, u p) * (∑ r ∈ fiber S g b, u r)

theorem right_steps {L : ℕ} (hl : 0<L) (S : Finset ℕ) (u : ℕ → ℂ) :
    (∑ p ∈ S, ∑ r ∈ S, if r/L = p/L+1 ∧ (Nat.mod r L) < (Nat.mod p L) then u p*u r else 0) =
      ∑ j ∈ range (Nat.log 2 L+1), rect S (keyF L j) (keyG L j) u := by
  simp_rw [adjacent_steps hl, sum_comm (s:=S) (t:=range (Nat.log 2 L+1))]
  exact sum_congr rfl fun j _ => fiber_product S _ _ u u

theorem near_rects (n D : ℕ) (u : ℕ → ℂ) :
    (∑ z ∈ edges n D, u z.1 * u z.2) =
      rect (Icc 1 n) (keyD (D+1)) (keyD (D+1)) u +
      2 * ∑ j ∈ range (Nat.log 2 (D+1)+1), rect (Icc 1 n) (keyF (D+1) j) (keyG (D+1) j) u := by
  let L := D+1
  let S := Icc 1 n
  have he : (∑ p ∈ S, ∑ r ∈ S, if p/L = r/L+1 ∧ (Nat.mod p L) < (Nat.mod r L) then u p*u r else 0) =
      ∑ p ∈ S, ∑ r ∈ S, if r/L = p/L+1 ∧ (Nat.mod r L) < (Nat.mod p L) then u p*u r else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun p _ => by rw [mul_comm]
  rw [edges, closePairs,sum_filter,sum_product]
  simp only [close_terms (show L=D+1 from rfl),sum_add_distrib]
  rw [he, right_steps (show 0<L from Nat.succ_pos D),fiber_product, two_mul, add_assoc]
  rfl

def narrow (L : ℕ) (f : ℕ → Key) := ∀ p r, f p = f r → p/L=r/L
theorem narrowD (L : ℕ) : narrow L (keyD L) :=
  fun _ _ h => congrArg Prod.fst h
theorem narrowG (L j : ℕ) : narrow L (keyG L j) :=
  fun _ _ h => congrArg Prod.fst h
theorem narrowF (L j : ℕ) : narrow L (keyF L j) :=
  fun _ _ h => Nat.succ.inj (congrArg Prod.fst h)

theorem choose_endpoint {L : ℕ} (hL : 0<L) {f : ℕ → Key} (hf : narrow L f)
    (n : ℕ) (b : Key) :
    ∃ P : ℕ, 0<P ∧ ∀ p ∈ fiber (Icc 1 n) f b, 0<p ∧ p≤P ∧ P-p≤L := by
  by_cases h : (fiber (Icc 1 n) f b).Nonempty
  · obtain ⟨r,hr⟩ := h
    refine ⟨L*(r/L+1),by positivity,fun p hp => ?_⟩
    have e := hf p r ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
    have a := Nat.mod_add_div p L
    have c := Nat.mod_lt p hL
    rw [← e, Nat.mul_succ]
    exact ⟨(mem_Icc.mp (mem_filter.mp hp).1).1, by omega, by omega⟩
  · exact ⟨1,by decide,fun p hp => (h ⟨p,hp⟩).elim⟩

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


def wholeCost (n K M T : ℕ) : ℝ :=
  780*(T:ℝ)^2*(((T:ℝ)*Real.log n)^2 * ((n:ℝ)/K*harm n + M*(harm n)^2))

def axis (n U B K q : ℕ) (F : Finset ℕ) (f : ℕ → Key) (s : Finset Key) (t : ℝ) :=
  ∑ b ∈ s, ‖block (goodSet U B K q) (fiber F f b) (coef n U B) t‖^2

theorem axis_cont (n U B K q : ℕ) (F : Finset ℕ) (f : ℕ → Key) (s : Finset Key) :
    Continuous (axis n U B K q F f s) := by
    exact continuous_finsetSum _ fun b _ => (block_cont _ _ _).norm.pow 2

structure Frame (n B H Q L T : ℕ) : Prop where
  hn : 1≤n
  hb : 0<B
  bn : B≤n
  qn : Q≤n
  hl : 0<L
  divs : ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T
  fit : ∀ h : ℝ, 0≤h → h ≤ 1/((B*L:ℕ):ℝ) → tight n H Q B h

theorem axis_total {n U B K H Q L T : ℕ} {f : ℕ → Key} {s : Finset Key}
    (e : Frame n B H Q L T) (hk : 0<K) (hf : narrow L f) (hs : ∀ p ∈ Icc 1 n, f p ∈ s) :
    (∑ q ∈ Icc 1 Q, cells n H q (axis n U B K q (Icc 1 n) f s)) ≤
      wholeCost n K (B*L) T := by
  let R (p : ℕ) := ∑ a ∈ Ioc U B, bill K (B*L) (coef n U B) p a
  have hm : 0<B*L := Nat.mul_pos e.hb e.hl
  have eq (q : ℕ) : cells n H q (axis n U B K q (Icc 1 n) f s) =
      ∑ b ∈ s, cellSq n H q (goodSet U B K q) (fiber (Icc 1 n) f b) (coef n U B) := by
    unfold axis cellSq
    exact cells_sum n H q (fun b _ => (block_cont _ _ _).norm.pow 2)
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ b ∈ s, 780*(T:ℝ)^2 * ∑ p ∈ fiber (Icc 1 n) f b, R p := by
      refine sum_le_sum fun b _ => ?_
      obtain ⟨P,hp,hw⟩ := choose_endpoint e.hl hf n b
      exact good_total e.fit hp hm hk e.qn e.bn e.divs
        (fun p h => ⟨(hw p h).1,(hw p h).2.1⟩)
        (fun a ha p h => Nat.mul_le_mul (mem_Ioc.mp ha).2 (hw p h).2.2) (coef n U B)
    _ = 780*(T:ℝ)^2 * ∑ p ∈ Icc 1 n, R p := by
      rw [← mul_sum]
      exact congrArg (fun x : ℝ => 780*(T:ℝ)^2*x) (sum_fiberwise_of_maps_to hs R)
    _ ≤ _ := mul_le_mul_of_nonneg_left (coef_budget e.hn e.divs) (by positivity)

theorem good_one (U B q : ℕ) : goodSet U B 1 q = Ioc U B := by
  exact filter_true_of_mem fun a ha => by
    rw [mul_one]; exact Nat.gcd_le_left q (Nat.zero_lt_of_lt (mem_Ioc.mp ha).1)

theorem block_bad (U B K q : ℕ) (X : Finset ℕ) (c : ℕ → ℕ → ℂ) (t : ℝ) :
    block (badSet U B K q) X c t = block (goodSet U B 1 q) X c t -
      block (goodSet U B K q) X c t := by
  rw [good_one,eq_sub_iff_add_eq]
  unfold block pol badSet goodSet
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simpa only [not_lt] using sum_filter_add_sum_filter_not (Ioc U B)
    (fun a => a < a.gcd q * K) (fun a => c p a * mode ((a*p:ℕ):ℤ) t)

theorem weighted_prod {x y v : ℝ} (hv : 0<v) :
    x*y ≤ v*x^2 + v⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add,← mul_assoc v v⁻¹, mul_inv_cancel₀ hv.ne',one_mul]
  nlinarith only [sq_nonneg (v*x-y),sq_nonneg (v*x),sq_nonneg y]

theorem residual_prod (x y a b : ℂ) {v : ℝ} (hv : 1≤v) :
    ‖x*y - (x-a)*(y-b)‖ ≤ (2*v*‖a‖^2+v⁻¹*‖x‖^2) + (2*v*‖b‖^2+v⁻¹*‖y‖^2) := by
  have vp := zero_lt_one.trans_le hv
  rw [show x*y - (x-a)*(y-b) = a*y + b*x - a*b by ring]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  nlinarith only [weighted_prod (x:=‖a‖) (y:=‖y‖) vp,
    weighted_prod (x:=‖b‖) (y:=‖x‖) vp, sq_nonneg (‖a‖-‖b‖),
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right hv (sq_nonneg ‖b‖),
    sq_nonneg ‖a‖, sq_nonneg ‖b‖]

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


def score (n U B K q : ℕ) (v : ℝ) (f : ℕ → Key) (s : Finset Key) (t : ℝ) :=
  2*v*axis n U B K q (Icc 1 n) f s t + v⁻¹*axis n U B 1 q (Icc 1 n) f s t
def doubleScore (n U B K q : ℕ) (v : ℝ) (f g : ℕ → Key) (t : ℝ) :=
  score n U B K q v f (keys (Icc 1 n) f g) t +
  score n U B K q v g (keys (Icc 1 n) f g) t
def unitCost (n B K L T : ℕ) (v : ℝ) :=
  2*v*wholeCost n K (B*L) T + v⁻¹*wholeCost n 1 (B*L) T

theorem score_cont (n U B K q : ℕ) (v : ℝ) (f : ℕ → Key) (s : Finset Key) :
    Continuous (score n U B K q v f s) := by
    exact (continuous_const.mul (axis_cont n U B K q _ f s)).add (continuous_const.mul (axis_cont n U B 1 q _ f s))
theorem doubleScore_cont (n U B K q : ℕ) (v : ℝ) (f g : ℕ → Key) :
    Continuous (doubleScore n U B K q v f g) := by
    exact (score_cont _ _ _ _ _ _ _ _).add (score_cont _ _ _ _ _ _ _ _)

theorem score_bound {n U B K H Q L T : ℕ} {f : ℕ → Key} {s : Finset Key} {v : ℝ}
    (e : Frame n B H Q L T) (hk : 0<K) (hv : 1≤v) (hf : narrow L f)
    (hs : ∀ p ∈ Icc 1 n, f p ∈ s) :
    (∑ q ∈ Icc 1 Q, cells n H q (score n U B K q v f s)) ≤ unitCost n B K L T v := by
  have vp := zero_lt_one.trans_le hv
  have eq (q : ℕ) : cells n H q (score n U B K q v f s) =
      2*v*cells n H q (axis n U B K q (Icc 1 n) f s) +
      v⁻¹*cells n H q (axis n U B 1 q (Icc 1 n) f s) := by
    unfold score
    rw [cells_add (f:=fun t => 2*v*axis n U B K q (Icc 1 n) f s t) (v:=fun t => v⁻¹*axis n U B 1 q (Icc 1 n) f s t) n H q (continuous_const.mul (axis_cont _ _ _ _ _ _ _ _)) (continuous_const.mul (axis_cont _ _ _ _ _ _ _ _)),cells_scale,cells_scale]
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (axis_total e hk hf hs) (by positivity))
    (mul_le_mul_of_nonneg_left (axis_total e Nat.one_pos hf hs) (by positivity))

theorem double_bound {n U B K H Q L T : ℕ} {f g : ℕ → Key} {v : ℝ}
    (e : Frame n B H Q L T) (hk : 0<K) (hv : 1≤v) (hf : narrow L f) (hg : narrow L g) :
    (∑ q ∈ Icc 1 Q, cells n H q (doubleScore n U B K q v f g)) ≤ 2*unitCost n B K L T v := by
  have eq (q : ℕ) : cells n H q (doubleScore n U B K q v f g) =
      cells n H q (score n U B K q v f (keys (Icc 1 n) f g)) +
      cells n H q (score n U B K q v g (keys (Icc 1 n) f g)) :=
    cells_add _ _ _ (score_cont _ _ _ _ _ _ _ _) (score_cont _ _ _ _ _ _ _ _)
  simp_rw [eq]
  rw [sum_add_distrib,two_mul]
  exact add_le_add (score_bound e hk hv hf (fun p hp => mem_union_left _ (mem_image_of_mem f hp)))
    (score_bound e hk hv hg (fun p hp => mem_union_right _ (mem_image_of_mem g hp)))

def rectAt (n U B : ℕ) (A : Finset ℕ) (f g : ℕ → Key) (t : ℝ) :=
  rect (Icc 1 n) f g (fun p => pol A (coef n U B) p t)

theorem rect_loss {v : ℝ} (hv : 1≤v) (n U B K q : ℕ) (f g : ℕ → Key) (t : ℝ) :
    ‖rectAt n U B (Ioc U B) f g t - rectAt n U B (badSet U B K q) f g t‖ ≤
      doubleScore n U B K q v f g t := by
  let S := keys (Icc 1 n) f g
  let Z (A : Finset ℕ) (u : ℕ → Key) (b : Key) := block A (fiber (Icc 1 n) u b) (coef n U B) t
  have sep (u : ℕ → Key) (b : Key) : Z (badSet U B K q) u b =
      Z (Ioc U B) u b - Z (goodSet U B K q) u b := by
    unfold Z
    rw [block_bad,good_one]
  change ‖(∑ b ∈ S, Z (Ioc U B) f b * Z (Ioc U B) g b) -
    ∑ b ∈ S, Z (badSet U B K q) f b * Z (badSet U B K q) g b‖ ≤ _
  rw [← sum_sub_distrib]
  unfold doubleScore score axis
  simp only [mul_sum, ← sum_add_distrib,good_one]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [sep,sep]
  exact residual_prod _ _ _ _ hv

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4SineKernel
open DyadicMixedB4KernelVariation DyadicMixedB4GcdHarmonic
open DyadicMixedB4ArcGeometry DyadicMixedB4NearKernelFourier


def totalScore (n U B D K q : ℕ) (v : ℝ) (t : ℝ) :=
  doubleScore n U B K q v (keyD (D+1)) (keyD (D+1)) t +
    2 * ∑ j ∈ range (Nat.log 2 (D+1)+1),
      doubleScore n U B K q v (keyF (D+1) j) (keyG (D+1) j) t

theorem totalScore_cont (n U B D K q : ℕ) (v : ℝ) :
    Continuous (totalScore n U B D K q v) := by
    unfold totalScore
    exact (doubleScore_cont n U B K q v (keyD (D+1)) (keyD (D+1))).add (continuous_const.mul (continuous_finsetSum (range (Nat.log 2 (D+1)+1)) fun j _ => doubleScore_cont n U B K q v (keyF (D+1) j) (keyG (D+1) j)))

theorem cross_loss {v : ℝ} (hv : 1≤v) (n U B D K q : ℕ) (t : ℝ) :
    ‖cross n D (pol (Ioc U B) (coef n U B)) t -
      cross n D (pol (badSet U B K q) (coef n U B)) t‖ ≤ totalScore n U B D K q v t := by
  have hmode : ‖mode (-(n:ℤ)) t‖ = 1 := by
    unfold mode frequency; rw [Complex.norm_exp]; simp
  let d := keyD (D+1)
  let J := range (Nat.log 2 (D+1)+1)
  let u (A : Finset ℕ) := rectAt n U B A d d t
  let r (A : Finset ℕ) (j : ℕ) := rectAt n U B A (keyF (D+1) j) (keyG (D+1) j) t
  let A := Ioc U B
  let Z := badSet U B K q
  unfold cross
  rw [← sub_mul, norm_mul, hmode,mul_one,
    near_rects n D (fun p => pol A (coef n U B) p t),
    near_rects n D (fun p => pol Z (coef n U B) p t)]
  change ‖(u A + 2*∑ j ∈ J, r A j) - (u Z + 2*∑ j ∈ J, r Z j)‖ ≤ _
  rw [add_sub_add_comm,← mul_sub,← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add (rect_loss hv n U B K q d d t) ?_)
  rw [norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun j _ => rect_loss hv n U B K q _ _ t)) (by norm_num)

theorem norm_cells (n H q : ℕ) (f : ℝ → ℂ) :
    ‖cells n H q f‖ ≤ cells n H q (fun t => ‖f t‖) := by
  unfold cells
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_integral_le_integral_norm _)

theorem one_remnant {v : ℝ} (hv : 1≤v) (n U B D H K q : ℕ) :
    ‖remnant n U B D H K q‖ ≤ cells n H q (totalScore n U B D K q v) := by
  apply (norm_cells _ _ _ _).trans
  refine cells_mono _ _ _ (Continuous.norm (Continuous.sub ?_ ?_)) (totalScore_cont _ _ _ _ _ _ _)
    (cross_loss hv n U B D K q)
  · exact cross_cont _ _ (fun p => pol_cont _ _ p)
  · exact cross_cont _ _ (fun p => pol_cont _ _ p)

def remCost (n B K D T : ℕ) (v : ℝ) :=
  (1+2*((Nat.log 2 (D+1):ℝ)+1)) * (2 * unitCost n B K (D+1) T v)

theorem rem_bound {n U B D K H Q T : ℕ} {v : ℝ}
    (e : Frame n B H Q (D+1) T) (hk : 0<K) (hv : 1≤v) :
    (∑ q ∈ Icc 1 Q, ‖remnant n U B D H K q‖) ≤ remCost n B K D T v := by
  let J := range (Nat.log 2 (D+1)+1)
  let d := keyD (D+1)
  let f (q j : ℕ) := doubleScore n U B K q v (keyF (D+1) j) (keyG (D+1) j)
  have hc (q j : ℕ) : Continuous (f q j) := doubleScore_cont _ _ _ _ _ _ _ _
  have eq (q : ℕ) : cells n H q (totalScore n U B D K q v) =
      cells n H q (doubleScore n U B K q v d d) +
        2 * ∑ j ∈ J, cells n H q (f q j) := by
    unfold totalScore
    rw [cells_add (v:=fun t => 2*∑ j ∈ J, f q j t) n H q (doubleScore_cont n U B K q v d d) (continuous_const.mul (continuous_finsetSum J fun j _ => hc q j)),cells_scale,
      cells_sum (f:=f q) n H q (fun j _ => hc q j)]
  refine (sum_le_sum fun q _ => one_remnant hv n U B D H K q).trans ?_
  simp_rw [eq]
  rw [sum_add_distrib, ← mul_sum,sum_comm (t:=J)]
  let C := 2 * unitCost n B K (D+1) T v
  calc
    _ ≤ C + 2 * ∑ _ ∈ J, C := by
      exact add_le_add (double_bound e hk hv (narrowD _) (narrowD _))
        (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          double_bound e hk hv (narrowF _ j) (narrowG _ j)) (by norm_num))
    _ = _ := by
      unfold J C remCost
      rw [sum_const,nsmul_eq_mul,card_range]
      push_cast; ring

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

open Filter Topology

theorem tight_from_two {n H Q B D : ℕ} (hn : 0<n) (hB : 0<B)
    (hc : 4*B*H*Q<n) (hd : 4*(Q:ℝ)^2 ≤ (D:ℝ)+1)
    {h : ℝ} (hh : h ≤ 1 / ((B:ℝ)*((D:ℝ)+1))) : tight n H Q B h := by
  intro q hq r hr
  obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
  obtain ⟨hr0,hrQ⟩ := mem_Icc.mp hr
  have qp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have bp : (0:ℝ)<B := by exact_mod_cast hB
  have hw := width_bound (H:=2*B*H) hn hq0 hr0 hqQ hrQ
    (by rw [show 2*(2*B*H)*Q = 4*B*H*Q by ring]; exact hc)
  have hw' : 2*(B:ℝ)*(width n H q + width n H r) < 1/((q:ℝ)*r) := by
    refine lt_of_eq_of_lt ?_ hw
    unfold width; push_cast; ring
  have hqr : (q:ℝ)*r ≤ (Q:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hqQ hrQ
  have hs : 4*(B:ℝ)*h ≤ 1/((q:ℝ)*r) := calc
    _ ≤ 4*(B:ℝ)*(1/((B:ℝ)*((D:ℝ)+1))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 4/((D:ℝ)+1) := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hqr,hd])
  linarith only [hw',hs]

set_option maxRecDepth 4096 in
theorem eventual_geometry : ∀ᶠ n : ℕ in atTop,
    0 < cutoffB n ∧ cutoffB n ≤ n ∧ 2*arcHeight n*cutoffB n < n ∧
    2*arcHeight n*cutoffL n ≤ n ∧ 0<cutoffL n ∧ cutoffL n ≤ n ∧
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / ((cutoffL n:ℝ)*((dp n:ℝ)+1)) →
      tight n (arcHeight n) (cutoffB n) (cutoffL n) h := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/96:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/96)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2, grow.eventually_ge_atTop 8192] with n hn big
  let X := (n:ℝ)^(1/96:ℝ)
  let B := cutoffL n
  let Q := cutoffB n
  let H := arcHeight n
  change (8192:ℝ) ≤ X at big
  have h1 : 1 ≤ n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hx : 1 ≤ X := by linarith only [big]
  have hx0 := zero_lt_one.trans_le hx
  have powX (k : ℕ) : X^k = (n:ℝ)^((k:ℝ)/96) := by
    unfold X; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have b1 : 1 ≤ B := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/4))
  have q1 : 1 ≤ Q := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/3))
  have qn : Q ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ) ≤ 1 by norm_num)
  have ub : (B:ℝ) ≤ X^24 := by
    rw [powX, show ((24:ℕ):ℝ)/96 = (1/4:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have uq : (Q:ℝ) ≤ X^32 := by
    rw [powX, show ((32:ℕ):ℝ)/96 = (1/3:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have ld : X^69 ≤ (dp n:ℝ)+1 := by
    rw [powX, show ((69:ℕ):ℝ)/96 = (23/32:ℝ) by norm_num]
    exact (Nat.lt_floor_add_one _).le
  have logN : (Nat.log 2 (n+2):ℝ) ≤ 384*X := by
    have hlog := B13BilateralVaughanReductionProof.DyadicMixedB4Scale.log2_le_four_log n hn
    have hu : Real.log n ≤ X / (1/96:ℝ) :=
      Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : (0:ℝ) < 1/96)
    linarith only [hlog,hu]
  have uh : (H:ℝ) ≤ X^36 := by
    unfold H arcHeight
    push_cast
    change 256 * (Q:ℝ) * (Nat.log 2 (n+2):ℝ)^2 ≤ X^36
    calc
      _ ≤ 256 * X^32 * (384*X)^2 := by gcongr
      _ = 37748736 * X^34 := by ring
      _ ≤ X^2 * X^34 := mul_le_mul_of_nonneg_right
        ((by norm_num : (37748736:ℝ) ≤ 8192^2).trans (pow_le_pow_left₀ (by norm_num) big 2))
        (by positivity)
      _ = _ := by ring
  have h4 : (4:ℝ)<X^4 := (show (4:ℝ)<X by linarith only [big]).trans_le
    (by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ (4:ℕ)))
  have sep : 4*B*H*Q < n := by
    suffices he : (4:ℝ)*B*H*Q < (n:ℝ) by exact_mod_cast he
    calc
      _ ≤ 4 * X^24 * X^36 * X^32 := by gcongr
      _ = 4 * X^92 := by ring
      _ < X^4 * X^92 := mul_lt_mul_of_pos_right h4 (pow_pos hx0 92)
      _ = X^96 := by ring
      _ = _ := by rw [powX]; norm_num
  have d4 : 4*(Q:ℝ)^2 ≤ (dp n:ℝ)+1 := calc
    _ ≤ 4*(X^32)^2 := by gcongr
    _ = 4 * X^64 := by ring
    _ ≤ X^4 * X^64 := mul_le_mul_of_nonneg_right h4.le (by positivity)
    _ = X^68 := by ring
    _ ≤ X^69 := pow_le_pow_right₀ hx (by decide)
    _ ≤ _ := ld
  have geo : 2*H*Q < n := lt_of_le_of_lt
    (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right H (show 2 ≤ 4*B by omega))) sep
  have sm : 2*H*B ≤ n := calc
    _ = 2*B*H := by ring
    _ ≤ 4*B*H := Nat.mul_le_mul_right H (by omega)
    _ ≤ 4*B*H*Q := Nat.le_mul_of_pos_right _ q1
    _ ≤ n := sep.le
  exact ⟨q1,qn,geo,sm,b1,firstBand_le n h1,
    fun _ _ hh => tight_from_two h1 b1 sep d4 hh⟩

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

set_option maxRecDepth 4096 in
theorem cheap_bad {n U D Q K T : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (hn : 1 ≤ n)
    (hu : x^1536 ≤ (U:ℝ)+1) (hd : (D:ℝ) ≤ x^17664) (hq : (Q:ℝ) ≤ x^8192)
    (hk : (K:ℝ) ≤ 2*x^64) (ht : (T:ℝ) ≤ x^2)
    (hl : Real.log n ≤ x^2) (ha : harm n ≤ x^3) :
    badBudget n U D Q K T ≤ 48*x^24575 := by
  have xp := zero_lt_one.trans_le hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ln := Real.log_nonneg hn'
  have ah := harm_pos n
  have hf : 2*(D:ℝ)/((U:ℝ)+1)+1 ≤ 3*x^16128 := by
    have q : 2*(D:ℝ)/((U:ℝ)+1) ≤ 2*x^16128 := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ 2*x^17664 := by gcongr
        _ = 2*x^16128*x^1536 := by ring
        _ ≤ _ := by gcongr
    linarith only [q,one_le_pow₀ hx (n:=16128)]
  calc
    _ ≤ (x^2*(2*x^64))^2*(x^2*x^2)^2*x^2*(4*x^3*(3*x^16128))*(x^2*x^8192) := by
      unfold badBudget; gcongr
    _ = 48*x^24467 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : (24467:ℕ) ≤ 24575)) (by norm_num)

set_option maxRecDepth 4096 in
theorem cheap_whole {n B D K T k : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (hn : 1 ≤ n) (hnk : (n:ℝ)/K ≤ x^k) (hk : 24512 ≤ k)
    (hm : ((B*(D+1):ℕ):ℝ) ≤ 2*x^23808) (ht : (T:ℝ) ≤ x^2)
    (hl : Real.log n ≤ x^2) (ha : harm n ≤ x^3) :
    wholeCost n K (B*(D+1)) T ≤ 2340*x^(k+15) := by
  have xp := zero_lt_one.trans_le hx
  have ln := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ah := harm_pos n
  have htail : 2*x^23808*(x^3)^2 ≤ 2*(x^k*x^3) := calc
    _ = 2*(x^23811*x^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (show 23811≤k by omega)) (by positivity))
      (by norm_num)
  calc
    _ ≤ 780*(x^2)^2*((x^2*x^2)^2 * (x^k*x^3 + (2*x^23808)*(x^3)^2)) := by
      unfold wholeCost; gcongr
    _ ≤ 780*(x^2)^2*((x^2*x^2)^2 * (x^k*x^3 + 2*(x^k*x^3))) := by gcongr
    _ = _ := by rw [pow_add]; ring

set_option maxRecDepth 4096 in
theorem cheap_rem {n B D K T : ℕ} {x : ℝ}
    (hx : 1 ≤ x) (hn : 1 ≤ n) (he : (n:ℝ) = x^24576)
    (hk : x^64 ≤ (K:ℝ)) (hm : ((B*(D+1):ℕ):ℝ) ≤ 2*x^23808) (ht : (T:ℝ) ≤ x^2)
    (hl : Real.log n ≤ x^2) (ha : harm n ≤ x^3) (hj : (Nat.log 2 (D+1):ℝ) ≤ x^3) :
    remCost n B K D T (x^32) ≤ 70200*x^24575 := by
  have xp := zero_lt_one.trans_le hx
  have hp : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hk
  have hnk : (n:ℝ)/K ≤ x^24512 := by
    rw [div_le_iff₀ hp, he]
    calc
      _ = x^24512*x^64 := by ring
      _ ≤ _ := by gcongr
  have small := cheap_whole hx hn hnk le_rfl hm ht hl ha
  have big := cheap_whole (K:=1) (k:=24576) hx hn (by simpa using he.le) (by decide) hm ht hl ha
  have v : unitCost n B K (D+1) T (x^32) ≤ 7020*x^24559 := by
    have b : (x^32)⁻¹*wholeCost n 1 (B*(D+1)) T ≤ 2340*x^24559 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact big.trans_eq (by ring)
    unfold unitCost
    exact (add_le_add (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*x^32)) b).trans_eq
      (by ring)
  have c : 1+2*((Nat.log 2 (D+1):ℝ)+1) ≤ 5*x^3 := by
    linarith only [hj,one_le_pow₀ hx (n:=3)]
  unfold remCost
  calc
    _ ≤ (1+2*((Nat.log 2 (D+1):ℝ)+1))*(2*(7020*x^24559)) := by gcongr
    _ ≤ 5*x^3*(2*(7020*x^24559)) := by gcongr
    _ = 70200*x^24562 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num)

end NearB11
end
end

section
open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
noncomputable section
namespace NearB11

open Filter Topology

set_option maxRecDepth 4096 in
theorem divisor_budget :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℕ, (T:ℝ) ≤ ((n:ℝ)^(1/24576:ℝ))^2 ∧
      ∀ m : ℕ, 0 < m → m ≤ n → m.divisors.card ≤ T := by
  obtain ⟨K, hK, hτ⟩ := divisorPower 24576 (by decide)
  let d : ℝ := 1/24576
  have hd : 0 < d := by norm_num [d]
  have hk : 0 < K := zero_lt_one.trans_le hK
  let V := K^d
  have hv : 0 < V := Real.rpow_pos_of_pos hk _
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop V] with n hn
  let X := (n:ℝ)^d
  change V ≤ X at hn
  have xp := hv.trans_le hn
  refine ⟨⌊V*X⌋₊, (Nat.floor_le (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hn xp.le).trans_eq (sq X).symm), ?_⟩
  intro m hm hlim
  have h := (hτ m hm).trans (mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ n by exact_mod_cast hlim) hk.le)
  have hp := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 24576) h hd.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    Real.mul_rpow hk.le (Nat.cast_nonneg _),
    show ((24576:ℕ):ℝ)*d = 1 by norm_num [d], Real.rpow_one] at hp
  exact Nat.le_floor hp

set_option maxRecDepth 4096 in
theorem log_budgets {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : 100000 ≤ x)
    (he : x=(n:ℝ)^(1/24576:ℝ)) :
    Real.log n ≤ x^2 ∧ harm n ≤ x^3 ∧ (Nat.log 2 (dp n+1):ℝ) ≤ x^3 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have xp : 0<x := by linarith
  have xx : 1≤x := by linarith
  have h0 := Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ)<1/24576)
  rw [← he] at h0
  have ll : 4*Real.log n ≤ x^2 := by nlinarith only [h0,mul_le_mul_of_nonneg_right hx xp.le,hx]
  have l3 : 4*x^2 ≤ x^3 := by
    have h4 : 4≤x := by linarith
    simpa only [pow_succ x 2,mul_comm] using mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
  have hd : dp n ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
      (show (23/32:ℝ) ≤ 1 by norm_num)
  refine ⟨by linarith only [ll,sq_nonneg x], ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ n*2 by linarith)
    rw [Real.log_mul hn0.ne' (by norm_num)] at hlog
    unfold harm
    linarith only [ll,l3,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),one_le_pow₀ xx (n:=2)]
  · have b := B13BilateralVaughanReductionProof.DyadicMixedB4Scale.log2_le_four_log n hn
    have le : Nat.log 2 (dp n+1) ≤ Nat.log 2 (n+2) := Nat.log_mono_right (by omega)
    exact (Nat.cast_le.mpr le).trans (b.trans (ll.trans (pow_le_pow_right₀ xx (by decide))))

set_option maxRecDepth 4096 in
theorem wide_saving :
    ∀ᶠ n : ℕ in atTop, ‖widePart n‖ ≤ 70248*((n:ℝ)^(1/24576:ℝ))^24575 := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/24576:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24576)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2, grow.eventually_ge_atTop 100000, eventual_geometry,
    divisor_budget] with n hn hx geo env
  obtain ⟨hq,qn,hsep,hsmall,hb,bn,fit⟩ := geo
  obtain ⟨T,tu,ht⟩ := env
  let x := (n:ℝ)^(1/24576:ℝ)
  change (100000:ℝ) ≤ x at hx
  have h1 : 1≤n := by omega
  have hx1 : 1≤x := by linarith only [hx]
  have hx2 : 2≤x := by linarith only [hx]
  have xp := zero_lt_one.trans_le hx1
  have px (k : ℕ) : x^k = (n:ℝ)^((k:ℝ)/24576) := by
    unfold x; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have he : (n:ℝ)=x^24576 := by rw [px]; norm_num
  have hb' : (cutoffL n:ℝ) ≤ x^6144 := by
    rw [px,show ((6144:ℕ):ℝ)/24576 = (1/4:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have hd : (dp n:ℝ) ≤ x^17664 := by
    rw [px,show ((17664:ℕ):ℝ)/24576 = (23/32:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have hq' : (cutoffB n:ℝ) ≤ x^8192 := by
    rw [px,show ((8192:ℕ):ℝ)/24576 = (1/3:ℝ) by norm_num]
    exact Nat.floor_le (by positivity)
  have hu : x^1536 ≤ (cutoffU n:ℝ)+1 := by
    rw [px,show ((1536:ℕ):ℝ)/24576 = (1/16:ℝ) by norm_num]
    exact (Nat.lt_floor_add_one _).le
  let K := ⌊x^64⌋₊+1
  have hp : 0<K := Nat.succ_pos _
  have hkl : x^64 ≤ (K:ℝ) := by
    unfold K; push_cast; exact (Nat.lt_floor_add_one _).le
  have hku : (K:ℝ) ≤ 2*x^64 := by
    unfold K; push_cast
    linarith only [Nat.floor_le (pow_nonneg xp.le 64),one_le_pow₀ hx1 (n:=64)]
  have hk : K ≤ cutoffU n := by
    apply Nat.le_floor
    calc
      (K:ℝ) ≤ 2*x^64 := hku
      _ ≤ x*x^64 := mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ = x^65 := by ring
      _ ≤ x^1536 := pow_le_pow_right₀ hx1 (by decide)
      _ = _ := by rw [px]; norm_num
  have hm : ((cutoffL n*(dp n+1):ℕ):ℝ) ≤ 2*x^23808 := by
    push_cast
    have hh : (dp n:ℝ)+1 ≤ 2*x^17664 := by linarith only [hd,one_le_pow₀ hx1 (n:=17664)]
    exact (mul_le_mul hb' hh (by positivity) (by positivity)).trans_eq (by ring)
  have hf : Frame n (cutoffL n) (arcHeight n) (cutoffB n) (dp n+1) T := by
    refine ⟨h1,hb,bn,qn,Nat.succ_pos _,ht,fun h hh h0 => fit h hh ?_⟩
    push_cast at h0; exact h0
  obtain ⟨hl,ha,hj⟩ := log_budgets hn hx (show x=(n:ℝ)^(1/24576:ℝ) from rfl)
  unfold widePart deep
  rw [compl_compl]
  refine (wide_estimate (D:=dp n) h1 hq qn hsep hk hsmall ht).trans ?_
  have hR := (rem_bound (U:=cutoffU n) hf hp (one_le_pow₀ hx1 (n:=32))).trans
    (cheap_rem hx1 h1 he hkl hm tu hl ha hj)
  exact (add_le_add hR (cheap_bad hx1 h1 hu hd hq' hku tu hl ha)).trans_eq (by ring)

theorem wide_little :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n → ‖widePart n‖ ≤ ε*n := by
  intro ε hε
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/24576:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24576)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [wide_saving,grow.eventually_ge_atTop (70248/ε)] with n hn hx
  intro _
  apply hn.trans
  let x := (n:ℝ)^(1/24576:ℝ)
  have hp := (div_le_iff₀ hε).mp hx
  have he : x^24576 = (n:ℝ) := by
    unfold x; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have xx : 0 ≤ x := by unfold x; positivity
  calc
    _ ≤ (x*ε)*x^24575 := mul_le_mul_of_nonneg_right hp (pow_nonneg xx _)
    _ = ε*x^24576 := by ring
    _ = _ := by rw [he]

end NearB11
end
end

open Finset MeasureTheory

theorem Conjectures.Goldbach.B11DeepNearCofactors : (by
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
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => Int.natAbs (((r.1 / r.2.1 : ℕ) : ℤ) - ((t.1 / t.2.1 : ℕ) : ℤ)) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (U n) (B₁ n), ∑ t ∈ A n (U n) (B₁ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  exact NearB11.finish NearB11.wide_little
