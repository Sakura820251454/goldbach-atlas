import Conjectures.Goldbach.Type2MovingDiagonalMoment

-- The large sieve estimate and the original power bookkeeping are due to the authors of
-- Type2MovingDiagonalMoment. Here each logarithm uses an exponent of 1/192.
open Finset
open private GoldbachTransitionSquare.rowBudget GoldbachTransitionSquare.log2_le_four_log from Conjectures.Goldbach.Type2MovingDiagonalMoment
namespace BluePrimeFactorCap
open GoldbachTransitionSquare
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem narrow_log_power : ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ t ∈ Set.Icc (0:ℝ) 1 ∩ deep n,
    ‖fourierSum n (core n (cutoffU n) (cutoffL n) (cutoffB n)) t‖^2 ≤ K*(n:ℝ)^(15/8:ℝ) := by
  let K := (773:ℝ)*770^2*(6+6*(1+8*Real.pi))*4*192^2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn t ht
  let B := cutoffB n
  let U := cutoffU n
  let L := cutoffL n
  let H := arcHeight n
  let P := n/(L+1)+1
  let k := Nat.log 2 P+1
  let N := 2^k
  let X := (n:ℝ)^(1/192:ℝ)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have n0 : 0<(n:ℝ) := zero_lt_one.trans_le h1
  have hX : 1 ≤ X := Real.one_le_rpow h1 (by norm_num)
  have x0 : 0<X := zero_lt_one.trans_le hX
  have xp (a : ℕ) : X^a = (n:ℝ)^((a:ℝ)/192) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul n0.le]
    congr 1
    ring
  have xm {a b : ℕ} (h : a≤b) : X^a ≤ X^b := pow_le_pow_right₀ hX h
  have x192 : X^192 = n := by rw [xp]; norm_num
  have x64 : X^64 = (n:ℝ)^(1/3:ℝ) := by rw [xp]; norm_num
  have x48 : X^48 = (n:ℝ)^(1/4:ℝ) := by rw [xp]; norm_num
  have x12 : X^12 = (n:ℝ)^(1/16:ℝ) := by rw [xp]; norm_num
  have hB : (B:ℝ) ≤ X^64 := by rw [x64]; exact Nat.floor_le (by positivity)
  have hU : (U:ℝ) ≤ X^12 := by rw [x12]; exact Nat.floor_le (by positivity)
  have b1 : 1 ≤ B := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h1 (by norm_num))
  have u1 : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h1 (by norm_num))
  have l1 : 1 ≤ L := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h1 (by norm_num))
  have hlog := Real.log_nonneg h1
  have lg : Real.log n ≤ 192*X := (Real.log_le_rpow_div (x:=(n:ℝ)) n0.le (by norm_num : (0:ℝ)<1/192)).trans_eq (by dsimp [X]; ring)
  have logU := Real.log_le_log (by exact_mod_cast (show 0<U by omega)) (hU.trans ((xm (by decide : 12≤192)).trans x192.le))
  have lg0 : 0≤Real.log (U:ℝ) := Real.log_nonneg (by exact_mod_cast u1)
  have bud : GoldbachTransitionSquare.rowBudget B U ≤ 773*X^65 := by
    have m := mul_le_mul hB (show 1+Real.log (U:ℝ) ≤ 193*X by linarith) (by linarith) (by positivity)
    have u := pow_le_pow_left₀ (Nat.cast_nonneg U) hU 2
    unfold GoldbachTransitionSquare.rowBudget
    nlinarith [xm (by decide : 24≤65)]
  have HB : B ≤ H := by
    have ll := Nat.log_pos (by decide : 1<2) (by omega : 2≤n+2)
    change B ≤ 256*B*(Nat.log 2 (n+2))^2
    exact (show B≤256*B by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hH : 0<H := (show 0<B from b1).trans_le HB
  have hH' : (0:ℝ)<H := by exact_mod_cast hH
  have lb : X^64 ≤ 2*(H:ℝ) := by
    have hf : X^64 < (B:ℝ)+1 := by rw [x64]; exact Nat.lt_floor_add_one _
    have e : (B:ℝ) ≤ H := by exact_mod_cast HB
    have b' : (1:ℝ) ≤ B := by exact_mod_cast b1
    linarith
  have nH : (n:ℝ)/H ≤ 2*X^128 := by
    rw [div_le_iff₀ hH',←x192]
    have h := mul_le_mul_of_nonneg_left lb (show 0≤X^128 by positivity)
    nlinarith only [h]
  have p1 : 1 ≤ P := Nat.succ_le_succ (Nat.zero_le _)
  have qbound : ((n/(L+1):ℕ):ℝ) ≤ X^144 := by
    have lf : X^48 ≤ ((L+1:ℕ):ℝ) := by rw [x48,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
    have d := Nat.div_mul_le_self n (L+1)
    have d' : ((n/(L+1):ℕ):ℝ)*((L+1:ℕ):ℝ) ≤ n := by exact_mod_cast d
    have m := (mul_le_mul_of_nonneg_left lf (Nat.cast_nonneg (n/(L+1)))).trans d'
    have m' : ((n/(L+1):ℕ):ℝ)*X^48 ≤ X^144*X^48 := by
      rw [←x192] at m
      convert m using 1 <;> ring
    exact le_of_mul_le_mul_right m' (by positivity)
  have hPN : P ≤ N := (Nat.lt_pow_succ_log_self (by decide : 1<2) P).le
  have hNp : N ≤ 2*P := by
    dsimp [N,k]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have nb : (N:ℝ) ≤ 4*X^144 := by
    have e : (N:ℝ) ≤ 2*((n/(L+1):ℕ):ℝ)+2 := by
      have h : (N:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast hNp
      dsimp [P] at h; push_cast at h; linarith
    linarith [one_le_pow₀ hX (n:=144)]
  have kp : (k:ℝ)+1 ≤ 770*X := by
    have pm : P ≤ n+2 := by dsimp [P]; have := Nat.div_le_self n (L+1); omega
    have a : (Nat.log 2 P:ℝ) ≤ Nat.log 2 (n+2) := by exact_mod_cast Nat.log_mono_right pm
    dsimp [k]; push_cast
    linarith [GoldbachTransitionSquare.log2_le_four_log n hn]
  have rad : 3/(min 1 ((H:ℝ)/n)) ≤ 6*X^128 := by
    rcases le_total 1 ((H:ℝ)/n) with ha | ha
    · rw [min_eq_left ha,div_one]; linarith [one_le_pow₀ hX (n:=128)]
    · rw [min_eq_right ha,div_div_eq_mul_div]
      calc
        _ = 3*((n:ℝ)/H) := by ring
        _ ≤ _ := by linarith
  have fac : 3/(min 1 ((H:ℝ)/n))+6*(1+2*Real.pi*(N:ℝ)) ≤ (6+6*(1+8*Real.pi))*X^144 := by
    have m := mul_le_mul_of_nonneg_left nb (show 0 ≤ 2*Real.pi by positivity)
    nlinarith [xm (by decide : 128≤144),one_le_pow₀ hX (n:=144)]
  have base := core_deep_pointwise n U L B H k (by omega) l1 hH hPN ht.1 ht.2
  change _ ≤ GoldbachTransitionSquare.rowBudget B U * (((k:ℝ)+1)^2 * (3/(min 1 ((H:ℝ)/n))+6*(1+2*Real.pi*(N:ℝ))) * ((N:ℝ)*(Real.log n)^2)) at base
  apply base.trans
  calc
    _ ≤ (773*X^65)*((770*X)^2*((6+6*(1+8*Real.pi))*X^144)*((4*X^144)*(192*X)^2)) := by gcongr
    _ = K*X^357 := by dsimp [K]; ring
    _ ≤ K*X^360 := mul_le_mul_of_nonneg_left (xm (by decide)) (by dsimp [K]; positivity)
    _ = _ := by rw [xp]; norm_num

theorem expand_core (n m : ℕ) :
    core n (cutoffU n) (cutoffL n) (cutoffB n) m =
      ∑ a ∈ m.divisors.filter (fun a => cutoffL n < a ∧ a ≤ cutoffB n ∧ cutoffU n < m/a ∧ n.sqrt < m/a ∧ (m/a).Prime),
        lowMoebiusWeight (cutoffU n) a * Real.log (m/a : ℕ) := by
  classical
  simp only [core,band,Finset.sum_filter,largePrimeWeight,primeWeight]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h₁ : cutoffL n < a <;> by_cases h₂ : a ≤ cutoffB n <;> by_cases h₃ : cutoffU n < m/a <;>
    by_cases h₄ : n.sqrt < m/a <;> by_cases h₅ : (m/a).Prime <;> simp [*]

end
end BluePrimeFactorCap

theorem Conjectures.Goldbach.BlueType2B2LargePrimeCap : (by
  classical
  exact
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
    let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let H := fun n : ℕ => 256 * Q₁ n * Q n
    let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
    let Λ := ArithmeticFunction.vonMangoldt
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let core := fun (n m : ℕ) =>
      ∑ a ∈ (Nat.divisors m).filter (fun a =>
        B₁ n < a ∧ a ≤ B₂ n ∧ U n < m/a ∧ n.sqrt < m/a ∧ Nat.Prime (m/a)),
        (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Real.log (m/a : ℕ)
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ (wideArcs n)ᶜ,
        ‖S n (core n) t‖^2 ≤ K*(n : ℝ)^(15/8 : ℝ)) := by

  obtain ⟨K,hK,est⟩ := BluePrimeFactorCap.narrow_log_power
  refine ⟨K,hK,?_⟩
  intro n hn t ht
  have e := est n hn t ht
  simp only [GoldbachTransitionSquare.fourierSum,BluePrimeFactorCap.expand_core] at e
  simp only [GoldbachTransitionSquare.phase,GoldbachTransitionSquare.lowMoebiusWeight,
    GoldbachTransitionSquare.cutoffL,GoldbachTransitionSquare.cutoffB,GoldbachTransitionSquare.cutoffU] at e
  convert e using 1 <;> congr!
