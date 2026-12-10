import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.ShortProgressionsMeanTheta

/-!
# Central Goldbach representations in digit-restricted sets

Fix a base and at least two allowed digits. Under Dirichlet GRH the even integers in
the resulting digit set that have no central prime pair satisfy a power saving in
the size of the digit set, uniformly in the number of digits.

For every row of targets with fixed leading digits, freeze two prime windows about
its midpoint. The Fourier coefficient of the true product vanishes at each exception,
while a rational-arc model contributes at least one sixth of the window length.
A high moment of the row's digital exponential sum transfers this discrepancy into
an exceptional-set bound. GRH enters through the uniform short-window estimate.
-/

namespace DigitalCentral

noncomputable section
open scoped Classical

/-! ## Central pairs and digit boxes -/

private def HasCentralPair (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ (Nat.dist p q)^3 ≤ n^2

private noncomputable def digitBox (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)

private theorem mem_digitBox {b k n : ℕ} {D : Finset ℕ} :
    n ∈ digitBox b D k ↔ n < b^k ∧ ∀ i < k, (n / b^i) % b ∈ D := by
  classical
  simp only [digitBox, Finset.mem_filter, Finset.mem_range]

private theorem mem_digitBox_succ {b k n : ℕ} {D : Finset ℕ} (hb : 0 < b) :
    n ∈ digitBox b D (k+1) ↔ n / b ∈ digitBox b D k ∧ n % b ∈ D := by
  rw [mem_digitBox, mem_digitBox, Nat.div_lt_iff_lt_mul hb, pow_succ]
  constructor
  · rintro ⟨hn,hd⟩
    refine ⟨⟨hn, fun i hi => ?_⟩, by simpa using hd 0 (by omega)⟩
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (i+1) (by omega)
  · rintro ⟨⟨hn,hd⟩,h0⟩
    refine ⟨hn, fun i hi => ?_⟩
    cases i with
    | zero => simpa using h0
    | succ i => simpa only [pow_succ', Nat.div_div_eq_div_mul] using hd i (by omega)

private theorem digitBox_card (b : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (k : ℕ) : (digitBox b D k).card = D.card^k := by
  classical
  induction k with
  | zero => simp [digitBox]
  | succ k ih =>
    let splitDigit := fun n : ℕ => (n/b, n % b)
    let joinDigit := fun z : ℕ × ℕ => z.2 + b*z.1
    have recover (z : ℕ × ℕ) (hd : z.2 ∈ D) : splitDigit (joinDigit z) = z := by
      have hlt := Finset.mem_range.mp (hD hd)
      apply Prod.ext
      · simp [splitDigit, joinDigit, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt]
      · simp [splitDigit, joinDigit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    calc
      _ = ((digitBox b D k) ×ˢ D).card := by
        apply Finset.card_nbij' splitDigit joinDigit
        · intro n hn
          exact Finset.mem_product.mpr ((mem_digitBox_succ hb).mp hn)
        · intro z hz
          have hr := recover z (Finset.mem_product.mp hz).2
          apply (mem_digitBox_succ hb).mpr
          exact Finset.mem_product.mp (show splitDigit (joinDigit z) ∈ (digitBox b D k) ×ˢ D by rwa [hr])
        · intro n _
          exact Nat.mod_add_div n b
        · intro z hz
          exact recover z (Finset.mem_product.mp hz).2
      _ = _ := by rw [Finset.card_product, ih, pow_succ]

private theorem append_digit_block {b : ℕ} (D : Finset ℕ) (hb : 0 < b)
    (u h k s : ℕ) (hs : s < b^k) :
    u*b^k + s ∈ digitBox b D (k+h) ↔ s ∈ digitBox b D k ∧ u ∈ digitBox b D h := by
  induction k generalizing s with
  | zero =>
    have hzero : s = 0 := by simpa using hs
    simp [hzero, digitBox]
  | succ k ih =>
    have he : u*b^(k+1) + s = s + b*(u*b^k) := by rw [pow_succ]; ring
    have hdiv : (u*b^(k+1) + s)/b = u*b^k + s/b := by
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
    have hmod : (u*b^(k+1) + s) % b = s % b := by simp [he, Nat.add_mul_mod_self_left]
    have hsmall : s/b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hs)
    rw [show k+1+h = (k+h)+1 by omega, mem_digitBox_succ hb, hdiv, hmod, ih _ hsmall,
      mem_digitBox_succ hb]
    tauto

private theorem high_digits_mem {b j h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (j+h)) : n / b^j ∈ digitBox b D h := by
  obtain ⟨hsize, hd⟩ := mem_digitBox.mp hn
  refine mem_digitBox.mpr ⟨(Nat.div_lt_iff_lt_mul (pow_pos hb j)).mpr ?_, fun i hi => ?_⟩
  · simpa [pow_add, Nat.mul_comm] using hsize
  · simpa only [Nat.div_div_eq_div_mul, pow_add] using hd (j+i) (by omega)

private theorem low_digits_mem {b i h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (i+h)) : n % b^i ∈ digitBox b D i := by
  have he : n / b^i * b^i + n % b^i = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  exact ((append_digit_block D hb (n/b^i) h i _ (Nat.mod_lt _ (pow_pos hb i))).mp (by rw [he]; exact hn)).1

private theorem digit_block_sum (b j h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → ℕ → ℕ) :
    ∑ n ∈ digitBox b D (j+h), F (n/b^j) (n % b^j) =
      ∑ a ∈ digitBox b D h, ∑ z ∈ digitBox b D j, F a z := by
  let L := b^j
  have hL : 0 < L := pow_pos hb _
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun n => (n/L,n % L)) (fun r : ℕ × ℕ => r.1*L+r.2)
  · intro n hn
    exact Finset.mem_product.mpr ⟨high_digits_mem hb hn,low_digits_mem hb hn⟩
  · rintro ⟨a,z⟩ hz
    obtain ⟨ha,hl⟩ := Finset.mem_product.mp hz
    exact (append_digit_block D hb a h j z (mem_digitBox.mp hl).1).mpr ⟨hl,ha⟩
  · intro n _; dsimp; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  · rintro ⟨a,z⟩ hz
    have hlt : z < L := (mem_digitBox.mp (Finset.mem_product.mp hz).2).1
    apply Prod.ext
    · change (a*L+z)/L = a
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hL,Nat.div_eq_of_lt hlt,zero_add]
    · change (a*L+z) % L = z
      simp [Nat.add_comm, Nat.mod_eq_of_lt hlt]
  · intro n _; rfl

private theorem digit_filter_rows (b l h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → Prop) :
    ((digitBox b D (l+h)).filter F).card =
      ∑ a ∈ digitBox b D h, ((digitBox b D l).filter fun z => F (a*b^l+z)).card := by
  classical
  simp_rw [Finset.card_filter]
  have hh (n : ℕ) : n/b^l*b^l+n % b^l = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  simpa only [hh] using digit_block_sum b l h D hb (fun a z => if F (a*b^l+z) then 1 else 0)

/-! ## Fourier orthogonality and collisions of digit words -/

private noncomputable def phase (z : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (z : ℂ) * (x : ℂ) * Complex.I)

private theorem phase_add (z w : ℤ) (x : ℝ) :
    phase (z+w) x = phase z x * phase w x := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem phase_neg (z : ℤ) (x : ℝ) :
    phase (-z) x = star (phase z x) := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  simp [htwo]

private theorem phase_prod {ι : Type*} (I : Finset ι) (a : ι → ℤ) (x : ℝ) :
    (∏ i ∈ I, phase (a i) x) = phase (∑ i ∈ I, a i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [phase]
  | insert i I hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, phase_add]

private theorem continuous_phase (z : ℤ) : Continuous (phase z) := by
  unfold phase
  fun_prop

private theorem phase_integral (z : ℤ) :
    (∫ x in (0 : ℝ)..1, phase z x) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simp [phase]
  · let c : ℂ := 2 * Real.pi * (z : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hz)) Complex.I_ne_zero
    have hc' : c = (z : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
    simp only [phase, ite_eq_right hz, show ∀ x : ℝ,
      2 * (Real.pi : ℂ) * (z : ℂ) * (x : ℂ) * Complex.I = c * (x : ℂ) by
        intro x; dsimp [c]; ring]
    rw [integral_exp_mul_complex hc]
    simp [hc', Complex.exp_int_mul_two_pi_mul_I]

private noncomputable def weightedFourier {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i, (f i : ℂ) * phase (a i) x

private theorem weightedFourier_pow {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (s : ℕ) (x : ℝ) :
    weightedFourier a f x ^ s = ∑ p : Fin s → ι,
      ((∏ j, f (p j) : ℝ) : ℂ) * phase (∑ j, a (p j)) x := by
  classical
  unfold weightedFourier
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib, phase_prod, Complex.ofReal_prod]

private theorem weightedFourier_conj {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (x : ℝ) :
    star (weightedFourier a f x) = weightedFourier (fun i => -a i) f x := by
  unfold weightedFourier
  rw [star_sum]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, phase_neg]

private theorem weightedFourier_even_moment {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s)) =
      ∑ p : Fin s → ι, ∑ q : Fin s → ι,
        if (∑ j, a (p j)) = (∑ j, a (q j)) then
          (∏ j, f (p j)) * (∏ j, f (q j)) else 0 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  have hexpand (x : ℝ) :
      ((‖weightedFourier a f x‖^(2*s) : ℝ) : ℂ) =
        ∑ p : Fin s → ι, ∑ q : Fin s → ι,
          (((∏ j, f (p j)) * (∏ j, f (q j)) : ℝ) : ℂ) *
            phase ((∑ j, a (p j)) - (∑ j, a (q j))) x := by
    simp only [pow_mul, Complex.ofReal_pow]
    rw [← Complex.mul_conj', mul_pow, ← Complex.star_def, weightedFourier_conj,
      weightedFourier_pow, weightedFourier_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Complex.ofReal_mul, sub_eq_add_neg, phase_add, Finset.sum_neg_distrib]
    ring
  simp_rw [hexpand]
  have hterm (p q : Fin s → ι) :
      Continuous (fun x => (((∏ j, f (p j)) * (∏ j, f (q j)) : ℝ) : ℂ) *
        phase ((∑ j, a (p j)) - (∑ j, a (q j))) x) :=
    continuous_const.mul (continuous_phase _)
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_finsetSum _ (fun q _ => hterm p q)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.ofReal_sum, intervalIntegral.integral_finsetSum
    (fun q _ => (hterm p q).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul, phase_integral]
  by_cases h : (∑ j, a (p j)) = (∑ j, a (q j)) <;> simp [sub_eq_zero, h]

private theorem signed_even_moment_le {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s)) ≤
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a (fun _ => 1) x‖^(2*s)) := by
  rw [weightedFourier_even_moment, weightedFourier_even_moment]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  split_ifs
  · simp only [Finset.prod_const_one, mul_one]
    calc
      _ ≤ |(∏ j, f (p j)) * (∏ j, f (q j))| := le_abs_self _
      _ = (∏ j, |f (p j)|) * (∏ j, |f (q j)|) := by
        simp only [abs_mul, Finset.abs_prod]
      _ ≤ 1 * 1 := mul_le_mul
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (p i)))
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (q i)))
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  · rfl

private theorem digit_collision_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ)
    (b : ℕ) (D : Finset ℕ) (hb : 0 < b) (L : ℕ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : ι => D)).filter
      (fun p => (∑ i, a i * (p i : ℤ)) % (b : ℤ) = r)).card ≤ L)
    (k : ℕ) (z : ℤ) :
    ((Fintype.piFinset (fun _ : ι => digitBox b D k)).filter
      (fun p => (∑ i, a i * (p i : ℤ)) = z)).card ≤ L^k := by
  classical
  let value (p : ι → ℕ) : ℤ := ∑ i, a i * (p i : ℤ)
  let tuples (k : ℕ) := Fintype.piFinset (fun _ : ι => digitBox b D k)
  change ((tuples k).filter (fun p => value p = z)).card ≤ L^k
  induction k generalizing z with
  | zero =>
    have hsub : (tuples 0).filter (fun p => value p = z) ⊆ {fun _ : ι => (0 : ℕ)} := by
      intro p hp
      apply Finset.mem_singleton.mpr
      funext i
      have hi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i
      simpa [digitBox] using hi
    simpa using Finset.card_le_card hsub
  | succ k ih =>
    let low := (Fintype.piFinset (fun _ : ι => D)).filter
      (fun p => value p % (b : ℤ) = z % (b : ℤ))
    let high (lo : ι → ℕ) := (tuples k).filter
      (fun p => value p = (z - value lo) / (b : ℤ))
    let fiber (lo : ι → ℕ) := (high lo).image (fun hi => (lo, hi))
    have hsplit : ((tuples (k+1)).filter (fun p => value p = z)).card ≤
        (low.biUnion fiber).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : ι → ℕ => ((fun i => p i % b), (fun i => p i / b)))
      · intro p hp
        obtain ⟨hp, hpz⟩ := Finset.mem_filter.mp hp
        let lo := fun i => p i % b
        let hi := fun i => p i / b
        have hd (i : ι) := (mem_digitBox_succ hb).mp (Fintype.mem_piFinset.mp hp i)
        have hv : value lo + (b : ℤ) * value hi = z := by
          rw [← hpz]
          dsimp [value]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hdiv : ((lo i : ℕ) : ℤ) + (b : ℤ) * (hi i : ℤ) = p i := by
            exact_mod_cast Nat.mod_add_div (p i) b
          linear_combination a i * hdiv
        have hlow : lo ∈ low := by
          apply Finset.mem_filter.mpr
          refine ⟨Fintype.mem_piFinset.mpr (fun i => (hd i).2), ?_⟩
          simpa [Int.add_emod] using congrArg (fun x : ℤ => x % (b : ℤ)) hv
        have hhigh : hi ∈ high lo := by
          apply Finset.mem_filter.mpr
          refine ⟨Fintype.mem_piFinset.mpr (fun i => (hd i).1), ?_⟩
          rw [show z - value lo = (b : ℤ) * value hi by linarith only [hv]]
          rw [Int.mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast (Nat.ne_of_gt hb))]
        exact Finset.mem_biUnion.mpr ⟨lo, hlow, Finset.mem_image_of_mem _ hhigh⟩
      · intro p _ q _ hpq
        funext i
        calc
          p i = p i % b + b * (p i / b) := (Nat.mod_add_div (p i) b).symm
          _ = q i % b + b * (q i / b) := congrArg₂ (fun x y : ℕ => x + b*y)
            (congrFun (congrArg Prod.fst hpq) i) (congrFun (congrArg Prod.snd hpq) i)
          _ = q i := Nat.mod_add_div (q i) b
    calc
      _ ≤ (low.biUnion fiber).card := hsplit
      _ ≤ ∑ lo ∈ low, (fiber lo).card := Finset.card_biUnion_le
      _ ≤ ∑ _lo ∈ low, L^k := Finset.sum_le_sum (fun lo _ =>
        Finset.card_image_le.trans (ih _))
      _ = low.card * L^k := by simp
      _ ≤ L^(k+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (hL _)

private theorem digital_signed_moment (b : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (k s L : ℕ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => D)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      ‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖^(2*s)) ≤
      (L : ℝ)^k := by
  classical
  let S := digitBox b D k
  let a (i : S) : ℤ := t + ((i : ℕ) : ℤ)
  let sign : Fin s ⊕ Fin s → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hsign (p : Fin s ⊕ Fin s → ℕ) :
      (∑ i, sign i * (p i : ℤ)) =
        (∑ i : Fin s, (p (.inl i) : ℤ)) - (∑ i : Fin s, (p (.inr i) : ℤ)) := by
    rw [Fintype.sum_sum_type]
    simp [sign, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  have hbound := digit_collision_bound sign b D hb L
    (fun r => by simpa only [hsign] using hL r) k 0
  let P := (Finset.univ : Finset ((Fin s → S) × (Fin s → S))).filter
    (fun p => (∑ j, a (p.1 j)) = (∑ j, a (p.2 j)))
  have hcard : P.card ≤ L^k := by
    refine (Finset.card_le_card_of_injOn
      (fun p : (Fin s → S) × (Fin s → S) => Sum.elim
        (fun i => (p.1 i : ℕ)) (fun i => (p.2 i : ℕ))) ?_ ?_).trans hbound
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
      · rintro (i | i)
        · exact (p.1 i).property
        · exact (p.2 i).property
      · rw [hsign, sub_eq_zero]
        simpa [a, Finset.sum_add_distrib] using hp'
    · intro p _ q _ h
      apply Prod.ext
      · funext i
        exact Subtype.ext (congrFun h (.inl i))
      · funext i
        exact Subtype.ext (congrFun h (.inr i))
  apply (signed_even_moment_le a f hf s).trans
  rw [weightedFourier_even_moment]
  simp only [Finset.prod_const_one, mul_one]
  have hsum : (P.card : ℝ) =
      ∑ p : Fin s → S, ∑ q : Fin s → S,
        if (∑ j, a (p j)) = (∑ j, a (q j)) then (1 : ℝ) else 0 := by
    simp only [P, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Fintype.sum_prod_type _
  rw [← hsum, ← Nat.cast_pow]
  exact_mod_cast hcard

private theorem normalized_digital_signed_moment (b : ℕ) (D : Finset ℕ)
    (hb : 0 < b) (hD : D ⊆ Finset.range b) (hd : 0 < D.card)
    (k s L : ℕ) (ε : ℝ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => D)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (hsize : (L : ℝ) ≤ (D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      (‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*s)) ≤ ((b : ℝ)^k)^(ε-1) := by
  have hM : 0 < ((digitBox b D k).card : ℝ) := by
    rw [digitBox_card b D hb hD, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast hd) k
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  simp_rw [div_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos hM _)]
  calc
    _ ≤ (L : ℝ)^k := digital_signed_moment b D hb k s L hL t f hf
    _ ≤ ((D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg L) hsize _
    _ = _ := by
      rw [digitBox_card b D hb hD, Nat.cast_pow, mul_pow,
        ← Real.rpow_mul_natCast hb'.le, ← Real.rpow_natCast_mul hb'.le, mul_comm (ε-1),
        pow_right_comm (D.card : ℝ), mul_comm]

private theorem norm_phase_one (z : ℤ) (x : ℝ) : ‖phase z x‖ = 1 := by
  unfold phase
  rw [show 2*(Real.pi : ℂ)*z*x*Complex.I =
    (((2*Real.pi*(z : ℝ)*x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ## Mixing modulo the base and uniform digital moments -/

private theorem mul_digit_gcd_zero {b : ℕ} (r : ZMod b) (D : Finset ℕ)
    (hz : ∀ d ∈ D, r * (d : ZMod b) = 0) :
    r * (D.gcd id : ℕ) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert d S hd ih =>
    have h₁ := hz d (Finset.mem_insert_self d S)
    have h₂ := ih (fun a ha => hz a (Finset.mem_insert_of_mem ha))
    have hbez := congrArg (fun z : ℤ => (z : ZMod b)) (Nat.gcd_eq_gcd_ab d (S.gcd id))
    push_cast at hbez
    rw [Finset.gcd_insert]
    change r * (d.gcd (S.gcd id) : ℕ) = 0
    rw [hbez, mul_add, ← mul_assoc, h₁, ← mul_assoc, h₂, zero_mul, zero_mul, add_zero]

private noncomputable def digitCharMean {b : ℕ} [NeZero b] (D : Finset ℕ) (r : ZMod b) : ℂ :=
  ∑ d ∈ D, ((D.card : ℝ)⁻¹) • ZMod.stdAddChar (r * (d : ZMod b))

private theorem digitCharMean_lt_one {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) {r : ZMod b} (hr : r ≠ 0) :
    ‖digitCharMean D r‖ < 1 := by
  classical
  have hpos : 0 < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hzero⟩
  have hex : ∃ d ∈ D, r * (d : ZMod b) ≠ 0 := by
    by_contra! h
    apply hr
    simpa [hgcd] using mul_digit_gcd_zero r D h
  obtain ⟨d, hd, hrd⟩ := hex
  unfold digitCharMean
  apply norm_sum_lt_of_strictConvexSpace (i := d) (j := 0)
    (fun _ _ => (inv_nonneg.mpr hpos.le)) _ hd hzero
  · intro he
    apply hrd
    simpa using ZMod.injective_stdAddChar he
  · exact inv_ne_zero hpos.ne'
  · exact inv_ne_zero hpos.ne'
  · intro i hi
    simp [ZMod.stdAddChar_apply]
  · simp [nsmul_eq_mul, hpos.ne']

private noncomputable def digitResidueCount {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) : ℕ :=
  (Finset.univ.filter (fun p : Fin h → D => ∑ i, ((p i : ℕ) : ZMod b) = y)).card

private theorem digitChar_sum {b : ℕ} [NeZero b] {ι : Type*}
    (I : Finset ι) (a : ι → ZMod b) :
    ZMod.stdAddChar (∑ i ∈ I, a i) = ∏ i ∈ I, ZMod.stdAddChar (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [hi, ih, AddChar.map_add_eq_mul]

private theorem digitResidueFourier {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) :
    (b : ℂ) * (digitResidueCount D h y : ℂ) =
      ∑ r : ZMod b, ZMod.stdAddChar (-(r*y)) *
        (∑ d : D, ZMod.stdAddChar (r*((d : ℕ) : ZMod b)))^h := by
  classical
  have orth (z : ZMod b) : (∑ r : ZMod b, ZMod.stdAddChar (r*z)) =
      if z = 0 then (b : ℂ) else 0 := by
    split_ifs with hz
    · simp [hz]
    · have hs : (∑ i : ZMod b, ZMod.stdAddChar (z*i)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar b hz)
      simpa only [mul_comm z] using hs
  simp_rw [Fintype.sum_pow, Finset.mul_sum, ← digitChar_sum,
    ← AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold digitResidueCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [show ∀ r : ZMod b, -(r*y) + r*(∑ i, ((p i : ℕ) : ZMod b)) =
    r*((∑ i, ((p i : ℕ) : ZMod b))-y) by intro r; ring, orth, sub_eq_zero]
  split <;> simp_all

private theorem digitResidueFourier_normalized {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) :
    (b : ℂ) * (digitResidueCount D h y : ℂ) / (D.card : ℂ)^h =
      ∑ r : ZMod b, ZMod.stdAddChar (-(r*y)) * (digitCharMean D r)^h := by
  rw [digitResidueFourier, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_div_assoc, ← div_pow]
  congr 2
  unfold digitCharMean
  rw [← Finset.sum_attach D (fun d => ((D.card : ℝ)⁻¹) • ZMod.stdAddChar (r * (d : ZMod b))),
    Finset.attach_eq_univ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

open Filter Topology in
private theorem digitResidue_uniform_limit {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) (y : ZMod b) :
    Tendsto (fun h : ℕ => (b : ℝ) * (digitResidueCount D h y : ℝ) / (D.card : ℝ)^h)
      atTop (𝓝 1) := by
  classical
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, hzero⟩
  have hz : digitCharMean D (0 : ZMod b) = 1 := by
    simp [digitCharMean, Complex.real_smul, nsmul_eq_mul, Nat.ne_of_gt (by exact_mod_cast hd : 0 < D.card)]
  have term (r : ZMod b) : Tendsto
      (fun h : ℕ => ZMod.stdAddChar (-(r*y)) * (digitCharMean D r)^h)
      atTop (𝓝 (if r=0 then (1 : ℂ) else 0)) := by
    by_cases hr : r=0
    · simp [hr, hz]
    · simpa [hr] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (digitCharMean_lt_one D hzero hgcd hr)).const_mul (ZMod.stdAddChar (-(r*y)))
  have hc : Tendsto (fun h : ℕ => (b : ℂ) * (digitResidueCount D h y : ℂ) / (D.card : ℂ)^h)
      atTop (𝓝 1) := by
    simp_rw [digitResidueFourier_normalized]
    simpa using (tendsto_finsetSum Finset.univ fun r _ => term r)
  have hc' := Complex.continuous_re.continuousAt.tendsto.comp hc
  simpa [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_div] using hc'

private theorem signed_digit_count_le {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (h : ℕ) (r : ℤ) :
    ((Fintype.piFinset (fun _ : Fin h ⊕ Fin h => D)).filter
      (fun p => ((∑ i : Fin h, (p (.inl i) : ℤ)) -
        (∑ i : Fin h, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤
        ∑ q : Fin h → D, digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b)) := by
  classical
  let clip (n : ℕ) : D := if hn : n ∈ D then ⟨n, hn⟩ else ⟨0, hzero⟩
  have hclip {n : ℕ} (hn : n ∈ D) : (clip n : ℕ) = n := by simp [clip, hn]
  let T := Finset.univ.filter (fun p : (Fin h → D) × (Fin h → D) =>
    (∑ i, ((p.2 i : ℕ) : ZMod b)) = (r : ZMod b) + ∑ i, ((p.1 i : ℕ) : ZMod b))
  have hcard : T.card = ∑ q : Fin h → D,
      digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b)) := by
    simp only [T, digitResidueCount, Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun p : Fin h ⊕ Fin h → ℕ => ((fun i => clip (p (.inr i))), (fun i => clip (p (.inl i)))))
  · intro p hp
    obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
    have hmem := Fintype.mem_piFinset.mp hp
    have he := congrArg (fun z : ℤ => (z : ZMod b)) hpr
    simp only [ZMod.intCast_mod, Int.cast_sub, Int.cast_sum, Int.cast_natCast] at he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [hclip (hmem _)] using (sub_eq_iff_eq_add.mp he)
  · intro p hp q hq he
    have hp' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1
    have hq' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1
    funext i
    cases i with
    | inl j =>
      simpa only [hclip (hp' _), hclip (hq' _)] using
        congrArg Subtype.val (congrFun (congrArg Prod.snd he) j)
    | inr j =>
      simpa only [hclip (hp' _), hclip (hq' _)] using
        congrArg Subtype.val (congrFun (congrArg Prod.fst he) j)

-- One common moment order works for all residues. Once the negative summands
-- are fixed, the positive summands must hit a specified residue modulo b.
open Filter Topology in
private theorem eventually_signed_digit_cap (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ L : ℕ,
      (∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin h ⊕ Fin h => D)).filter
        (fun p => ((∑ i : Fin h, (p (.inl i) : ℤ)) -
          (∑ i : Fin h, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L) ∧
      (L : ℝ) ≤ (D.card : ℝ)^(2*h) * (b : ℝ)^(ε-1) := by
  classical
  let _ : NeZero b := ⟨by omega⟩
  have hb₁ : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : 0 < (b : ℝ) := by positivity
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,hzero⟩
  have he : ∀ᶠ h : ℕ in atTop, ∀ y : ZMod b,
      (b : ℝ) * (digitResidueCount D h y : ℝ) / (D.card : ℝ)^h < (b : ℝ)^ε :=
    eventually_all.mpr (fun y => (digitResidue_uniform_limit D hzero hgcd y).eventually_lt_const
      (Real.one_lt_rpow hb₁ hε))
  filter_upwards [he] with h hh
  let cap := (D.card : ℝ)^(2*h) * (b : ℝ)^(ε-1)
  refine ⟨⌊cap⌋₊, ?_, Nat.floor_le (by dsimp [cap]; positivity)⟩
  intro r
  apply Nat.le_floor
  have hbound (y : ZMod b) : (digitResidueCount D h y : ℝ) ≤
      (D.card : ℝ)^h * (b : ℝ)^(ε-1) := by
    rw [Real.rpow_sub_one hb₀.ne', ← mul_div_assoc, le_div_iff₀ hb₀, mul_comm _ (b : ℝ)]
    simpa [mul_comm] using (div_lt_iff₀ (pow_pos hd h)).mp (hh y) |>.le
  calc
    _ ≤ (((∑ q : Fin h → D,
        digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (signed_digit_count_le (b := b) D hzero h r)
    _ ≤ ∑ _q : Fin h → D, (D.card : ℝ)^h * (b : ℝ)^(ε-1) := by
      push_cast
      exact Finset.sum_le_sum (fun _ _ => hbound _)
    _ = cap := by simp [cap, nsmul_eq_mul, two_mul, pow_add]; ring

-- Affine digit normalization takes place in the integers before reduction modulo b.
private theorem exists_primitive_digit_alphabet (b : ℕ) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hs : 2 ≤ D.card) :
    ∃ (c g : ℕ) (A : Finset ℕ), 0 < g ∧ 0 ∈ A ∧ A.gcd id = 1 ∧
      A ⊆ Finset.range b ∧ A.card = D.card ∧
      A.image (fun a => c + g*a) = D := by
  classical
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  let c := D.min' hne
  have hc : c ∈ D := D.min'_mem hne
  have hmin (d : ℕ) (hd : d ∈ D) : c ≤ d := D.min'_le d hd
  let diff := fun d : ℕ => d-c
  let g := D.gcd diff
  obtain ⟨z,hz,hzc⟩ := D.exists_mem_ne (by omega) c
  have hpos : diff z ≠ 0 := by dsimp [diff]; have := hmin z hz; omega
  have hg : 0 < g := Nat.pos_of_ne_zero fun he =>
    hpos ((Finset.gcd_eq_zero_iff.mp he) z hz)
  let norm := fun d : ℕ => diff d / g
  let A := D.image norm
  have recover (d : ℕ) (hd : d ∈ D) : c + g * norm d = d := by
    dsimp [norm]
    rw [Nat.mul_div_cancel' (Finset.gcd_dvd hd : g ∣ diff d)]
    dsimp [diff]
    have := hmin d hd
    omega
  refine ⟨c,g,A,hg,?_,?_,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨c,hc,by simp [norm,diff]⟩
  · change (D.image norm).gcd id = 1
    rw [Finset.gcd_image]
    exact Finset.gcd_div_eq_one hz hpos
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_range.mpr
    exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.sub_le d c)) (Finset.mem_range.mp (hD hd))
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    rw [← recover x hx, ← recover y hy, he]
  · ext d
    constructor
    · intro hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      simpa only [recover z hz] using hz
    · intro hd
      exact Finset.mem_image.mpr ⟨norm d,Finset.mem_image_of_mem _ hd,recover d hd⟩

private def affineWordShift (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => c + b * affineWordShift b c k

private theorem affine_digit_box_mem (b c g : ℕ) (D A : Finset ℕ)
    (hb : 0 < b) (hD : D ⊆ Finset.range b)
    (hmap : ∀ a ∈ A, c+g*a ∈ D) (k n : ℕ) (hn : n ∈ digitBox b A k) :
    affineWordShift b c k + g*n ∈ digitBox b D k := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simpa [digitBox] using hn
    simp [hz, affineWordShift, digitBox]
  | succ k ih =>
    obtain ⟨hh,hl⟩ := (mem_digitBox_succ hb).mp hn
    have hlo : c + g * Nat.mod n b ∈ D := hmap _ hl
    have hlt := Finset.mem_range.mp (hD hlo)
    have decomp : Nat.mod n b + b*(n/b) = n := Nat.mod_add_div n b
    have hv : affineWordShift b c (k+1) + g*n =
        (c+g*(Nat.mod n b)) + b*(affineWordShift b c k+g*(n/b)) := by
      calc
        _ = (c+b*affineWordShift b c k) + g*(Nat.mod n b+b*(n/b)) := by
          rw [decomp]; rfl
        _ = _ := by ring
    rw [hv, mem_digitBox_succ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact ⟨ih _ hh,hlo⟩

private theorem exists_affine_digit_box_equiv (b c g : ℕ) (D A : Finset ℕ)
    (hb : 0 < b) (hg : 0 < g) (hD : D ⊆ Finset.range b) (hA : A ⊆ Finset.range b)
    (hcard : A.card = D.card) (hmap : ∀ a ∈ A, c+g*a ∈ D) (k : ℕ) :
    ∃ e : (digitBox b A k) ≃ (digitBox b D k), ∀ a, (e a : ℕ) = affineWordShift b c k + g*(a : ℕ) := by
  let f : (digitBox b A k) → (digitBox b D k) := fun a =>
    ⟨_,affine_digit_box_mem b c g D A hb hD hmap k a a.property⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩),fun _ => rfl⟩
  · intro a z h
    have he : affineWordShift b c k + g*(a : ℕ) = affineWordShift b c k + g*(z : ℕ) :=
      congrArg Subtype.val h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel he))
  · simp only [Fintype.card_coe, digitBox_card b A hb hA, digitBox_card b D hb hD, hcard]

private theorem affine_weighted_even_moment {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (c g : ℤ) (hg : g ≠ 0) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier (fun i => c+g*a i) f x‖^(2*s)) =
      ∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s) := by
  have cancel (k u v : ℤ) : k + g*u = k + g*v ↔ u = v := by
    constructor
    · intro he
      exact mul_left_cancel₀ hg (add_left_cancel he)
    · rintro rfl
      rfl
  simp only [weightedFourier_even_moment, Finset.sum_add_distrib, ← Finset.mul_sum, cancel]

-- A residue bound for the primitive alphabet controls moments of the original box.
private theorem normalized_moment_of_affine_alphabet
    (b c g : ℕ) (D A : Finset ℕ) (hb : 0 < b) (hg : 0 < g)
    (hD : D ⊆ Finset.range b) (hA : A ⊆ Finset.range b)
    (hcard : A.card = D.card) (hd : 0 < D.card) (hmap : ∀ a ∈ A, c+g*a ∈ D)
    (k s L : ℕ) (ε : ℝ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => A)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (hsize : (L : ℝ) ≤ (D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      (‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*s)) ≤ ((b : ℝ)^k)^(ε-1) := by
  classical
  obtain ⟨e,he⟩ := exists_affine_digit_box_equiv b c g D A hb hg hD hA hcard hmap k
  let w := fun a : (digitBox b A k) => f (e a)
  let a := fun j : (digitBox b A k) => ((j : ℕ) : ℤ)
  let u : ℤ := t + affineWordShift b c k
  have hreindex (x : ℝ) : weightedFourier
      (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x =
      weightedFourier (fun j => u+(g : ℤ)*a j) w x := by
    unfold weightedFourier
    rw [← e.sum_comp (fun i : (digitBox b D k) =>
      (f i : ℂ) * phase (t + ((i : ℕ) : ℤ)) x)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a,w,u]
    rw [he]
    push_cast
    rw [add_assoc]
  have hm := normalized_digital_signed_moment b A hb hA (by omega) k s L ε hL
    (by simpa only [hcard] using hsize) 0 w (fun i => hf (e i))
  simp only [zero_add] at hm
  have hcards : (digitBox b D k).card = (digitBox b A k).card := by
    rw [digitBox_card b D hb hD, digitBox_card b A hb hA, hcard]
  simp_rw [hreindex, hcards]
  simp_rw [div_pow, div_eq_mul_inv] at hm ⊢
  rw [intervalIntegral.integral_mul_const] at hm ⊢
  rw [affine_weighted_even_moment a w u (g : ℤ) (by exact_mod_cast hg.ne') s]
  exact hm

-- Finiteness of the admissible alphabets lets the same order work for every D.
open Filter in
private theorem exists_general_digit_moment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ (k : ℕ) (t : ℤ) (f : (digitBox b D k) → ℝ), (∀ i, |f i| ≤ 1) →
      (∫ x in (0 : ℝ)..1, (‖weightedFourier
        (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
          ((digitBox b D k).card : ℝ))^(2*h)) ≤ ((b : ℝ)^k)^(ε-1) := by
  classical
  let P (D : Finset ℕ) (h : ℕ) := 2 ≤ D.card →
    ∀ (k : ℕ) (t : ℤ) (f : (digitBox b D k) → ℝ), (∀ i, |f i| ≤ 1) →
    (∫ x in (0 : ℝ)..1, (‖weightedFourier
      (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*h)) ≤ ((b : ℝ)^k)^(ε-1)
  have hrow (D : Finset ℕ) (hD : D ⊆ Finset.range b) : ∀ᶠ h : ℕ in atTop, P D h := by
    by_cases hs : 2 ≤ D.card
    · obtain ⟨c,g,A,hg,hzero,hgcd,hA,hcard,himage⟩ := exists_primitive_digit_alphabet b D hD hs
      filter_upwards [eventually_signed_digit_cap b hb A hzero hgcd ε hε] with h hcap
      obtain ⟨L,hL,hsize⟩ := hcap
      intro _ k t f hf
      exact normalized_moment_of_affine_alphabet b c g D A (by omega) hg hD hA hcard (by omega)
        (fun a ha => himage ▸ Finset.mem_image_of_mem (fun a => c+g*a) ha) k h L ε hL
        (by simpa only [hcard] using hsize) t f hf
    · exact Eventually.of_forall (fun _ hcard => (hs hcard).elim)
  have hall : ∀ᶠ h : ℕ in atTop, ∀ D ∈ (Finset.range b).powerset, P D h :=
    (eventually_all_finset _).mpr fun D hD => hrow D (Finset.mem_powerset.mp hD)
  obtain ⟨h, hh, hpos⟩ := (hall.and (eventually_gt_atTop 0)).exists
  exact ⟨h,hpos,fun D hD => hh D (Finset.mem_powerset.mpr hD)⟩

-- Only rows with a nonzero leading digit meet [b^m,b^(m+1)).
/-! ## From a row estimate to all digit lengths -/

private theorem leading_layer_count_of_rows (b m l : ℕ) (D : Finset ℕ)
    (hb : 0 < b) (hD : D ⊆ Finset.range b) (hl : l ≤ m) (F : ℕ → Prop)
    (U : ℝ) (hU : 0 ≤ U)
    (hrow : ∀ a ∈ digitBox b D (m+1-l), b^m ≤ a*b^l →
      (((digitBox b D l).filter fun z => F (a*b^l+z)).card : ℝ) ≤ U) :
    (((digitBox b D (m+1)).filter fun n => b^m ≤ n ∧ F n).card : ℝ) ≤
      (D.card : ℝ)^(m+1-l)*U := by
  classical
  let B := fun n => b^m ≤ n ∧ F n
  have split := digit_filter_rows b l (m+1-l) D hb B
  rw [show l+(m+1-l) = m+1 by omega] at split
  have hsum : (((digitBox b D (m+1)).filter B).card : ℝ) =
      ∑ a ∈ digitBox b D (m+1-l), (((digitBox b D l).filter fun z => B (a*b^l+z)).card : ℝ) := by
    norm_cast
    convert split using 1 <;> congr 2
    funext a
    congr 1
    ext z
    simp only [Finset.mem_filter]
  change (((digitBox b D (m+1)).filter B).card : ℝ) ≤ _
  rw [hsum]
  have heach (a : ℕ) (ha : a ∈ digitBox b D (m+1-l)) :
      (((digitBox b D l).filter fun z => B (a*b^l+z)).card : ℝ) ≤ U := by
    by_cases hlarge : b^m ≤ a*b^l
    · apply le_trans _ (hrow a ha hlarge)
      apply Nat.cast_le.mpr
      exact Finset.card_le_card
        (by intro z hz; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.2⟩)
    · have ha' : a < b^(m-l) := by
        by_contra! hc
        apply hlarge
        calc
          b^m = b^(m-l)*b^l := by rw [← pow_add, Nat.sub_add_cancel hl]
          _ ≤ _ := Nat.mul_le_mul_right _ hc
      have hnil : ((digitBox b D l).filter fun z => B (a*b^l+z)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
        have hlow := (mem_digitBox.mp hz).1
        have hnext : a*b^l+z < b^m := calc
          _ < (a+1)*b^l := by rw [Nat.add_mul, one_mul]; omega
          _ ≤ b^(m-l)*b^l := Nat.mul_le_mul_right _ ha'
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel hl]
        exact (Nat.not_le_of_lt hnext) hz'.1
      simpa only [hnil, Finset.card_empty, Nat.cast_zero] using hU
  apply (Finset.sum_le_sum heach).trans_eq
  simp [digitBox_card b D hb hD]

-- Accumulate the leading layers while allowing arbitrary leading-zero conventions.
private theorem digit_box_saving_of_large_layers (b : ℕ) (D : Finset ℕ)
    (hb : 2 ≤ b) (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card)
    (F : ℕ → Prop) (δ A : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hA : 0 ≤ A)
    (m₀ : ℕ)
    (hLayer : ∀ m ≥ m₀,
      (((digitBox b D (m+1)).filter fun n => b^m ≤ n ∧ F n).card : ℝ) ≤
        A*((D.card : ℝ)^(1-δ))^m) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      (((digitBox b D k).filter F).card : ℝ) ≤
        C*(1+((digitBox b D k).card : ℝ))^(1-δ) := by
  classical
  let R := (D.card : ℝ)^(1-δ)
  have hs : 1 < (D.card : ℝ) := by exact_mod_cast hd
  have hR : 1 < R := Real.one_lt_rpow hs (sub_pos.mpr hδ')
  let C := (D.card : ℝ)^m₀ + 1 + A/(R-1)
  have hC₀ : (D.card : ℝ)^m₀+1 ≤ C :=
    le_add_of_nonneg_right (div_nonneg hA (sub_pos.mpr hR).le)
  have hs0 : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hC₀
  have hAbsorb : A ≤ C*(R-1) := by
    apply (div_le_iff₀ (sub_pos.mpr hR)).mp
    dsimp [C]
    exact le_add_of_nonneg_left (by positivity)
  have bounds (k : ℕ) : (((digitBox b D k).filter F).card : ℝ) ≤ C*R^k := by
    induction k with
    | zero =>
      have hh := Finset.card_le_card (Finset.filter_subset F (digitBox b D 0))
      rw [digitBox_card b D (by omega) hD, pow_zero] at hh
      rw [pow_zero,mul_one]
      exact (Nat.cast_le.mpr hh).trans (by push_cast; linarith [pow_nonneg hs0 m₀])
    | succ k ih =>
      by_cases hsmall : k < m₀
      · have hh := Finset.card_le_card (Finset.filter_subset F (digitBox b D (k+1)))
        rw [digitBox_card b D (by omega) hD] at hh
        calc
          _ ≤ (D.card : ℝ)^(k+1) := by exact_mod_cast hh
          _ ≤ (D.card : ℝ)^m₀ := pow_le_pow_right₀ hs.le hsmall
          _ ≤ C := by linarith
          _ ≤ C*R^(k+1) := le_mul_of_one_le_right hC.le (one_le_pow₀ hR.le)
      · let low := (digitBox b D k).filter F
        let top := (digitBox b D (k+1)).filter fun n => b^k ≤ n ∧ F n
        have hcover : (digitBox b D (k+1)).filter F ⊆ low ∪ top := by
          intro n hn
          obtain ⟨hn,hF⟩ := Finset.mem_filter.mp hn
          by_cases htop : b^k ≤ n
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,htop,hF⟩)
          · apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨mem_digitBox.mpr
              ⟨Nat.lt_of_not_ge htop, fun i hi => (mem_digitBox.mp hn).2 i (by omega)⟩,hF⟩
        have hcard : (((digitBox b D (k+1)).filter F).card : ℝ) ≤ (low.card : ℝ) + top.card := by
          exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le low top)
        apply hcard.trans
        have step := add_le_add ih (hLayer k (by omega))
        change (low.card : ℝ) + top.card ≤ C*R^k + A*R^k at step
        apply step.trans
        have habs := mul_le_mul_of_nonneg_right hAbsorb (pow_nonneg (zero_le_one.trans hR.le) k)
        rw [pow_succ]
        nlinarith only [habs]
  refine ⟨C,hC,fun k => (bounds k).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [digitBox_card b D (by omega) hD, Nat.cast_pow]
  calc
    R^k = ((D.card : ℝ)^k)^(1-δ) := by
      rw [← Real.rpow_natCast_mul hs0, mul_comm, Real.rpow_mul_natCast]
      exact hs0
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hs0 _) (by linarith) (by linarith)

-- The exponent is preserved when promoting a common scale bound on high prefixes.
private theorem digit_box_saving_of_large_rows (b : ℕ) (D : Finset ℕ)
    (hb : 2 ≤ b) (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card)
    (F : ℕ → Prop) (δ A : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hA : 0 ≤ A)
    (m₀ : ℕ)
    (hRows : ∀ m ≥ m₀, ∃ l ≤ m, ∀ a ∈ digitBox b D (m+1-l), b^m ≤ a*b^l →
      (((digitBox b D l).filter fun z => F (a*b^l+z)).card : ℝ) ≤
        A*(D.card : ℝ)^l / ((b : ℝ)^m)^δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      (((digitBox b D k).filter F).card : ℝ) ≤
        C*(1+((digitBox b D k).card : ℝ))^(1-δ) := by
  classical
  let s : ℝ := D.card
  have hs : 0 < s := by dsimp [s]; exact_mod_cast (show 0 < D.card by omega)
  have hsb : s ≤ b := by
    dsimp [s]
    exact_mod_cast ((Finset.card_le_card hD).trans_eq (Finset.card_range b))
  apply digit_box_saving_of_large_layers b D hb hD hd F δ (A*s) hδ hδ' (mul_nonneg hA hs.le) m₀
  intro m hm
  obtain ⟨l,hl,hrow⟩ := hRows m hm
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have bound := leading_layer_count_of_rows b m l D (by omega) hD hl F
    (A*s^l/((b : ℝ)^m)^δ) (by positivity) hrow
  apply bound.trans
  have hpow : s^(m+1-l)*s^l=s^(m+1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < (s^m)^δ := Real.rpow_pos_of_pos (pow_pos hs _) _
  have hden : (s^m)^δ ≤ ((b:ℝ)^m)^δ := Real.rpow_le_rpow (pow_nonneg hs.le _)
    (pow_le_pow_left₀ hs.le hsb m) hδ.le
  have hr : (s^(1-δ))^m = s^m/(s^m)^δ := by
    rw [Real.rpow_sub hs, Real.rpow_one, div_pow, ← Real.rpow_mul_natCast hs.le,
      mul_comm δ, Real.rpow_natCast_mul hs.le]
  calc
    (D.card : ℝ)^(m+1-l) * (A*s^l/((b:ℝ)^m)^δ) =
        A*s^(m+1)/((b:ℝ)^m)^δ := by
      change s^(m+1-l)*_ = _
      rw [← hpow]
      ring
    _ ≤ A*s^(m+1)/(s^m)^δ := div_le_div_of_nonneg_left (by positivity) hp hden
    _ = (A*s)*((D.card : ℝ)^(1-δ))^m := by
      change _ = (A*s)*(s^(1-δ))^m
      rw [hr,pow_succ]
      ring

-- These widths work for odd and even prefixes with the exact integer cube constraint.
/-! ## The two centered windows for a row of targets -/

private theorem central_window_widths (t H : ℕ) (ht : 100 ≤ t) :
    let x := t/2
    let y := (x : ℝ)^(2/3 : ℝ)
    let W := ⌊(2/3 : ℝ)*y⌋₊
    (H : ℝ) ≤ y/8 →
      1 ≤ W ∧ W ≤ x ∧ y/2 ≤ W ∧ (W : ℝ) ≤ (2/3 : ℝ)*y ∧ (2*W+H)^3 ≤ t^2 := by
  intro x y W hH
  have hx : 50 ≤ x := by dsimp [x]; omega
  have hxr : (50 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hycube : y^3 = (x : ℝ)^2 := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  have hy6 : 6 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hy0
    rw [hycube]
    nlinarith [sq_nonneg ((x : ℝ)-50)]
  have hyx : y ≤ x := by
    calc
      y ≤ (x : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  have hWup : (W : ℝ) ≤ (2/3 : ℝ)*y := Nat.floor_le (by positivity)
  have hWfloor : (2/3 : ℝ)*y < W+1 := Nat.lt_floor_add_one _
  have hWlo : y/2 ≤ W := by linarith
  have hWx : (W : ℝ) ≤ x := by linarith
  have hWone : (1 : ℝ) ≤ W := by linarith
  refine ⟨by exact_mod_cast hWone, by exact_mod_cast hWx, hWlo, hWup, ?_⟩
  have htx : 2*(x : ℝ) ≤ t := by exact_mod_cast (show 2*x ≤ t by dsimp [x]; omega)
  have hwidth : 2*(W : ℝ)+H ≤ (3/2 : ℝ)*y := by linarith
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(W : ℝ)+H) hwidth 3
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(x : ℝ)) htx 2
  have result : (2*(W : ℝ)+H)^3 ≤ (t : ℝ)^2 := by
    rw [mul_pow,hycube] at hcube
    nlinarith only [hcube,hsq,sq_nonneg (x : ℝ)]
  exact_mod_cast result

-- A single low-digit depth works throughout the same magnitude layer.
private theorem central_digit_row_scale (b m : ℕ) (hb : 2 ≤ b) (hm : 12 ≤ m) :
    ∃ l ≤ m, (b^m)^2 ≤ b^19*(b^l)^3 ∧ ∀ t : ℕ, b^m ≤ t →
      (8*b^l)^3 ≤ (t/2)^2 ∧ ((b^l : ℕ) : ℝ) ≤ ((t/2 : ℕ) : ℝ)^(2/3 : ℝ)/8 := by
  let l := 2*(m/3)-5
  have hl : l ≤ m := by dsimp [l]; omega
  have hupper : 9+3*l ≤ (m-1)*2 := by dsimp [l]; omega
  have hlower : m*2 ≤ 19+l*3 := by dsimp [l]; omega
  have hb1 : 1 ≤ b := by omega
  have hfloor (t : ℕ) (ht : b^m ≤ t) : b^(m-1) ≤ t/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      b^(m-1)*2 ≤ b^(m-1)*b := Nat.mul_le_mul_left _ hb
      _ = b^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ ≤ _ := ht
  refine ⟨l, hl, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hb1 hlower
  · intro t ht
    have hc : (8*b^l)^3 ≤ (t/2)^2 := calc
      _ = 2^9 * b^(3*l) := by rw [mul_pow,← pow_mul, Nat.mul_comm l]; rfl
      _ ≤ b^9 * b^(3*l) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = b^(9+3*l) := (pow_add ..).symm
      _ ≤ b^((m-1)*2) := pow_le_pow_right₀ hb1 hupper
      _ = (b^(m-1))^2 := pow_mul ..
      _ ≤ (t/2)^2 := Nat.pow_le_pow_left (hfloor t ht) _
    refine ⟨hc, ?_⟩
    let x : ℝ := (t/2 : ℕ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hycube : (x^(2/3 : ℝ))^3 = x^2 := by
      rw [← Real.rpow_mul_natCast hx]
      norm_num
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Real.rpow_nonneg hx _)
    change _ ≤ (x^(2/3 : ℝ))^3
    rw [hycube]
    dsimp [x]
    rw [mul_comm]
    exact_mod_cast hc

-- All bounds on the hard window use that same depth; in particular W/H is bounded by b^7.
private theorem central_windows_on_digit_layer (b m : ℕ) (hb : 2 ≤ b) (hm : 12 ≤ m) :
    ∃ l ≤ m, ∀ t : ℕ, b^m ≤ t → t < b^(m+1) →
      let x := t/2
      let y := (x : ℝ)^(2/3 : ℝ)
      let W := ⌊(2/3 : ℝ)*y⌋₊
      1 ≤ W ∧ W ≤ x ∧ y/2 ≤ W ∧ (W : ℝ) ≤ (2/3 : ℝ)*y ∧
        W ≤ b^7*b^l ∧ b^l ≤ W ∧ (2*W+b^l)^3 ≤ t^2 := by
  obtain ⟨l,hl,hscale,hper⟩ := central_digit_row_scale b m hb hm
  refine ⟨l,hl,?_⟩
  intro t hmin hmax x y W
  have ht : 100 ≤ t := calc
    _ ≤ 2^12 := by decide
    _ ≤ b^12 := Nat.pow_le_pow_left hb _
    _ ≤ b^m := pow_le_pow_right₀ (by omega) hm
    _ ≤ _ := hmin
  obtain ⟨hone,hwx,hlo,hup,hcube⟩ := central_window_widths t (b^l) ht (hper t hmin).2
  have hH : ((b^l : ℕ) : ℝ) ≤ y/8 := (hper t hmin).2
  have hHW : b^l ≤ W := by
    have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change y/2 ≤ (W:ℝ) at hlo
    exact_mod_cast (show ((b^l:ℕ):ℝ) ≤ (W:ℝ) by linarith)
  refine ⟨hone, hwx, hlo, hup, ?_, hHW, hcube⟩
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hWr : (W:ℝ) ≤ y := by
    change (W:ℝ) ≤ (2/3 : ℝ)*y at hup
    linarith
  have hWy : W^3 ≤ x^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg W : (0:ℝ) ≤ W) hWr 3
    dsimp [y] at h
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)] at h
    norm_num at h
    exact_mod_cast h
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
  calc
    W^3 ≤ x^2 := hWy
    _ ≤ (b^(m+1))^2 := Nat.pow_le_pow_left ((Nat.div_le_self t 2).trans hmax.le) _
    _ = b^2*(b^m)^2 := by rw [pow_succ]; ring
    _ ≤ b^2*(b^19*(b^l)^3) := Nat.mul_le_mul_left _ hscale
    _ = (b^7*b^l)^3 := by ring

-- The right window starts at the ceiling of half the high part.
private theorem frozen_window_geometry (t H W z p : ℕ) (hz : z < H)
    (hW : W ≤ t/2) (hp : p ∈ Finset.Icc (t/2+1-W) (t/2)) :
    t+z-p ∈ Finset.Icc (t-t/2) (t-t/2+W+H-2) ∧
      p ≤ t+z-p ∧ (p.dist (t+z-p)) ≤ 2*W+H := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hp
  rw [Finset.mem_Icc, Nat.dist]
  omega

private noncomputable def windowWave (I : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ I, (w p : ℂ) * phase (p : ℤ) x

private theorem window_product_coefficient (J V : Finset ℕ) (u v : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, windowWave J u x * windowWave V v x * phase (-(n : ℤ)) x) =
      ∑ p ∈ J, ∑ q ∈ V, if p+q=n then ((u p*v q : ℝ) : ℂ) else 0 := by
  classical
  let term (p q : ℕ) (x : ℝ) := ((u p*v q : ℝ) : ℂ) * phase ((p : ℤ)+q-n) x
  have expand (x : ℝ) :
      windowWave J u x * windowWave V v x * phase (-(n : ℤ)) x =
      ∑ p ∈ J, ∑ q ∈ V, term p q x := by
    unfold windowWave
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [term, sub_eq_add_neg, phase_add, Complex.ofReal_mul]
    ring
  have ct (p q : ℕ) : Continuous (term p q) :=
    continuous_const.mul (continuous_phase _)
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (continuous_finsetSum V (fun q _ => ct p q)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [intervalIntegral.integral_finsetSum (fun q _ => (ct p q).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro q hq
  have eqn : ((p : ℤ)+q-n=0) ↔ p+q=n := by omega
  simp [term, intervalIntegral.integral_const_mul, phase_integral, eqn]

private theorem frozen_prime_coefficient_zero (t H W z : ℕ) (hz : z < H)
    (hW : W ≤ t/2) (hfit : (2*W+H)^3 ≤ t^2) (hbad : ¬ HasCentralPair (t+z)) :
    let J := (Finset.Icc (t/2+1-W) (t/2)).filter Nat.Prime
    let V := (Finset.Icc (t-t/2) (t-t/2+W+H-2)).filter Nat.Prime
    (∫ x in (0 : ℝ)..1, windowWave J (fun p => Real.log p) x *
      windowWave V (fun q => Real.log q) x * phase (-(↑(t+z) : ℤ)) x) = 0 := by
  intro J V
  rw [window_product_coefficient]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  apply ite_eq_right
  intro heq
  obtain ⟨hpI,hpp⟩ := Finset.mem_filter.mp hp
  have hqq := (Finset.mem_filter.mp hq).2
  have hgeo := (frozen_window_geometry t H W z p hz hW hpI).2.2
  have hq' : t+z-p=q := by omega
  rw [hq'] at hgeo
  exact hbad ⟨p,q,hpp,hqq,heq,(Nat.pow_le_pow_left hgeo 3).trans
    (hfit.trans (Nat.pow_le_pow_left (by omega) 2))⟩

private theorem frozen_interval_coefficient (t H W z : ℕ) (hz : z < H)
    (hW : W ≤ t/2) :
    let J := Finset.Icc (t/2+1-W) (t/2)
    let V := Finset.Icc (t-t/2) (t-t/2+W+H-2)
    (∫ x in (0 : ℝ)..1, windowWave J (fun _ => 1) x *
      windowWave V (fun _ => 1) x * phase (-(↑(t+z) : ℤ)) x) = (W : ℂ) := by
  intro J V
  rw [window_product_coefficient]
  have oneTerm (p : ℕ) (hp : p ∈ J) :
      (∑ q ∈ V, if p+q=t+z then (((1 : ℝ)*1 : ℝ) : ℂ) else 0) = 1 := by
    have hq := (frozen_window_geometry t H W z p hz hW hp).1
    have hpt := (Finset.mem_Icc.mp hp).2
    have he (q : ℕ) : (p+q=t+z) ↔ q=t+z-p := by omega
    simp [he, show t+z-p ∈ V from hq]
  simp_rw [Finset.sum_congr rfl oneTerm]
  have size : J.card = W := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  simp [size]

private noncomputable def rowTest (t : ℕ) (E : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ z ∈ E, phase (-(↑(t+z) : ℤ)) x

-- A common Fourier model can be tested on any set of actual exceptions.
-- No continuity of a sharp frequency cutoff is needed.
open MeasureTheory in
private theorem row_test_bound (t : ℕ) (E : Finset ℕ) (G : ℝ → ℂ)
    (h : ℕ) (c T B : ℝ) (hT : 0 < T) (hB : 0 ≤ B)
    (hG : IntervalIntegrable G volume 0 1)
    (hcap : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖G x‖ ≤ B)
    (hcoeff : ∀ z ∈ E, c ≤ (∫ x in (0 : ℝ)..1,
      G x * phase (-(↑(t+z) : ℤ)) x).re) :
    c*E.card ≤ T*(∫ x in (0 : ℝ)..1, ‖G x‖) +
      (B/T^h)*(∫ x in (0 : ℝ)..1, ‖rowTest t E x‖^(h+1)) := by
  have hcont : Continuous (rowTest t E) := continuous_finsetSum E (fun z _ => continuous_phase _)
  have hpow : IntervalIntegrable (fun x => ‖rowTest t E x‖^(h+1)) volume 0 1 :=
    (hcont.norm.pow (h+1)).intervalIntegrable (μ := volume) 0 1
  have htotal : (∫ x in (0 : ℝ)..1, G x * rowTest t E x) =
      ∑ z ∈ E, ∫ x in (0 : ℝ)..1, G x * phase (-(↑(t+z) : ℤ)) x := by
    simp only [rowTest, Finset.mul_sum]
    apply intervalIntegral.integral_finsetSum
    intro z hz
    exact hG.mul_continuousOn (continuous_phase _).continuousOn
  calc
    c*E.card = ∑ _z ∈ E, c := by simp [mul_comm]
    _ ≤ ∑ z ∈ E, (∫ x in (0 : ℝ)..1, G x * phase (-(↑(t+z) : ℤ)) x).re :=
      Finset.sum_le_sum hcoeff
    _ ≤ ‖∫ x in (0 : ℝ)..1, G x * rowTest t E x‖ := by
      rw [htotal, ← Complex.re_sum]
      exact Complex.re_le_norm _
    _ ≤ ∫ x in (0 : ℝ)..1, T*‖G x‖ + (B/T^h)*‖rowTest t E x‖^(h+1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      · apply Filter.Eventually.of_forall
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2⟩
        rw [norm_mul]
        by_cases hk : ‖rowTest t E x‖ ≤ T
        · exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
            (by rw [mul_comm ‖G x‖ T]; exact le_add_of_nonneg_right (by positivity))
        · have ht : T^h ≤ ‖rowTest t E x‖^h :=
            pow_le_pow_left₀ hT.le (le_of_not_ge hk) h
          have hk' : ‖rowTest t E x‖ ≤ ‖rowTest t E x‖^(h+1)/T^h := by
            rw [le_div_iff₀ (pow_pos hT _), pow_succ, mul_comm ‖rowTest t E x‖]
            exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
          calc
            _ ≤ B*(‖rowTest t E x‖^(h+1)/T^h) :=
              mul_le_mul (hcap x hx') hk' (norm_nonneg _) hB
            _ = (B/T^h)*‖rowTest t E x‖^(h+1) := by ring
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · exact (hG.norm.const_mul _).add (hpow.const_mul _)
    _ = _ := by
      rw [intervalIntegral.integral_add (hG.norm.const_mul T) (hpow.const_mul (B/T^h)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem exists_row_test_moment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ (l t : ℕ) (E : Finset ℕ), E ⊆ digitBox b D l →
        (∫ x in (0 : ℝ)..1, ‖rowTest t E x‖^(2*h)) ≤
          ((digitBox b D l).card : ℝ)^(2*h) * ((b : ℝ)^l)^(ε-1) := by
  classical
  obtain ⟨h,hh,hm⟩ := exists_general_digit_moment b hb ε hε
  refine ⟨h,hh,?_⟩
  intro D hD hs l t E hE
  let S := digitBox b D l
  let a := fun i : S => (t : ℤ) + ((i : ℕ) : ℤ)
  let f := fun i : S => if (i : ℕ) ∈ E then (1 : ℝ) else 0
  have hf (i : S) : |f i| ≤ 1 := by by_cases hi : (i : ℕ) ∈ E <;> simp [f,hi]
  have hfilter : S.filter (fun j => j ∈ E) = E := by
    ext j
    exact ⟨fun hmem => (Finset.mem_filter.mp hmem).2, fun hj => Finset.mem_filter.mpr ⟨hE hj,hj⟩⟩
  have hpos (x : ℝ) : weightedFourier a f x = ∑ z ∈ E, phase ((t : ℤ) + z) x := by
    calc
      _ = ∑ i : S, if (i : ℕ) ∈ E then phase ((t : ℤ)+(i : ℕ)) x else 0 := by
        unfold weightedFourier
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (i : ℕ) ∈ E <;> simp [f,a,hi]
      _ = ∑ z ∈ S, if z ∈ E then phase ((t : ℤ)+z) x else 0 :=
        Finset.sum_attach S (fun z => if z ∈ E then phase ((t : ℤ)+z) x else 0)
      _ = _ := by rw [← Finset.sum_filter, hfilter]
  have hnorm (x : ℝ) : ‖rowTest t E x‖ = ‖weightedFourier a f x‖ := by
    rw [hpos]
    simp only [rowTest, Nat.cast_add, phase_neg, ← star_sum, norm_star]
  have hcard : 0 < (S.card : ℝ) := by
    dsimp [S]
    rw [digitBox_card b D (by omega) hD, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (show 0 < D.card by omega)) l
  have hbound := hm D hD hs l (t : ℤ) f hf
  change (∫ x in (0 : ℝ)..1, (‖weightedFourier a f x‖ / (S.card : ℝ))^(2*h)) ≤ _ at hbound
  simp_rw [div_pow, div_eq_mul_inv] at hbound
  rw [intervalIntegral.integral_mul_const, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hcard _)] at hbound
  simp_rw [hnorm]
  rw [mul_comm (((b : ℝ)^l)^(ε-1))] at hbound
  exact hbound

-- Choose T = M / α² in the row estimate and absorb the small- and
-- large-amplitude terms into the same counting scale M / α.
private theorem row_count_of_scaled_tests
    (h : ℕ) (hh : 0 < h) (E M α c L B U : ℝ)
    (hM : 0 < M) (hα : 0 < α) (hc : 0 < c)
    (hrow : c * E ≤ (M/α^2) * L + B / (M/α^2)^(2*h-1) * (M^(2*h)*U))
    (hlow : L ≤ c * α) (hhigh : B*U ≤ c / α^(4*h-1)) :
    E ≤ 2*M/α := by
  let n := 2*h-1
  have he₁ : 2*h = n+1 := by dsimp [n]; omega
  have he₂ : 4*h-1 = 2*n+1 := by dsimp [n]; omega
  have hsmall : (M/α^2)*L ≤ c*(M/α) := calc
    _ ≤ (M/α^2)*(c*α) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by field_simp
  have hrewrite : B/(M/α^2)^n*(M^(n+1)*U) = M*(α^2)^n*(B*U) := by
    rw [div_pow, pow_succ]
    field_simp
    ring
  have hlarge : B/(M/α^2)^(2*h-1)*(M^(2*h)*U) ≤ c*(M/α) := calc
    _ = M*(α^2)^n*(B*U) := by
      change B/(M/α^2)^n*(M^(2*h)*U) = _
      rw [he₁, hrewrite]
    _ ≤ M*(α^2)^n*(c/α^(4*h-1)) := mul_le_mul_of_nonneg_left hhigh (by positivity)
    _ = _ := by
      rw [he₂, pow_succ α (2*n), pow_mul α 2 n]
      field_simp
  apply (le_of_mul_le_mul_left (a := c) · hc)
  calc
    _ ≤ _ := hrow
    _ ≤ c*(M/α) + c*(M/α) := add_le_add hsmall hlarge
    _ = c*(2*M/α) := by ring

private def centralException (n : ℕ) : Prop := Even n ∧ ¬ HasCentralPair n

private noncomputable def frozenLogProduct (t H W : ℕ) (x : ℝ) : ℂ :=
  windowWave ((Finset.Icc (t/2+1-W) (t/2)).filter Nat.Prime) (fun p => Real.log p) x *
  windowWave ((Finset.Icc (t-t/2) (t-t/2+W+H-2)).filter Nat.Prime) (fun q => Real.log q) x

private theorem continuous_frozenLogProduct (t H W : ℕ) : Continuous (frozenLogProduct t H W) := by
  have cw (I : Finset ℕ) (w : ℕ → ℝ) : Continuous (windowWave I w) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  exact (cw _ _).mul (cw _ _)

open MeasureTheory in
private theorem frozen_defect_coefficient (t H W z : ℕ) (hz : z < H)
    (hW : W ≤ t/2) (hfit : (2*W+H)^3 ≤ t^2) (hbad : ¬ HasCentralPair (t+z))
    (model : ℝ → ℂ) (hi : IntervalIntegrable model volume 0 1) :
    (∫ x in (0 : ℝ)..1, (model x-frozenLogProduct t H W x)*phase (-(↑(t+z) : ℤ)) x) =
    ∫ x in (0 : ℝ)..1, model x*phase (-(↑(t+z) : ℤ)) x := by
  let χ := phase (-(↑(t+z) : ℤ))
  have hχ : Continuous χ := continuous_phase _
  have hM : IntervalIntegrable (fun x => model x * χ x) volume 0 1 :=
    hi.mul_continuousOn hχ.continuousOn
  have hF : IntervalIntegrable (fun x => frozenLogProduct t H W x * χ x) volume 0 1 :=
    ((continuous_frozenLogProduct t H W).mul hχ).intervalIntegrable _ _
  have hp : (∫ x in (0 : ℝ)..1, frozenLogProduct t H W x * χ x) = 0 :=
    frozen_prime_coefficient_zero t H W z hz hW hfit hbad
  change (∫ x in (0 : ℝ)..1, (model x-frozenLogProduct t H W x)*χ x) = _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hM hF, hp, sub_zero]

-- Conditions on the model apply to all even offsets in the interval.
open MeasureTheory in
private def FrozenModelBounds (t H W h : ℕ) (α U : ℝ) : Prop :=
  ∃ (model : ℝ → ℂ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
    IntervalIntegrable model volume 0 1 ∧
    (∀ z < H, Even (t+z) → c ≤ (∫ x in (0 : ℝ)..1,
       model x * phase (-(↑(t+z) : ℤ)) x).re) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ‖model x-frozenLogProduct t H W x‖ ≤ B) ∧
    (∫ x in (0 : ℝ)..1, ‖model x-frozenLogProduct t H W x‖) ≤ c*α ∧
    B*U ≤ c/α^(4*h-1)

-- Select the moment order before the digit set. After this step the hypotheses
-- concern only the frequency model of the two prime windows.
open MeasureTheory in
set_option maxHeartbeats 600000 in
private theorem central_of_frozen_models (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ (D : Finset ℕ), D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ m₀ : ℕ,
      (∀ m ≥ m₀, ∃ l ≤ m, ∀ a ∈ digitBox b D (m+1-l), b^m ≤ a*b^l →
        let t := a*b^l
        ∃ W ≤ t/2, (2*W+b^l)^3 ≤ t^2 ∧
          FrozenModelBounds t (b^l) W h (((b : ℝ)^m)^δ) (((b : ℝ)^l)^(ε-1))) →
      ∃ C : ℝ, 0 < C ∧ ∀ k,
        (((digitBox b D k).filter centralException).card : ℝ) ≤
          C*(1+((digitBox b D k).card : ℝ))^(1-δ) := by
  obtain ⟨h,hh,hmoment⟩ := exists_row_test_moment b hb ε hε
  refine ⟨h,hh,?_⟩
  intro D hD hd δ hδ hδ' m₀ models
  refine digit_box_saving_of_large_rows b D hb hD hd
    centralException δ 2 hδ hδ' (by norm_num) m₀ ?_
  intro m hm
  obtain ⟨l,hl,rows⟩ := models m hm
  refine ⟨l,hl,?_⟩
  intro a ha hat
  let t := a*b^l
  let H := b^l
  let S := digitBox b D l
  let E := S.filter fun z => centralException (t+z)
  let M : ℝ := S.card
  let α := ((b : ℝ)^m)^δ
  let U := ((b : ℝ)^l)^(ε-1)
  obtain ⟨W,hW,hfit,model,c,B,hc,hB,hi,hmain,hsup,hL,hBU⟩ := rows a ha hat
  let G := fun x => model x-frozenLogProduct t H W x
  have hiG : IntervalIntegrable G volume 0 1 :=
    hi.sub ((continuous_frozenLogProduct t H W).intervalIntegrable _ _)
  have hfloor (z : ℕ) (hz : z ∈ E) : c ≤
      (∫ x in (0 : ℝ)..1, G x * phase (-(↑(t+z) : ℤ)) x).re := by
    obtain ⟨hzS,he,hbad⟩ := Finset.mem_filter.mp hz
    have hzH : z < H := (mem_digitBox.mp hzS).1
    dsimp only [G]
    rw [frozen_defect_coefficient t H W z hzH hW hfit hbad model hi]
    exact hmain z hzH he
  have hcard : M=(D.card : ℝ)^l := by
    dsimp [M,S]
    rw [digitBox_card b D (by omega) hD, Nat.cast_pow]
  have hM : 0 < M := hcard ▸ pow_pos (by exact_mod_cast (show 0 < D.card by omega)) l
  have hα : 0 < α := Real.rpow_pos_of_pos (pow_pos (by exact_mod_cast (show 0 < b by omega)) _) _
  let T := M/α^2
  have hT : 0 < T := by dsimp [T]; positivity
  have htest := row_test_bound t E G (2*h-1) c T B hT hB hiG hsup hfloor
  rw [show 2*h-1+1=2*h by omega] at htest
  have hmom := hmoment D hD hd l t E (Finset.filter_subset _ _)
  have hbound := htest.trans (add_le_add (le_refl (T * ∫ x in (0 : ℝ)..1, ‖G x‖))
    (mul_le_mul_of_nonneg_left hmom (div_nonneg hB (pow_nonneg hT.le (2*h-1)))))
  have result := row_count_of_scaled_tests h hh E.card M α c _ B U hM hα hc hbound hL hBU
  rw [hcard] at result
  exact result

/-! ## Positive coefficients of the rational-arc model -/

section
open Finset

private theorem hard_ramanujan_floor {P n : ℕ} (hP : 0 < P) (hn : Even n) :
    (1:ℝ)/3 ≤ ∑ q ∈ Icc 1 P, (GoldbachMajorArc.coefficient q n).re := by
  classical
  let w (q : ℕ) : ℝ := if q ≤ P then 1 else 0
  have hnonneg (q : ℕ) : 0 ≤ w q := by dsimp [w]; split <;> norm_num
  have hmono (i j : ℕ) (_ : 0 < i) (hij : i ≤ j) : w j ≤ w i := by
    by_cases hj : j ≤ P
    · simp [w,hj,hij.trans hj]
    · simpa [w,hj] using hnonneg i
  have h := GoldbachMajorArc.arithmetic_floor (Q:=P) hn w hnonneg hmono
    (fun q hq => by simp [w,not_le.mpr hq])
  rw [show w 1 = 1 by exact ite_eq_left hP] at h
  apply h.trans_eq
  apply sum_congr rfl
  intro q hq
  simp [w,(mem_Icc.mp hq).2]

private theorem hard_ramanujan_norm_le_one (n q : ℕ) (hq : 0 < q) :
    ‖GoldbachMajorArc.coefficient q n‖ ≤ 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.coefficient_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => simp [GoldbachMajorArc.coefficient_one]
    | succ k =>
      cases k with
      | zero =>
        change ‖GoldbachMajorArc.coefficient (p^1) n‖ ≤ 1
        rw [pow_one,GoldbachMajorArc.coefficient_prime hp,Complex.norm_real,Real.norm_eq_abs]
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hden : 1 ≤ (p:ℝ)-1 := by linarith
        by_cases hdiv : p ∣ n
        · simp only [GoldbachMajorArc.localCoefficient,ite_eq_left hdiv,abs_of_nonneg (by positivity : 0 ≤ 1/((p:ℝ)-1))]
          exact (div_le_one (by positivity)).mpr hden
        · simp only [GoldbachMajorArc.localCoefficient,ite_eq_right hdiv,abs_neg,
            abs_of_nonneg (by positivity : 0 ≤ 1/((p:ℝ)-1)^2)]
          exact (div_le_one (by positivity)).mpr (one_le_pow₀ hden)
      | succ k => simp [GoldbachMajorArc.coefficient_higher_power hp k n]
  | coprime a b ha hb hc ia ib =>
    rw [GoldbachMajorArc.coefficient_mul (by omega) (by omega) hc, norm_mul]
    calc
      _ ≤ 1 * ‖GoldbachMajorArc.coefficient b n‖ := mul_le_mul_of_nonneg_right (ia (by omega)) (norm_nonneg _)
      _ ≤ 1 := by simpa using ib (by omega)

-- K q is the Fourier coefficient of the interval model on the q-th arc.
-- The complete interval convolution has the same value W for every q.
private theorem hard_window_model_lower {P n : ℕ} (hP : 0 < P) (hn : Even n)
    (W T : ℝ) (hW : 0 ≤ W) (K : ℕ → ℂ)
    (htail : ∀ q ∈ Icc 1 P, ‖K q - (W : ℂ)‖ ≤ T)
    (hbudget : (P : ℝ) * T ≤ W/6) :
    W/6 ≤ (∑ q ∈ Icc 1 P, GoldbachMajorArc.coefficient q n * K q).re := by
  classical
  let c := fun q => GoldbachMajorArc.coefficient q n
  have hmain := mul_le_mul_of_nonneg_right (hard_ramanujan_floor hP hn) hW
  have hdiff : (∑ q ∈ Icc 1 P, c q * K q) =
      (∑ q ∈ Icc 1 P, c q * (W : ℂ)) +
      ∑ q ∈ Icc 1 P, c q * (K q - (W : ℂ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have herr : ‖∑ q ∈ Icc 1 P, c q * (K q - (W : ℂ))‖ ≤ (P : ℝ)*T := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _q ∈ Icc 1 P, T := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hard_ramanujan_norm_le_one n q (mem_Icc.mp hq).1)
          (norm_nonneg _)).trans (by simpa using htail q hq)
      _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]
  have hreal := (abs_le.mp (Complex.abs_re_le_norm (∑ q ∈ Icc 1 P, c q * (K q - (W:ℂ))))).1
  change W/6 ≤ (∑ q ∈ Icc 1 P, c q * K q).re
  rw [hdiff,Complex.add_re,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← sum_mul]
  dsimp [c] at *
  linarith

end

private theorem window_wave_parseval (I : Finset ℕ) (w : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖windowWave I w x‖^2) = ∑ i ∈ I, (w i)^2 := by
  classical
  let a (i : I) : ℤ := (i : ℕ)
  let v (i : I) : ℝ := w i
  have hw (x : ℝ) : windowWave I w x = weightedFourier a v x := by
    unfold windowWave weightedFourier
    rw [← Finset.sum_attach I, Finset.attach_eq_univ]
  simp_rw [hw]
  have hm := weightedFourier_even_moment a v 1
  simp only [Nat.mul_one, Fin.sum_univ_one, Fin.prod_univ_one] at hm
  rw [hm, ← Finset.sum_attach I (fun i => (w i)^2), Finset.attach_eq_univ]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) I)
  intro p
  have he (q : Fin 1 → I) : a (p 0) = a (q 0) ↔ p=q := by
    constructor
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Subtype.ext
      change ((p 0 : ℕ) : ℤ) = ((q 0 : ℕ) : ℤ) at h
      exact Int.ofNat_inj.mp h
    · rintro rfl
      rfl
  simp [he, a, v, Equiv.funUnique, pow_two]

private theorem window_product_integral_le (J V : Finset ℕ) (u v : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖windowWave J u x * windowWave V v x‖) ≤
      ((∑ i ∈ J, (u i)^2) + (∑ i ∈ V, (v i)^2)) / 2 := by
  have cw (I : Finset ℕ) (w : ℕ → ℝ) : Continuous (windowWave I w) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  have hf : Continuous (fun x => ‖windowWave J u x‖^2) := (cw J u).norm.pow 2
  have hg : Continuous (fun x => ‖windowWave V v x‖^2) := (cw V v).norm.pow 2
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (‖windowWave J u x‖^2 + ‖windowWave V v x‖^2)/2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((cw J u).mul (cw V v)).norm.intervalIntegrable _ _)
        (((hf.add hg).div_const 2).intervalIntegrable _ _)
      intro x hx
      change ‖windowWave J u x * windowWave V v x‖ ≤ (‖windowWave J u x‖^2 + ‖windowWave V v x‖^2)/2
      rw [norm_mul]
      nlinarith [sq_nonneg (‖windowWave J u x‖ - ‖windowWave V v x‖)]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        window_wave_parseval, window_wave_parseval]

private theorem frozen_log_product_integral_le (t H W : ℕ)
    (hW : 0<W) (hH : H ≤ W) (hend : t-t/2+W+H-2 ≤ 2*t) :
    (∫ x in (0 : ℝ)..1, ‖frozenLogProduct t H W x‖) ≤
      2*(W : ℝ)*Real.log (2*(t : ℝ))^2 := by
  let J := (Finset.Icc (t/2+1-W) (t/2)).filter Nat.Prime
  let V := (Finset.Icc (t-t/2) (t-t/2+W+H-2)).filter Nat.Prime
  have hJ : J.card ≤ 2*W := by
    apply (Finset.card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hV : V.card ≤ 2*W := by
    apply (Finset.card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hs (I : Finset ℕ) (hcard : I.card ≤ 2*W)
      (hp : ∀ p ∈ I, p.Prime ∧ p ≤ 2*t) :
      (∑ p ∈ I, (Real.log (p : ℝ))^2) ≤ 2*(W : ℝ)*Real.log (2*(t : ℝ))^2 := calc
    _ ≤ ∑ _p ∈ I, Real.log (2*(t : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro p h
      have hpr := (hp p h).1
      apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (hp p h).2)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have e₁ := hs J hJ (fun p hp => ⟨(Finset.mem_filter.mp hp).2, by
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    omega⟩)
  have e₂ := hs V hV (fun p hp => ⟨(Finset.mem_filter.mp hp).2, by
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    omega⟩)
  exact (window_product_integral_le J V _ _).trans (by linarith only [e₁,e₂])

section
open Finset

private theorem interval_wave_off_center (l r : ℕ) (x : ℝ)
    (hx : 0 < |x|) (hhalf : |x| ≤ 1/2) :
    ‖windowWave (Finset.Icc l r) (fun _ => 1) x‖ ≤ 1 / (2*|x|) := by
  classical
  let z := phase 1 x
  have hz : ‖z‖ = 1 := norm_phase_one 1 x
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi*x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)])
  have hphase : z = Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ)) := by
    dsimp [z,phase]
    push_cast
    congr 1
    ring
  have hnorm : 4*|x| ≤ ‖z-1‖ := by
    rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      show 2*Real.pi*x/2 = Real.pi*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [abs_mul,abs_of_pos Real.pi_pos,
      show (2 / Real.pi) * (Real.pi*|x|) = 2*|x| by field_simp] at hsin
    linarith
  have hpow (p : ℕ) : phase (p : ℤ) x = z^p := by
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  by_cases hle : l ≤ r
  · have hset : Finset.Icc l r = Finset.Ico l (r+1) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    have hsum : windowWave (Finset.Icc l r) (fun _ => 1) x =
        ∑ p ∈ Finset.Ico l (r+1), z^p := by simp [windowWave,hset,hpow]
    rw [hsum, geom_sum_Ico (show z ≠ 1 by intro he; simp [he] at hnorm; linarith) (by omega),
      norm_div]
    have hn : ‖z^(r+1) - z^l‖ ≤ 2 := by simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (z^(r+1)) (z^l)
    apply (div_le_div_iff₀ (by linarith : 0 < ‖z-1‖) (by positivity : 0 < 2*|x|)).mpr
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*|x| by positivity)]
  · simp [windowWave,Finset.Icc_eq_empty_of_lt (by omega : r < l)]

private theorem tail_coefficient_periodic (J V : Finset ℕ) (n : ℕ) :
    Function.Periodic (fun x => windowWave J (fun _ => 1) x *
      windowWave V (fun _ => 1) x * phase (-(n : ℤ)) x) 1 := by
  have hphase (j : ℤ) (x : ℝ) : phase j (x+1) = phase j x := by
    unfold phase
    push_cast
    rw [show 2*Real.pi*(j:ℂ)*((x:ℂ)+1)*Complex.I =
      2*Real.pi*(j:ℂ)*(x:ℂ)*Complex.I + (j:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro x
  simp only [windowWave,hphase]

open MeasureTheory in
private theorem positive_half_tail (F : ℝ → ℂ) (hc : Continuous F) (a : ℝ)
    (ha : 0 < a) (hh : a ≤ 1/2)
    (hcap : ∀ x ∈ Set.Icc a (1/2:ℝ), ‖F x‖ ≤ x^(-2:ℤ)) :
    ‖∫ x in a..(1/2:ℝ), F x‖ ≤ 1/a := by
  have hn : (0:ℝ) ∉ Set.uIcc a (1/2) := by
    rw [Set.uIcc_of_le hh, Set.mem_Icc]
    exact fun h => ha.not_ge h.1
  have hu : ContinuousOn (fun x : ℝ => x^(-2:ℤ)) (Set.uIcc a (1/2)) :=
    (continuousOn_zpow₀ (-2:ℤ)).mono (fun x hx he => hn ((show x=0 from he) ▸ hx))
  apply (intervalIntegral.norm_integral_le_integral_norm hh).trans
  apply (intervalIntegral.integral_mono_on hh (hc.norm.intervalIntegrable _ _)
    (hu.intervalIntegrable) hcap).trans
  rw [integral_zpow (Or.inr ⟨by decide, hn⟩)]
  norm_num [one_div]
  linarith

open MeasureTheory in
private theorem hard_interval_tail (l r u v n : ℕ) (a : ℝ) (ha : 0 < a) (hh : a ≤ 1/2) :
    let F := fun x => windowWave (Finset.Icc l r) (fun _ => 1) x *
      windowWave (Finset.Icc u v) (fun _ => 1) x * phase (-(n : ℤ)) x
    ‖(∫ x in (-a)..a, F x) - (∫ x in (0:ℝ)..1, F x)‖ ≤ 2/a := by
  intro F
  have wave (L R : ℕ) : Continuous (windowWave (Finset.Icc L R) (fun _ => 1)) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_phase _)
  have hc : Continuous F := ((wave l r).mul (wave u v)).mul (continuous_phase _)
  have hperiod : (∫ x in (-(1/2):ℝ)..(1/2:ℝ), F x) = ∫ x in (0:ℝ)..1, F x := by
    have h := (tail_coefficient_periodic (Finset.Icc l r) (Finset.Icc u v) n).intervalIntegral_add_eq (-(1/2)) 0
    change (∫ x in (-(1/2):ℝ)..(-(1/2)+1:ℝ), F x) = ∫ x in (0:ℝ)..(0+1:ℝ), F x at h
    norm_num at h
    exact h
  have hboth (x : ℝ) (hx : 0 < |x|) (hx' : |x| ≤ 1/2) : ‖F x‖ ≤ (|x|)^(-2:ℤ) := by
    dsimp only [F]
    rw [norm_mul,norm_phase_one,mul_one,norm_mul]
    apply (mul_le_mul (interval_wave_off_center l r x hx hx') (interval_wave_off_center u v x hx hx')
      (norm_nonneg _) (by positivity)).trans
    rw [show (|x|)^(-2:ℤ) = (|x|^2)⁻¹ by simp]
    field_simp
    nlinarith [sq_pos_of_pos hx]
  have hp : ‖∫ x in a..(1/2:ℝ), F x‖ ≤ 1/a := positive_half_tail F hc a ha hh fun x hx => by
    have h := abs_of_pos (ha.trans_le hx.1)
    simpa only [h] using hboth x (by simpa only [h] using ha.trans_le hx.1) (by simpa only [h] using hx.2)
  have hm : ‖∫ x in (-(1/2):ℝ)..(-a), F x‖ ≤ 1/a := by
    rw [← intervalIntegral.integral_comp_neg]
    apply positive_half_tail (fun x => F (-x)) (hc.comp continuous_neg) a ha hh
    intro x hx
    have h : |-x| = x := by rw [abs_neg,abs_of_pos (ha.trans_le hx.1)]
    simpa only [h] using hboth (-x) (by simpa only [h] using ha.trans_le hx.1) (by simpa only [h] using hx.2)
  have hadd : (∫ x in (-(1/2):ℝ)..(-a), F x) + (∫ x in (-a)..a, F x) +
      (∫ x in a..(1/2:ℝ), F x) = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hperiod]
  rw [← hadd,show ∀ l m r : ℂ, m-(l+m+r) = -(l+r) by intros; ring,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hm hp).trans_eq (by ring))

-- Evaluating a complete frozen interval convolution gives W on the entire row.
private theorem frozen_window_arc_error (t H W z : ℕ) (hz : z < H) (hW : W ≤ t/2)
    (a : ℝ) (ha : 0 < a) (hh : a ≤ 1/2) :
    let J := Finset.Icc (t/2+1-W) (t/2)
    let V := Finset.Icc (t-t/2) (t-t/2+W+H-2)
    ‖(∫ x in (-a)..a, windowWave J (fun _ => 1) x * windowWave V (fun _ => 1) x *
      phase (-(↑(t+z) : ℤ)) x) - (W : ℂ)‖ ≤ 2/a := by
  have h := hard_interval_tail (t/2+1-W) (t/2) (t-t/2) (t-t/2+W+H-2) (t+z) a ha hh
  simpa only [frozen_interval_coefficient t H W z hz hW] using h
private theorem frozen_cutoff_main_lower (t H W z P Q₀ : ℕ) (hz : z < H)
    (hW : W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀) (heven : Even (t+z))
    (hsize : 12 * P^2 * Q₀ ≤ W) :
    let J := Finset.Icc (t/2+1-W) (t/2)
    let V := Finset.Icc (t-t/2) (t-t/2+W+H-2)
    let a := fun q : ℕ => 1 / ((q:ℝ)*Q₀)
    let K := fun q : ℕ => ∫ x in (-a q)..(a q),
      windowWave J (fun _ => 1) x * windowWave V (fun _ => 1) x *
        phase (-(↑(t+z) : ℤ)) x
    (W : ℝ)/6 ≤ (∑ q ∈ Finset.Icc 1 P, GoldbachMajorArc.coefficient q (t+z)*K q).re := by
  intro J V a K
  apply hard_window_model_lower hP heven (W:ℝ) (2*(P:ℝ)*Q₀) (by positivity) K
  · intro q hq
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqP : (q:ℝ) ≤ P := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
    have hprod : (2:ℝ) ≤ q*Q₀ := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
    have hapos : 0 < a q := by dsimp [a]; positivity
    have hahalf : a q ≤ 1/2 := by
      dsimp [a]
      exact one_div_le_one_div_of_le (by norm_num) hprod
    apply (frozen_window_arc_error t H W z hz hW (a q) hapos hahalf).trans
    dsimp [a]
    rw [div_div_eq_mul_div, div_one]
    nlinarith [mul_le_mul_of_nonneg_right hqP (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
  · have hsize' : 12*(P:ℝ)^2*Q₀ ≤ W := by exact_mod_cast hsize
    nlinarith
end
/-! ## Transferring the model error to an exceptional-set bound -/


-- A power saving in the window supremum pays for both the digit moment
-- and the explicitly chosen exponent in the exceptional count.
private theorem digit_model_sup_budget {X H W K c B : ℝ} {h : ℕ}
    (hh : 0 < h) (hX : 1 ≤ X) (hH : 0 < H) (hHX : H ≤ X)
    (hK : 0 ≤ K) (hWH : W ≤ K*H) (hc : 0 ≤ c)
    (hKX : K ≤ X^(1/1000 : ℝ)) (hSup : B ≤ c*W*X^(-(1/200 : ℝ))) :
    let δ := 1/(2000*(h : ℝ))
    0 < δ ∧ δ < 1 ∧ B * H^(1/1000-1 : ℝ) ≤ c/(X^δ)^(4*h-1) := by
  intro δ
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2000*h)).mpr
    linarith
  refine ⟨hδ,hδ1,?_⟩
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hn : ((4*h-1 : ℕ):ℝ) ≤ 4*(h:ℝ) := by exact_mod_cast (Nat.sub_le (4*h) 1)
  have hexp : δ*((4*h-1:ℕ):ℝ) ≤ 1/500 := calc
    _ ≤ δ*(4*(h:ℝ)) := mul_le_mul_of_nonneg_left hn hδ.le
    _ = _ := by dsimp [δ]; field_simp; ring
  have hpow : (X^δ)^(4*h-1) ≤ X^(1/500:ℝ) := by
    rw [← Real.rpow_mul_natCast hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX hexp
  have hcancel : H*H^(1/1000-1:ℝ) = H^(1/1000:ℝ) := by
    rw [Real.rpow_sub hH, Real.rpow_one]
    field_simp
  apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hX0 _) _)).mpr
  calc
    _ ≤ c*(K*H)*X^(-(1/200:ℝ))*H^(1/1000-1:ℝ)*X^(1/500:ℝ) := by
      apply mul_le_mul _ hpow (pow_nonneg (Real.rpow_nonneg hX0.le _) _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hH.le _)
      exact hSup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWH hc)
        (Real.rpow_nonneg hX0.le _))
    _ = c*(K*H^(1/1000:ℝ)*X^(-(1/200:ℝ))*X^(1/500:ℝ)) := by
      rw [← hcancel]
      ring
    _ ≤ c*(X^(1/1000:ℝ)*X^(1/1000:ℝ)*X^(-(1/200:ℝ))*X^(1/500:ℝ)) := by
      gcongr

    _ ≤ c := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      exact mul_le_of_le_one_right hc (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num))

-- A fixed power of the logarithm fits the low-frequency integral budget
-- for any positive choice of the exponent.
open Filter in
private theorem digit_model_log_budget (K p δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (c L : ℝ), 0 ≤ c → L ≤ c*K*(Real.log X)^p → L ≤ c*X^δ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop p hδ).bound (show 0<K⁻¹ by positivity)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ)] with X h hX
  intro c L hc hL
  have hlog := Real.log_nonneg hX
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)] at h
  have hmul := mul_le_mul_of_nonneg_left h hK.le
  rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul
  exact hL.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc)

-- All constants and log powers are fixed before the scale and the row.
open Filter in
private theorem frozen_model_budgets_eventually (h : ℕ) (hh : 0 < h) (K A p : ℝ)
    (hK : 0 ≤ K) (hA : 0 < A) :
    let δ := 1/(2000*(h : ℝ))
    ∀ᶠ X : ℝ in atTop, ∀ (H W c B L : ℝ),
      0 < H → H ≤ X → 0 ≤ W → W ≤ K*H → 0 ≤ c →
      L ≤ c*A*(Real.log X)^p →
      B ≤ c*W*A*(Real.log X)^p*X^(-(1/100:ℝ)) →
      L ≤ c*X^δ ∧ B*H^(1/1000-1:ℝ) ≤ c/(X^δ)^(4*h-1) := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hratio := (tendsto_rpow_atTop (by norm_num : 0 < (1/1000:ℝ))).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop (1:ℝ),hratio, digit_model_log_budget A p δ hA hδ,
    digit_model_log_budget A p (1/200) hA (by norm_num)] with X hX hKX hLLog hBLog
  intro H W c B L hH hHX hW hWH hc hL hSup
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hcut : B ≤ c*W*X^(-(1/200:ℝ)) := calc
    B ≤ _ := hSup
    _ ≤ c*W*X^(1/200:ℝ)*X^(-(1/100:ℝ)) := mul_le_mul_of_nonneg_right
      (hBLog _ _ (mul_nonneg hc hW) le_rfl) (Real.rpow_nonneg hX0.le _)
    _ = _ := by rw [mul_assoc (c*W), ← Real.rpow_add hX0]; norm_num
  exact ⟨hLLog c L hc hL, (digit_model_sup_budget hh hX hH hHX hK hWH hc hKX hcut).2.2⟩

section
open MeasureTheory

private def arcPacket (v : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Set.Iic v).indicator f (toIocMod (show (0:ℝ)<1 by norm_num) (-v) x)

private theorem arcPacket_periodic (v : ℝ) (f : ℝ → ℂ) : Function.Periodic (arcPacket v f) 1 := by
  intro x
  simp [arcPacket, toIocMod_add_right]

private theorem arcPacket_interval (v : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (arcPacket v f) volume a b := by
  apply (arcPacket_periodic v f).intervalIntegrable (t := -v) one_ne_zero _ a b
  have hi := hf.intervalIntegrable (μ := volume) (-v) (-v+1)
  have hind : IntervalIntegrable ((Set.Iic v).indicator f) volume (-v) (-v+1) :=
    ⟨hi.1.indicator measurableSet_Iic, hi.2.indicator measurableSet_Iic⟩
  apply hind.congr
  intro x hx
  rw [Set.uIoc_of_le (by linarith)] at hx
  simp [arcPacket, (toIocMod_eq_self zero_lt_one).mpr hx]

private theorem packet_phase_add (z : ℤ) (a x : ℝ) :
    phase z (a+x) = phase z a * phase z x := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem packet_phase_periodic (z : ℤ) : Function.Periodic (phase z) 1 := by
  intro x
  rw [packet_phase_add]
  have hz : phase z 1 = 1 := by
    unfold phase
    push_cast
    rw [show 2 * (Real.pi : ℂ) * (z:ℂ) * 1 * Complex.I =
      (z:ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hz, mul_one]

private theorem translated_arc_coefficient (v c : ℝ) (hv : 0≤v) (hwidth : v≤1/2)
    (f : ℝ → ℂ) (z : ℤ) :
    (∫ x in (0:ℝ)..1, arcPacket v f (x-c) * phase z x) =
      phase z c * ∫ x in -v..v, f x * phase z x := by
  let G := fun x => arcPacket v f x * phase z x
  have hp : Function.Periodic G 1 := (arcPacket_periodic _ _).mul (packet_phase_periodic _)
  have he (x : ℝ) : arcPacket v f (x-c) * phase z x = phase z c * G (x-c) := by
    dsimp [G]
    have h := packet_phase_add z c (x-c)
    rw [show c+(x-c)=x by ring] at h
    rw [h]
    ring
  have hperiod := hp.intervalIntegral_add_eq (-c) (-v)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  congr 1
  rw [zero_sub, show 1-c = -c+1 by ring, hperiod]
  calc
    _ = ∫ x in -v..-v+1, (Set.Iic v).indicator (fun x => f x * phase z x) x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      have hmem : x ∈ Set.Ioc (-v) (-v+1) := ⟨hx.1,hx.2.le⟩
      simp only [G, arcPacket, (toIocMod_eq_self zero_lt_one).mpr hmem]
      by_cases h : x ∈ Set.Iic v <;> simp [Set.indicator, h]
    _ = _ := intervalIntegral.integral_indicator (show v ∈ Set.Icc (-v) (-v+1) by
      constructor <;> linarith)

private def rationalArcPacket (v : ℕ → ℝ) (f : ℝ → ℂ) (q a : ℕ) (x : ℝ) : ℂ :=
  (GoldbachMajorArc.unitMean q a)^2 * arcPacket (v q) f (x-(a:ℝ)/q)

private theorem rationalArcPacket_interval (v : ℕ → ℝ) (f : ℝ → ℂ) (hf : Continuous f) (q a : ℕ) :
    IntervalIntegrable (rationalArcPacket v f q a) volume 0 1 := by
  let c : ℝ := (a:ℝ)/q
  have ht := (arcPacket_interval (v q) f hf (0-c) (1-c)).comp_sub_right c
  change IntervalIntegrable (fun x : ℝ => (GoldbachMajorArc.unitMean q a)^2 * arcPacket (v q) f (x-c)) volume 0 1
  simpa only [sub_add_cancel] using ht.const_mul ((GoldbachMajorArc.unitMean q a)^2)

private theorem rationalArcPacket_coefficient (v : ℕ → ℝ) (f : ℝ → ℂ) (q a n : ℕ)
    (hv : 0 ≤ v q) (hwidth : v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, rationalArcPacket v f q a x * phase (-(n:ℤ)) x) =
    ((GoldbachMajorArc.unitMean q a)^2 *
      GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q))) *
      ∫ β in -(v q)..v q, f β * phase (-(n:ℤ)) β := by
  have hp : phase (-(n:ℤ)) ((a:ℝ)/q) = GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q)) := by
    unfold phase GoldbachMajorArc.phase
    push_cast
    congr 1
    ring
  unfold rationalArcPacket
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, translated_arc_coefficient _ _ hv hwidth, hp]

private def hardArcPacketModel (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    rationalArcPacket v f q a

private theorem hardArcPacketModel_interval (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IntervalIntegrable (hardArcPacketModel P v f) volume 0 1 :=
  IntervalIntegrable.sum _ (fun q _ => IntervalIntegrable.sum _
    (fun a _ => rationalArcPacket_interval v f hf q a))

private theorem hardArcPacketModel_coefficient (P n : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, hardArcPacketModel P v f x * phase (-(n:ℤ)) x) =
      ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ((GoldbachMajorArc.unitMean q a)^2 *
          GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q))) *
          ∫ β in -(v q)..v q, f β * phase (-(n:ℤ)) β := by
  classical
  let z := -(n:ℤ)
  have hi (q a : ℕ) : IntervalIntegrable (fun x => rationalArcPacket v f q a x * phase z x)
      volume 0 1 := (rationalArcPacket_interval v f hf q a).mul_continuousOn
        (continuous_phase z).continuousOn
  simp only [hardArcPacketModel, Finset.sum_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi q a)]
    apply Finset.sum_congr rfl
    intro a _
    exact rationalArcPacket_coefficient v f q a n (hv q hq).1 (hv q hq).2
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hi q a).1),
      integrable_finsetSum _ (fun a _ => (hi q a).2)⟩
end

-- A statement about the two prime windows only. No digit set or exceptional count occurs here.
open MeasureTheory in
private def HasWindowApproximation (b : ℕ) : Prop :=
  ∃ (A p : ℝ) (m₀ : ℕ), 0 < A ∧ ∀ m ≥ m₀, ∀ l ≤ m, ∀ t : ℕ, b^m ≤ t → t < b^(m+1) →
    let X := (b:ℝ)^m
    let H := b^l
    let x := t/2
    let y := (x:ℝ)^(2/3:ℝ)
    let W := ⌊(2/3:ℝ)*y⌋₊
    1 ≤ W → W ≤ x → y/2 ≤ W → (W:ℝ) ≤ (2/3:ℝ)*y → W ≤ b^7*H → H ≤ W → (2*W+H)^3 ≤ t^2 →
    ∃ (model : ℝ → ℂ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
      IntervalIntegrable model volume 0 1 ∧
      (∀ z < H, Even (t+z) →
        c ≤ (∫ u in (0 : ℝ)..1, model u * phase (-(↑(t+z) : ℤ)) u).re) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ‖model u-frozenLogProduct t H W u‖ ≤ B) ∧
      (∫ u in (0 : ℝ)..1, ‖model u-frozenLogProduct t H W u‖) ≤ c*A*(Real.log X)^p ∧
      B ≤ c*W*A*(Real.log X)^p*X^(-(1/100:ℝ))

-- The exponent is chosen before the digit set, using just the base-dependent moment.
open Filter MeasureTheory in
private theorem central_of_window_approximation (b : ℕ) (hb : 2 ≤ b)
    (hApprox : HasWindowApproximation b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∀ k,
        (((digitBox b D k).filter centralException).card : ℝ) ≤
          C*(1+((digitBox b D k).card : ℝ))^(1-δ) := by
  obtain ⟨A,p,m₀,hA,happrox⟩ := hApprox
  obtain ⟨h,hh,hclose⟩ := central_of_frozen_models b hb (1/1000) (by norm_num)
  let δ : ℝ := 1/(2000*(h:ℝ))
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2000*(h:ℝ))).mpr
    linarith
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hgrowth := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hscale := frozen_model_budgets_eventually h hh ((b:ℝ)^7) A p (by positivity) hA
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.1 (hgrowth.eventually hscale)
  refine ⟨δ,hδ,hδ',?_⟩
  intro D hD hd
  apply hclose D hD hd δ hδ hδ' (max 12 (max m₀ m₁))
  intro m hm
  have h12 : 12 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₁' : m₁ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  obtain ⟨l,hl,hwin⟩ := central_windows_on_digit_layer b m hb h12
  refine ⟨l,hl,?_⟩
  intro a ha hat t
  have ht : t < b^(m+1) := calc
    t < b^(m+1-l)*b^l := Nat.mul_lt_mul_of_pos_right (mem_digitBox.mp ha).1 (pow_pos (by omega) l)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  let W := ⌊(2/3:ℝ)*((t/2:ℕ):ℝ)^(2/3:ℝ)⌋₊
  obtain ⟨hWone,hWx,hWlow,hWup,hWH,hHW,hcube⟩ := hwin t hat ht
  obtain ⟨model,c,B,hc,hB,hint,hfloor,hbound,hL,hSup⟩ :=
    happrox m hm₀ l hl t hat ht hWone hWx hWlow hWup hWH hHW hcube
  have hsize : (W:ℝ) ≤ (b:ℝ)^7*(b:ℝ)^l := by exact_mod_cast hWH
  have hbudget := hm₁ m hm₁' ((b:ℝ)^l) (W:ℝ) c B
    (∫ u in (0:ℝ)..1, ‖model u-frozenLogProduct t (b^l) W u‖)
    (pow_pos (zero_lt_one.trans hb') _) (pow_le_pow_right₀ hb'.le hl) (Nat.cast_nonneg W)
    hsize hc.le hL hSup
  exact ⟨W,hWx,hcube,model,c,B,hc,hB,hint,hfloor,hbound,hbudget.1,hbudget.2⟩

section
open Finset

private theorem unit_ramanujan_norm_le {q : ℕ} (hq : 0 < q) :
    ‖GoldbachMajorArc.ram q 1‖ ≤ 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.ram_one]
  | prime_pow p j hp hj =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hpow (i : ℕ) : ¬p ^ (i + 1) ∣ 1 :=
      fun h => hp.not_dvd_one ((dvd_pow_self p (Nat.succ_ne_zero i)).trans h)
    rw [GoldbachMajorArc.ram_primePower p k 1 hp, ite_eq_right (hpow k)]
    cases k with
    | zero => simp
    | succ m => simp [hpow m]
  | coprime a b ha hb hc ia ib =>
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) hc, norm_mul]
    exact (mul_le_mul_of_nonneg_right (ia (by omega)) (norm_nonneg _)).trans
      (by simpa using ib (by omega))

private theorem reduced_center_mean_norm_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  rw [GoldbachMajorArc.unitMean_eq_ram ha, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (unit_ramanujan_norm_le hq) (Nat.cast_nonneg _)

private theorem reduced_center_square_mass (P : ℕ) :
    (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖ ^ 2) ≤ (1 + Real.log P)^2 := by
  refine le_trans (sum_le_sum fun q hq => ?_) (ShortAP.sum_inv_totient_le P)
  have hpos := (mem_Icc.mp hq).1
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hcard : ((range q).filter fun a => a.Coprime q).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (by ext a; simp [Nat.coprime_comm])
  calc
    _ ≤ ∑ _a ∈ (range q).filter (fun a => a.Coprime q), (1 / (q.totient : ℝ))^2 :=
      sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _)
        (reduced_center_mean_norm_le hpos (mem_filter.mp ha).2) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hcard]; field_simp
end

section
open Finset MeasureTheory

private theorem translated_arc_integral_norm (v c : ℝ) (hv : 0≤v) (hwidth : v≤1/2)
    (f : ℝ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖arcPacket v f (x-c)‖) = ∫ β in -v..v, ‖f β‖ := by
  have h (x : ℝ) :
      arcPacket v (fun β => (‖f β‖ : ℂ)) x = (‖arcPacket v f x‖ : ℂ) := by
    unfold arcPacket
    by_cases hx : toIocMod (show (0:ℝ)<1 by norm_num) (-v) x ∈ Set.Iic v <;> simp [hx]
  apply Complex.ofReal_injective
  simpa only [phase, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, mul_one, h, intervalIntegral.integral_ofReal] using
    translated_arc_coefficient v c hv hwidth (fun β => (‖f β‖ : ℂ)) 0

private theorem hard_arc_integral_norm_le (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v f x‖) ≤
      ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖GoldbachMajorArc.unitMean q a‖^2 * ∫ β in -(v q)..v q, ‖f β‖ := by
  classical
  let A q := (Finset.range q).filter (fun a => a.Coprime q)
  let m q a x := ‖rationalArcPacket v f q a x‖
  have hi (q a : ℕ) : IntervalIntegrable (m q a) volume 0 1 :=
    (rationalArcPacket_interval v f hf q a).norm
  have hs (q : ℕ) : IntervalIntegrable (fun x => ∑ a ∈ A q, m q a x) volume 0 1 :=
    ⟨integrable_finsetSum _ (fun a _ => (hi q a).1), integrable_finsetSum _ (fun a _ => (hi q a).2)⟩
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ A q, m q a x := by
      apply intervalIntegral.integral_mono_on zero_le_one (hardArcPacketModel_interval P v f hf).norm
        ⟨integrable_finsetSum _ (fun q _ => (hs q).1), integrable_finsetSum _ (fun q _ => (hs q).2)⟩
      intro x hx
      simp only [hardArcPacketModel, Finset.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q _ => norm_sum_le _ _))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => hs q)]
      apply Finset.sum_congr rfl
      intro q hq
      rw [intervalIntegral.integral_finsetSum (fun a _ => hi q a)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [m, rationalArcPacket, norm_mul, norm_pow, intervalIntegral.integral_const_mul,
        translated_arc_integral_norm _ _ (hv q hq).1 (hv q hq).2]

private theorem hard_window_model_norm_le (P : ℕ) (v : ℕ → ℝ) (J V : Finset ℕ)
    (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2)
    (S : ℝ) (hS : (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖^2) ≤ S) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v
      (fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β) x‖) ≤
    S * (((J.card : ℝ) + V.card)/2) := by
  classical
  let F := fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β
  have cw (I : Finset ℕ) : Continuous (windowWave I (fun _ => 1)) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  have hf : Continuous F := (cw J).mul (cw V)
  have periodic_wave (I : Finset ℕ) : Function.Periodic (windowWave I (fun _ => 1)) 1 := by
    intro x
    apply Finset.sum_congr rfl
    intro p _
    rw [packet_phase_periodic (p:ℤ) x]
  have pf : Function.Periodic F 1 := (periodic_wave J).mul (periodic_wave V)
  have pn : Function.Periodic (fun x => ‖F x‖) 1 := fun x => congrArg norm (pf x)
  have he (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      (∫ β in -(v q)..v q, ‖F β‖) ≤ ((J.card : ℝ) + V.card)/2 := calc
    _ ≤ ∫ β in (-(1/2):ℝ)..1/2, ‖F β‖ :=
        intervalIntegral.integral_mono_interval (neg_le_neg (hv q hq).2) (by linarith [(hv q hq).1])
          (hv q hq).2 (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hf.norm.intervalIntegrable _ _)
    _ = ∫ β in (0:ℝ)..1, ‖F β‖ := by
      convert pn.intervalIntegral_add_eq (-(1/2)) 0 using 1 <;> norm_num
    _ ≤ _ := by simpa [F] using (window_product_integral_le J V (fun _ => 1) (fun _ => 1))
  apply (hard_arc_integral_norm_le P v F hf hv).trans
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖^2 * (((J.card : ℝ) + V.card)/2) :=
      Finset.sum_le_sum (fun q hq => Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (he q hq) (sq_nonneg _)))
    _ ≤ _ := by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
private theorem hard_window_model_norm_log (P : ℕ) (v : ℕ → ℝ) (J V : Finset ℕ)
    (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v
      (fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β) x‖) ≤
    (1 + Real.log P)^2 * (((J.card : ℝ) + V.card)/2) :=
  hard_window_model_norm_le P v J V hv _ (reduced_center_square_mass P)
end

section
open MeasureTheory

private def frozenWindowKernel (t H W : ℕ) (u : ℝ) : ℂ :=
  windowWave (Finset.Icc (t/2+1-W) (t/2)) (fun _ => 1) u *
    windowWave (Finset.Icc (t-t/2) (t-t/2+W+H-2)) (fun _ => 1) u

private theorem frozenWindowKernel_continuous (t H W : ℕ) : Continuous (frozenWindowKernel t H W) := by
  have cw (I : Finset ℕ) : Continuous (windowWave I (fun _ => 1)) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  exact (cw _).mul (cw _)

private def frozenCutoffModel (t H W P Q₀ : ℕ) : ℝ → ℂ :=
  hardArcPacketModel P (fun q => 1 / ((q:ℝ)*Q₀)) (frozenWindowKernel t H W)

private theorem frozen_cutoff_integrable (t H W P Q₀ : ℕ) :
    IntervalIntegrable (frozenCutoffModel t H W P Q₀) volume 0 1 :=
  hardArcPacketModel_interval _ _ _ (frozenWindowKernel_continuous ..)

private theorem frozen_cutoff_coefficient_lower (t H W z P Q₀ : ℕ) (hz : z < H)
    (hW : W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀) (heven : Even (t+z))
    (hsize : 12*P^2*Q₀ ≤ W) :
    (W:ℝ)/6 ≤ (∫ u in (0:ℝ)..1, frozenCutoffModel t H W P Q₀ u *
      phase (-(↑(t+z) : ℤ)) u).re := by
  unfold frozenCutoffModel
  rw [hardArcPacketModel_coefficient _ _ _ _ (frozenWindowKernel_continuous ..)]
  · simp_rw [← Finset.sum_mul, GoldbachMajorArc.sum_centers_eq_coefficient]
    exact frozen_cutoff_main_lower t H W z P Q₀ hz hW hP hQ heven hsize
  · intro q hq
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
    have h2 : (2:ℝ) ≤ q*Q₀ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2⟩

private theorem frozenWindowKernel_size (t H W : ℕ) (hW : 0 < W) (hH : H ≤ W) :
    (((Finset.Icc (t/2+1-W) (t/2)).card : ℝ) + (Finset.Icc (t-t/2) (t-t/2+W+H-2)).card)/2 ≤ 2*(W:ℝ) := by
  simp only [Nat.card_Icc]
  have hJ : t / 2 + 1 - (t / 2 + 1 - W) ≤ 2*W := by omega
  have hV : t - t / 2 + W + H - 2 + 1 - (t - t / 2) ≤ 2*W := by omega
  have j : ((t / 2 + 1 - (t / 2 + 1 - W) : ℕ):ℝ) ≤ 2*(W:ℝ) := by exact_mod_cast hJ
  have v : ((t - t / 2 + W + H - 2 + 1 - (t - t / 2) : ℕ):ℝ) ≤ 2*(W:ℝ) := by exact_mod_cast hV
  linarith

private theorem frozen_cutoff_bounds (t H W P Q₀ : ℕ)
    (hW : 0 < W) (hH : H ≤ W) (hWx : W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀)
    (hsize : 12*P^2*Q₀ ≤ W) :
    IntervalIntegrable (frozenCutoffModel t H W P Q₀) volume 0 1 ∧
    (∀ z < H, Even (t+z) → (W:ℝ)/6 ≤ (∫ u in (0:ℝ)..1,
      frozenCutoffModel t H W P Q₀ u * phase (-(↑(t+z) : ℤ)) u).re) ∧
    (∫ u in (0:ℝ)..1, ‖frozenCutoffModel t H W P Q₀ u-frozenLogProduct t H W u‖) ≤
      2*(W:ℝ)*((1+Real.log P)^2+Real.log (2*(t:ℝ))^2) := by
  have hm := frozen_cutoff_integrable t H W P Q₀
  refine ⟨hm, fun z hz he => frozen_cutoff_coefficient_lower t H W z P Q₀ hz hWx hP hQ he hsize, ?_⟩
  let model := frozenCutoffModel t H W P Q₀
  let prime := frozenLogProduct t H W
  have hp : IntervalIntegrable prime volume 0 1 := (continuous_frozenLogProduct ..).intervalIntegrable _ _
  have hmodel : (∫ u in (0:ℝ)..1, ‖model u‖) ≤ (1+Real.log P)^2*(2*(W:ℝ)) := by
    apply (hard_window_model_norm_log P _ _ _ ?_).trans
    · exact mul_le_mul_of_nonneg_left (frozenWindowKernel_size t H W hW hH) (sq_nonneg _)
    · intro q hq
      have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
      have h2 : (2:ℝ) ≤ q*Q₀ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
      exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2⟩
  have hprime := frozen_log_product_integral_le t H W hW hH (by omega)
  change (∫ u in (0:ℝ)..1, ‖model u-prime u‖) ≤ _
  calc
    _ ≤ ∫ u in (0:ℝ)..1, ‖model u‖+‖prime u‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hm.sub hp).norm (hm.norm.add hp.norm)
      exact fun u _ => norm_sub_le _ _
    _ = (∫ u in (0:ℝ)..1, ‖model u‖)+(∫ u in (0:ℝ)..1, ‖prime u‖) :=
      intervalIntegral.integral_add hm.norm hp.norm
    _ ≤ _ := by dsimp [prime] at *; linarith only [hmodel,hprime]
end

-- The choice of rational cutoffs and the global supremum are the only analytic inputs.
private def HasWindowSupApproximation (b : ℕ) : Prop :=
  ∃ (A p : ℝ) (m₀ : ℕ), 0 < A ∧ ∀ m ≥ m₀, ∀ l ≤ m, ∀ t : ℕ, b^m ≤ t → t < b^(m+1) →
    let X := (b:ℝ)^m
    let H := b^l
    let x := t/2
    let y := (x:ℝ)^(2/3:ℝ)
    let W := ⌊(2/3:ℝ)*y⌋₊
    1 ≤ W → W ≤ x → y/2 ≤ W → (W:ℝ) ≤ (2/3:ℝ)*y → W ≤ b^7*H → H ≤ W → (2*W+H)^3 ≤ t^2 →
    ∃ P Q₀ : ℕ, 0 < P ∧ 2 ≤ Q₀ ∧ 12*P^2*Q₀ ≤ W ∧ P ≤ t ∧
      ∀ u ∈ Set.Icc (0:ℝ) 1, ‖frozenCutoffModel t H W P Q₀ u-frozenLogProduct t H W u‖ ≤
        A*(W:ℝ)^2*(Real.log X)^p*X^(-(1/100:ℝ))

open MeasureTheory Filter in
private theorem window_approximation_of_cutoff_sup (b : ℕ) (hb : 2 ≤ b)
    (hsup : HasWindowSupApproximation b) : HasWindowApproximation b := by
  obtain ⟨A,p,m₀,hA,hSup⟩ := hsup
  let J := 2+Real.log (2*(b:ℝ))
  let A' := 6*A+24*J^2
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hlogb := Real.log_nonneg (show 1 ≤ 2*(b:ℝ) by linarith)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hflat := (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb')).eventually_ge_atTop 1
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp hflat
  refine ⟨A',max 2 p,max m₀ m₁,hA',?_⟩
  intro m hm l hl t ht ht' X H x y W hone hWx hwlo hwup hratio hHW hcube
  have hlogX : 1 ≤ Real.log X := hm₁ m ((le_max_right _ _).trans hm)
  have hX : 0 < X := pow_pos (zero_lt_one.trans hb') _
  have hW0 : 0 < (W:ℝ) := by exact_mod_cast hone
  obtain ⟨P,Q₀,hP,hQ,hsz,hPt,hbound⟩ :=
    hSup m ((le_max_left _ _).trans hm) l hl t ht ht' hone hWx hwlo hwup hratio hHW hcube
  obtain ⟨hint,hfloor,hintNorm⟩ := frozen_cutoff_bounds t H W P Q₀ hone hHW hWx hP hQ hsz
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have htP : (P:ℝ) ≤ t := by exact_mod_cast hPt
  have htx : (t:ℝ) ≤ (b:ℝ)*X := by
    dsimp [X]
    rw [← pow_succ']
    exact_mod_cast ht'.le
  have hlogt : Real.log (2*(t:ℝ)) ≤ Real.log (2*(b:ℝ))+Real.log X := by
    rw [← Real.log_mul (by positivity : (2*(b:ℝ)) ≠ 0) hX.ne']
    apply Real.log_le_log (by linarith)
    linarith
  have hlogP : Real.log (P:ℝ) ≤ Real.log (2*(t:ℝ)) := Real.log_le_log hP' (by linarith)
  have hlogt' : 1 + Real.log (2*(t:ℝ)) ≤ J * Real.log X := by
    dsimp [J]
    nlinarith only [hlogt,hlogX,mul_nonneg hlogb (sub_nonneg.mpr hlogX)]
  have hsq₁ : (1+Real.log (P:ℝ))^2 ≤ (J*Real.log X)^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hP1]) (by linarith) _
  have hsq₂ : (Real.log (2*(t:ℝ)))^2 ≤ (J*Real.log X)^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (by linarith) _
  have hsum : (1+Real.log (P:ℝ))^2+(Real.log (2*(t:ℝ)))^2 ≤ 2*J^2*(Real.log X)^2 := by
    rw [mul_pow] at hsq₁ hsq₂
    linarith
  have h2 : (Real.log X)^2 ≤ (Real.log X)^(max 2 p) := by
    convert Real.rpow_le_rpow_of_exponent_le hlogX (le_max_left (2:ℝ) p) using 1
    norm_num
  have hp : (Real.log X)^p ≤ (Real.log X)^(max 2 p) :=
    Real.rpow_le_rpow_of_exponent_le hlogX (le_max_right _ _)
  have hLconst : 2*(W:ℝ)*(2*J^2) ≤ (W/6:ℝ)*A' := by
    dsimp [A']
    nlinarith only [mul_nonneg hW0.le hA.le]
  have hBconst : A*(W:ℝ)^2 ≤ (W/6:ℝ)*W*A' := by
    dsimp [A']
    nlinarith only [mul_nonneg (sq_nonneg (W:ℝ)) (sq_nonneg J)]
  refine ⟨frozenCutoffModel t H W P Q₀,(W:ℝ)/6,
    A*(W:ℝ)^2*(Real.log X)^p*X^(-(1/100:ℝ)),by positivity,by positivity,hint,hfloor,hbound,?_,?_⟩
  · apply hintNorm.trans
    calc
      _ ≤ 2*(W:ℝ)*(2*J^2*(Real.log X)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul hLconst h2 (sq_nonneg _) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX.le _)
    exact mul_le_mul hBconst hp (Real.rpow_nonneg (zero_le_one.trans hlogX) _) (by positivity)

private theorem central_of_window_sup_approximation (b : ℕ) (hb : 2 ≤ b)
    (hsup : HasWindowSupApproximation b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∀ k,
        (((digitBox b D k).filter centralException).card : ℝ) ≤
          C*(1+((digitBox b D k).card : ℝ))^(1-δ) :=
  central_of_window_approximation b hb (window_approximation_of_cutoff_sup b hb hsup)

-- A fixed base admits only finitely many digit alphabets. This moves the
-- multiplicative constant before the alphabet without weakening the exponent.
private theorem uniform_digit_exception_constant (b : ℕ)
    (E : Finset ℕ → ℕ → ℝ) (size : Finset ℕ → ℕ → ℕ)
    (hlocal : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∀ k, E D k ≤ C*(1+(size D k : ℝ))^(1-δ)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ k, E D k ≤ C*(1+(size D k : ℝ))^(1-δ) := by
  classical
  obtain ⟨δ, hδ, hδ', h⟩ := hlocal
  let T := (Finset.range b).powerset.filter (fun D => 2 ≤ D.card)
  have hT (D : T) := Finset.mem_filter.mp D.property
  have ex (D : T) := h D (Finset.mem_powerset.mp (hT D).1) (hT D).2
  choose C hC hcount using ex
  have hc : 0 ≤ ∑ i : T, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨δ, 1+∑ i : T, C i, hδ, hδ', by linarith, ?_⟩
  intro D hD hd k
  let i : T := ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD,hd⟩⟩
  have hle : C i ≤ ∑ j : T, C j :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  apply (hcount i k).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem central_uniform_of_window_sup (b : ℕ) (hb : 2 ≤ b)
    (hsup : HasWindowSupApproximation b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)
      ((S.filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ p+q=n ∧ (p.dist q)^3 ≤ n^2)).card : ℝ) ≤
        C*(1+(S.card : ℝ))^(1-δ) := by
  classical
  have hlocal := central_of_window_sup_approximation b hb hsup
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := uniform_digit_exception_constant b
    (fun D k => (((digitBox b D k).filter centralException).card : ℝ))
    (fun D k => (digitBox b D k).card) hlocal
  refine ⟨δ,C,hδ,hδ',hC,?_⟩
  intro D hD hd k
  have e : (digitBox b D k).filter centralException = (digitBox b D k).filter
      (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ p+q=n ∧ (p.dist q)^3 ≤ n^2) := by
    ext n
    simp only [Finset.mem_filter, centralException, HasCentralPair]
  have hn := h D hD hd k
  rw [e] at hn
  simpa only [digitBox] using hn

/-!
### The short prime windows under the Dirichlet critical-line hypothesis

The frequency estimates below use the conditional contour bounds of GrhProgressionError
and the compact-weight inversion formula of GmSmoothedExplicitFormula. The prime-power
and endpoint errors are paid before summing over characters. Shifting the contour for
each smoothed character sum to real part 13/25 leaves the principal pole. Removing the
central oscillation keeps two derivatives of the remaining weight small enough to sum
over the characters and still save a fixed power. The concrete rational arcs cover
the remaining frequency cases by Dirichlet approximation.
-/

namespace GrhScale
open Filter

noncomputable def major (X : ℝ) : ℕ := ⌊X ^ (1 / 48 : ℝ)⌋₊
noncomputable def width (X : ℝ) : ℕ := ⌊X ^ (5 / 16 : ℝ)⌋₊
noncomputable def dirichlet (X : ℝ) : ℕ := ⌊X ^ (2 / 9 : ℝ)⌋₊

private theorem absorb_power (C a b : ℝ) (hab : a < b) :
    ∀ᶠ X : ℝ in atTop, C * X ^ a ≤ X ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C] with X hX hC
  calc
    C * X ^ a ≤ X ^ (b - a) * X ^ a := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = X ^ b := by rw [← Real.rpow_add hX, sub_add_cancel]

/-- Converts the parent's lower width bound at the natural midpoint into a
lower bound in terms of the row scale, including odd endpoints. -/
theorem lower_window {X : ℝ} {t W : ℕ} (hX : 4 ≤ X) (hXt : X ≤ t)
    (hW : ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ W) :
    X ^ (2 / 3 : ℝ) ≤ 8 * (W : ℝ) := by
  have ht : 4 ≤ t := by exact_mod_cast (hX.trans hXt)
  have ht4 : t ≤ 4 * (t / 2) := by omega
  have hx : X ≤ 4 * ((t / 2 : ℕ) : ℝ) := hXt.trans (by exact_mod_cast ht4)
  have h4 : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : (2 / 3 : ℝ) ≤ 1))
  calc
    _ ≤ (4 * ((t / 2 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hx (by norm_num)
    _ = (4 : ℝ) ^ (2 / 3 : ℝ) * ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
      Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 4 * ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ _ := by linarith

/-- The endpoints of the two minor-arc branches: the low-denominator geometric
sum costs at most this power, and a denominator above the cutoff exceeds the
unrounded power itself. -/
theorem minor_scales {X : ℝ} (hX : 0 < X) :
    (major X : ℝ) * width X ≤ X ^ (1 / 3 : ℝ) ∧
    ∀ q : ℕ, major X < q → X ^ (1 / 48 : ℝ) < q := by
  constructor
  · calc
      _ ≤ X ^ (1 / 48 : ℝ) * X ^ (5 / 16 : ℝ) :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hX]; norm_num
  · intro q hq
    exact Nat.lt_of_floor_lt hq

/-- One constant suffices for both exterior branches, with the full
`X^(-1/100)` saving even before squaring the two window bounds. -/
theorem minor_budgets {X : ℝ} {t W : ℕ} (hX : 4 ≤ X) (hXt : X ≤ t)
    (hW : ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ W) :
    let S := 8 * (W : ℝ) * X ^ (-(1 / 100 : ℝ))
    0 ≤ S ∧ (major X : ℝ) * width X ≤ S ∧
      ∀ q : ℕ, major X < q → 4 * (W : ℝ) / Real.sqrt q ≤ S := by
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  obtain ⟨hsmall, hlarge⟩ := minor_scales h0
  have hWR := lower_window hX hXt hW
  have hpos : 0 < X ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos h0 _
  dsimp only
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv]
  refine ⟨by positivity, hsmall.trans ((le_div_iff₀ hpos).mpr ?_), ?_⟩
  · rw [← Real.rpow_add h0]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)).trans hWR
  · intro q hq
    have hroot : X ^ (1 / 100 : ℝ) ≤ Real.sqrt q := by
      calc
        _ ≤ X ^ (1 / 96 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = Real.sqrt (X ^ (1 / 48 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]; norm_num
        _ ≤ _ := Real.sqrt_le_sqrt (hlarge q hq).le
    apply (div_le_div_of_nonneg_left (by positivity) hpos hroot).trans
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) W]) hpos.le

/-- All window entries are larger than all moduli of the rational
approximation, including when the row endpoint is odd. -/
theorem moduli_below_windows :
    ∀ᶠ X : ℝ in atTop, ∀ t W : ℕ, X ≤ t →
      (W : ℝ) ≤ (2 / 3 : ℝ) * ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) →
      dirichlet X + W ≤ t / 2 := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    absorb_power 12 (2/9) 1 (by norm_num)] with X h4 hQX
  intro t W hXt hW
  rw [Real.rpow_one] at hQX
  have ht : 4 ≤ t := by exact_mod_cast (h4.trans hXt)
  have hx : (1:ℝ) ≤ ((t / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t / 2 by omega)
  have htx : (t : ℝ) ≤ 4 * ((t / 2 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 4 * (t/2) by omega)
  have hx' : ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ ((t / 2 : ℕ) : ℝ) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (2/3:ℝ) ≤ 1))
  have h0 : 0 ≤ X := by linarith
  have hq : (dirichlet X : ℝ) ≤ X ^ (2 / 9 : ℝ) := Nat.floor_le (by positivity)
  have : (dirichlet X : ℝ) + W ≤ ((t / 2 : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- All the size constraints on the frozen model and the Dirichlet
approximation hold simultaneously for every sufficiently large row scale. -/
theorem scales_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ t W : ℕ, X ≤ t →
      ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ W →
      0 < major X ∧ 2 ≤ dirichlet X ∧ major X ≤ dirichlet X ∧
      dirichlet X < width X ∧ 2 * major X < width X ∧
      12 * (major X)^2 * width X ≤ W ∧ major X ≤ t ∧
      X ^ (2 / 9 : ℝ) / 2 ≤ dirichlet X := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (2 / 9 : ℝ))).eventually_ge_atTop 2,
    absorb_power 4 (2/9) (5/16) (by norm_num),
    absorb_power 96 (17/48) (2/3) (by norm_num)] with X h4 hQ hSep hBudget
  intro t W hXt hW
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ X := by linarith
  have hPpos : 0 < major X := Nat.floor_pos.mpr (Real.one_le_rpow h1 (by norm_num))
  have hQ2 : 2 ≤ dirichlet X := Nat.le_floor (by simpa using hQ)
  have hPQ : major X ≤ dirichlet X :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/48:ℝ) ≤ 2/9))
  have hp : (major X : ℝ) ≤ X ^ (1/48:ℝ) := Nat.floor_le (by positivity)
  have hq : (dirichlet X : ℝ) ≤ X ^ (2/9:ℝ) := Nat.floor_le (by positivity)
  have hw : (width X : ℝ) ≤ X ^ (5/16:ℝ) := Nat.floor_le (by positivity)
  have hw' : X ^ (5/16:ℝ) < (width X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hSep' : 2 * dirichlet X < width X := by
    have : 2 * (dirichlet X : ℝ) < (width X : ℝ) := by linarith
    exact_mod_cast this
  have hprod : (major X : ℝ)^2 * width X ≤ X ^ (17/48:ℝ) := by
    calc
      _ ≤ (X ^ (1/48:ℝ))^2 * X ^ (5/16:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2) hw (by positivity) (by positivity)
      _ = _ := by
        rw [sq, ← Real.rpow_add hX, ← Real.rpow_add hX]
        norm_num
  have hNaturalBudget : 12 * (major X)^2 * width X ≤ W := by
    have hWR := lower_window h4 hXt hW
    have : 12 * (major X : ℝ)^2 * width X ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have hPt : major X ≤ t := by
    apply Nat.floor_le_of_le
    apply le_trans _ hXt
    simpa using (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/48:ℝ) ≤ 1))
  have hQlo : X ^ (2 / 9 : ℝ) / 2 ≤ dirichlet X := by
    have := Nat.lt_floor_add_one (X ^ (2 / 9 : ℝ))
    change X ^ (2 / 9 : ℝ) < (dirichlet X : ℝ) + 1 at this
    linarith
  exact ⟨hPpos, hQ2, hPQ, by omega, by omega, hNaturalBudget, hPt, hQlo⟩

/-- Specialize the simultaneous eventual bounds to the exact integer row
scale used in `HasWindowSupApproximation`. -/
theorem digit_row_scales (b : ℕ) (hb : 2 ≤ b) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t W : ℕ, b^m ≤ t →
      ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ W →
      let X := (b : ℝ)^m
      0 < major X ∧ 2 ≤ dirichlet X ∧ major X ≤ dirichlet X ∧
      dirichlet X < width X ∧ 2 * major X < width X ∧
      12 * (major X)^2 * width X ≤ W ∧ major X ≤ t ∧
      X ^ (2 / 9 : ℝ) / 2 ≤ dirichlet X := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hb').eventually scales_eventually)
  exact ⟨m₀, fun m hm t W ht hW => hm₀ m hm t W (by exact_mod_cast ht) hW⟩

/-- An upper bound for the window in terms of the same row scale. -/
theorem upper_window {X : ℝ} {b t W : ℕ} (hX : 0 ≤ X) (hb : 1 ≤ b)
    (ht : (t : ℝ) ≤ b * X)
    (hW : (W : ℝ) ≤ (2 / 3 : ℝ) * ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :
    (W : ℝ) ≤ b * X ^ (2 / 3 : ℝ) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hx : ((t / 2 : ℕ) : ℝ) ≤ b * X := le_trans (by exact_mod_cast (Nat.div_le_self t 2)) ht
  have hbpow : (b : ℝ) ^ (2 / 3 : ℝ) ≤ b := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hb' (by norm_num : (2/3:ℝ) ≤ 1))
  calc
    _ ≤ ((t / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (t / 2)) (2 / 3 : ℝ)]
    _ ≤ ((b : ℝ) * X) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
    _ = (b : ℝ) ^ (2 / 3 : ℝ) * X ^ (2 / 3 : ℝ) := Real.mul_rpow (by positivity) hX
    _ ≤ _ := mul_le_mul_of_nonneg_right hbpow (by positivity)

/-- Numerical budget for the two integrations by parts on the shifted
Mellin line `Re s = 13/25`. The last summand includes both the
Dirichlet approximation and the quadratic residual phase across the window. -/
theorem mellin_power_budget {X W K : ℝ} {q : ℕ} (hX : 1 ≤ X)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hlo : X ^ (2 / 3 : ℝ) ≤ 8 * W)
    (hup : W ≤ K * X ^ (2 / 3 : ℝ)) (hq : 0 < q) (hqQ : q ≤ dirichlet X)
    (hQ : X ^ (2 / 9 : ℝ) / 2 ≤ dirichlet X) :
    Real.sqrt q * X ^ (13 / 25 : ℝ) *
      (1 + X ^ (1 / 64 : ℝ) + W^2 / (X * q * dirichlet X)) ≤
      (16 + 2 * K) * W * X ^ (-(1 / 80 : ℝ)) := by
  have h0 : 0 < X := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQr : 0 < (dirichlet X : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq hqQ)
  have hr : Real.sqrt q ≤ X ^ (1 / 9 : ℝ) := by
    have hqX : (q : ℝ) ≤ X ^ (2 / 9 : ℝ) := le_trans (by exact_mod_cast hqQ)
      (Nat.floor_le (by positivity))
    calc
      _ ≤ Real.sqrt (X ^ (2 / 9 : ℝ)) := Real.sqrt_le_sqrt hqX
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le]; norm_num
  have hs : 1 + X ^ (1 / 64 : ℝ) ≤ 2 * X ^ (1 / 64 : ℝ) := by
    linarith [Real.one_le_rpow hX (by norm_num : 0 ≤ (1 / 64 : ℝ))]
  have hhead : X ^ (1 / 9 : ℝ) * X ^ (13 / 25 : ℝ) * X ^ (1 / 64 : ℝ) ≤
      X ^ (2 / 3 : ℝ) * X ^ (-(1 / 80 : ℝ)) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h₁ : Real.sqrt q * X ^ (13 / 25 : ℝ) * (1 + X ^ (1 / 64 : ℝ)) ≤
      16 * W * X ^ (-(1 / 80 : ℝ)) := by
    calc
      _ ≤ X ^ (1 / 9 : ℝ) * X ^ (13 / 25 : ℝ) * (2 * X ^ (1 / 64 : ℝ)) := by gcongr
      _ = 2 * (X ^ (1 / 9 : ℝ) * X ^ (13 / 25 : ℝ) * X ^ (1 / 64 : ℝ)) := by ring
      _ ≤ 2 * (X ^ (2 / 3 : ℝ) * X ^ (-(1 / 80 : ℝ))) := by gcongr
      _ ≤ 2 * (8 * W * X ^ (-(1 / 80 : ℝ))) := by gcongr
      _ = _ := by ring
  have hpow : X ^ (13 / 25 : ℝ) * X ^ (2 / 3 : ℝ) ≤
      X * X ^ (2 / 9 : ℝ) * X ^ (-(1 / 80 : ℝ)) := by
    conv_rhs => enter [1, 1]; rw [← Real.rpow_one X]
    rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hmid : X ^ (13 / 25 : ℝ) * W ≤
      2 * K * (X * dirichlet X) * X ^ (-(1 / 80 : ℝ)) := by
    have hQ' : X ^ (2 / 9 : ℝ) ≤ 2 * dirichlet X := by linarith
    calc
      _ ≤ X ^ (13 / 25 : ℝ) * (K * X ^ (2 / 3 : ℝ)) := by gcongr
      _ = K * (X ^ (13 / 25 : ℝ) * X ^ (2 / 3 : ℝ)) := by ring
      _ ≤ K * (X * X ^ (2 / 9 : ℝ) * X ^ (-(1 / 80 : ℝ))) := by gcongr
      _ ≤ K * (X * (2 * (dirichlet X : ℝ)) * X ^ (-(1 / 80 : ℝ))) := by gcongr
      _ = _ := by ring
  have h₂ : Real.sqrt q * X ^ (13 / 25 : ℝ) * (W^2 / (X * q * dirichlet X)) ≤
      2 * K * W * X ^ (-(1 / 80 : ℝ)) := by
    have hroot_le : Real.sqrt q ≤ (q : ℝ) := Real.sqrt_le_self_iff.mpr (.inr hqr)
    calc
      _ = (Real.sqrt q * W * (X ^ (13 / 25 : ℝ) * W)) / (X * q * dirichlet X) := by ring
      _ ≤ ((q : ℝ) * W * (2 * K * (X * dirichlet X) * X ^ (-(1 / 80 : ℝ)))) /
          (X * q * dirichlet X) := by gcongr
      _ = _ := by field_simp
  rw [mul_add]
  linarith

/-- Width of a packet after removing its central additive frequency, with
physical transition length `W / X^(1/64)`. -/
noncomputable def packetWidth (X x W β : ℝ) : ℝ :=
  x * X ^ (1 / 64 : ℝ) / W + |β| * W

theorem packet_log_height {X x W β c K q : ℝ} (hX : 1 ≤ X) (hLX : 1 ≤ Real.log X)
    (hK : 1 ≤ K) (hx : x ≤ K * X) (hW : 1 ≤ W) (hWx : W ≤ x)
    (hβ : |β| ≤ 1) (hc : |c| ≤ 2 * Real.pi * |β| * x) (hq : 1 ≤ q) (hqX : q ≤ X) :
    Real.log (2*q*(2+|c|+packetWidth X x W β)) ≤
      (Real.log (2*(2+10*K))+3)*Real.log X := by
  have h0 : 0 < X := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 < W := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hx2 : X ≤ X^2 := by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hX)]
  have ha1 : X ^ (1/64:ℝ) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1/64:ℝ) ≤ 1)
  have hxK : x ≤ K*X^2 := hx.trans (mul_le_mul_of_nonneg_left hx2 hK0)
  have hc' : |c| ≤ 8*(K*X^2) := by
    apply hc.trans
    calc
      _ ≤ (2 * 4 * 1) * (K*X^2) := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by ring
  have hR : packetWidth X x W β ≤ 2 * (K*X^2) := by
    have ht : x * X^(1/64:ℝ) / W ≤ K*X^2 := by
      apply (div_le_self (by positivity) hW).trans
      calc
        _ ≤ (K*X)*X := mul_le_mul hx ha1 (by positivity) (by positivity)
        _ = _ := by ring
    have ht' : |β| *W ≤ K*X^2 := calc
      _ ≤ 1 * W := by gcongr
      _ ≤ _ := by simpa using hWx.trans hxK
    dsimp only [packetWidth]
    linarith
  have hR0 : 0 ≤ packetWidth X x W β := by unfold packetWidth; positivity
  have harg : 2 + |c| + packetWidth X x W β ≤ (2+10*K)*X^2 := by nlinarith
  have hlC : 0 ≤ Real.log (2*(2+10*K)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ Real.log ((2*(2+10*K))*X^3) := by
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ (2*X) * ((2+10*K)*X^2) := by gcongr
        _ = _ := by ring
    _ = Real.log (2*(2+10*K)) + 3*Real.log X := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by nlinarith [mul_nonneg hlC (sub_nonneg.mpr hLX)]

/-- All factors of the shifted-line kernel bound, including the logarithmic
weight and the character expansion, in the parent window's normalization. -/
theorem packet_budget {X x W β c K : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hLX : 1 ≤ Real.log X) (hK : 1 ≤ K)
    (hxlo : X ≤ 4*x) (hx : x ≤ K*X) (hW : 1 ≤ W) (hWx : W ≤ x)
    (hlo : X ^ (2 / 3 : ℝ) ≤ 8 * W) (hup : W ≤ K * X ^ (2 / 3 : ℝ))
    (hq : 0 < q) (hqQ : q ≤ dirichlet X) (hQ : X ^ (2 / 9 : ℝ) / 2 ≤ dirichlet X)
    (hβ : |β| ≤ 1 / ((q : ℝ) * dirichlet X)) (hc : |c| ≤ 2*Real.pi*|β| *x) :
    Real.sqrt q * (x ^ (13 / 25 : ℝ) * (W/x)) * packetWidth X x W β *
        Real.log (2*(q:ℝ)*(2+|c|+packetWidth X x W β)) ≤
      (4*K*(16+2*K)*(Real.log (2*(2+10*K))+3)) *
        W * Real.log X * X ^ (-(1 / 80 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 < X := by linarith
  have hw0 : 0 < W := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQr : (1 : ℝ) ≤ dirichlet X := hqr.trans (by exact_mod_cast hqQ)
  have hd : 1 ≤ (q:ℝ)*dirichlet X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr hQr)]
  have hqX : (q : ℝ) ≤ X := by
    calc
      _ ≤ (dirichlet X : ℝ) := by exact_mod_cast hqQ
      _ ≤ X^(2/9:ℝ) := Nat.floor_le (by positivity)
      _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (2/9:ℝ) ≤ 1)
  have hlog := packet_log_height hX hLX hK hx hW hWx (hβ.trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) hd |>.trans_eq (by norm_num))) hc hqr hqX
  have hR0 : 0 ≤ packetWidth X x W β := by unfold packetWidth; positivity
  have hlog0 : 0 ≤ Real.log (2*(q:ℝ)*(2+|c|+packetWidth X x W β)) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg c,
      mul_nonneg (show 0 ≤ (q:ℝ)-1 by linarith) (show 0 ≤ |c|+packetWidth X x W β by positivity)]
  have hxpow : x ^ (13/25:ℝ) ≤ K * X ^ (13/25:ℝ) := by
    calc
      _ ≤ (K*X)^(13/25:ℝ) := Real.rpow_le_rpow hx0.le hx (by norm_num)
      _ = K^(13/25:ℝ) * X^(13/25:ℝ) := Real.mul_rpow (by linarith) h0.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (13/25:ℝ) ≤ 1)
  have hspread : |β| *W^2/x ≤ 4*(W^2/(X*q*dirichlet X)) := by
    have hi : 1/x ≤ 4/X := (div_le_div_iff₀ hx0 h0).mpr (by linarith)
    calc
      _ = |β| * W^2 * (1/x) := by ring
      _ ≤ (1/((q:ℝ)*dirichlet X)) * W^2 * (4/X) := by gcongr
      _ = _ := by ring
  have hshape : X^(1/64:ℝ) + |β| *W^2/x ≤
      4 * (1 + X^(1/64:ℝ) + W^2/(X*q*dirichlet X)) := by
    linarith [Real.rpow_nonneg h0.le (1/64:ℝ)]
  have hmass := mellin_power_budget hX (by linarith : 0 ≤ K) hw0.le hlo hup hq hqQ hQ
  have hpacket : Real.sqrt q * (x^(13/25:ℝ) * (W/x)) * packetWidth X x W β ≤
      (4*K) * ((16+2*K)*W * X^(-(1/80:ℝ))) := by
    calc
      _ = Real.sqrt q * x^(13/25:ℝ) * (X^(1/64:ℝ) + |β| *W^2/x) := by
        unfold packetWidth
        field_simp
      _ ≤ Real.sqrt q * (K*X^(13/25:ℝ)) *
          (4*(1 + X^(1/64:ℝ) + W^2/(X*q*dirichlet X))) := by gcongr
      _ = (4*K) * (Real.sqrt q * X^(13/25:ℝ) *
          (1 + X^(1/64:ℝ) + W^2/(X*q*dirichlet X))) := by ring
      _ ≤ _ := by gcongr
  exact (mul_le_mul hpacket hlog hlog0 (by positivity)).trans_eq (by ring)
end GrhScale

private def cutoffWidth (T q : ℕ) : ℝ := 1 / ((q:ℝ)*T)

private def inCutoffArc (T q a : ℕ) (u : ℝ) : Prop :=
  ∃ (k : ℤ) (β : ℝ), u = (a:ℝ)/q + k + β ∧ β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q)

private theorem cutoff_packet_at {T q a : ℕ} {u β : ℝ} (k : ℤ)
    (hu : u = (a:ℝ)/q + k + β) (hβ : β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q))
    (hw : cutoffWidth T q ≤ 1/2) (f : ℝ → ℂ) :
    arcPacket (cutoffWidth T q) f (u - (a:ℝ)/q) = f β := by
  have hm : toIocMod (show (0:ℝ)<1 by norm_num) (-cutoffWidth T q) (u-(a:ℝ)/q) = β := by
    apply (toIocMod_eq_iff _).mpr
    refine ⟨⟨hβ.1, by linarith [hβ.2]⟩, k, ?_⟩
    simp [hu]
    ring
  unfold arcPacket
  rw [hm,Set.indicator_of_mem hβ.2]

private theorem cutoff_packet_outside {T q a : ℕ} {u : ℝ} (h : ¬ inCutoffArc T q a u)
    (f : ℝ → ℂ) : arcPacket (cutoffWidth T q) f (u - (a:ℝ)/q) = 0 := by
  let d := u-(a:ℝ)/q
  let w := cutoffWidth T q
  let y := toIocMod (show (0:ℝ)<1 by norm_num) (-w) d
  have hy : ¬ y ≤ w := by
    intro hy
    have ⟨hy',k,hk⟩ := (toIocMod_eq_iff (show (0:ℝ)<1 by norm_num)).mp (rfl :
      toIocMod (show (0:ℝ)<1 by norm_num) (-w) d = y)
    apply h
    refine ⟨k, y, ?_, hy'.1, hy⟩
    simp [d] at hk
    linarith
  exact Set.indicator_of_notMem hy f

private theorem cutoff_center_unique {P T q r a c : ℕ} {u : ℝ}
    (hT : 2*P < T) (hq : 0<q) (hqP : q≤P) (hr : 0<r) (hrP : r≤P)
    (ha : a<q) (hc : c<r) (hac : a.Coprime q) (hcc : c.Coprime r)
    (h₁ : inCutoffArc T q a u) (h₂ : inCutoffArc T r c u) : q=r ∧ a=c := by
  obtain ⟨i,x,hx,hxb⟩ := h₁
  obtain ⟨j,y,hy,hyb⟩ := h₂
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  have rpos : 0<(r:ℝ) := by exact_mod_cast hr
  have Tpos : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hsc : (r:ℝ)+q < T := by exact_mod_cast (show r+q<T by omega)
  let z : ℤ := (a:ℤ)*r - (c:ℤ)*q + (i-j)*q*r
  have zeq : (z:ℝ) = (y-x)*(q*r) := by
    have hxy : y-x = (a:ℝ)/q+i-((c:ℝ)/r+j) := by linarith
    rw [hxy]
    dsimp [z]
    push_cast
    field_simp
    ring
  have absx : |x| ≤ 1/((q:ℝ)*T) := abs_le.mpr ⟨hxb.1.le,hxb.2⟩
  have absy : |y| ≤ 1/((r:ℝ)*T) := abs_le.mpr ⟨hyb.1.le,hyb.2⟩
  have hz : |(z:ℝ)| < 1 := calc
    _ = |y-x| * ((q:ℝ)*r) := by rw [zeq,abs_mul,abs_of_pos (mul_pos qpos rpos)]
    _ ≤ (1/((r:ℝ)*T)+1/((q:ℝ)*T))*(q*r) :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add absy absx)) (by positivity)
    _ = ((r:ℝ)+q)/T := by field_simp; ring
    _ < 1 := (div_lt_one Tpos).mpr hsc
  have hz0 : z = 0 := by
    have zz : |z| < 1 := by exact_mod_cast hz
    obtain ⟨_,_⟩ := abs_lt.mp zz
    omega
  have hcenter : (a:ℝ)/q+i=(c:ℝ)/r+j := by
    rw [hz0, Int.cast_zero, eq_comm] at zeq
    have hxy := (mul_eq_zero.mp zeq).resolve_right (mul_pos qpos rpos).ne'
    linarith
  have af : (a:ℝ)/q < 1 := (div_lt_one qpos).mpr (by exact_mod_cast ha)
  have cf : (c:ℝ)/r < 1 := (div_lt_one rpos).mpr (by exact_mod_cast hc)
  have ij : i=j := by
    have h : |((i-j:ℤ):ℝ)| < 1 := by
      rw [Int.cast_sub,abs_lt]
      have an : 0 ≤ (a:ℝ)/q := by positivity
      have cn : 0 ≤ (c:ℝ)/r := by positivity
      constructor <;> linarith
    have hi : |i-j|<1 := by exact_mod_cast h
    obtain ⟨_,_⟩ := abs_lt.mp hi
    omega
  subst j
  have hfrac := add_right_cancel hcenter
  have hcross : a*r=c*q := by exact_mod_cast ((div_eq_div_iff qpos.ne' rpos.ne').mp hfrac)
  have qdr := hac.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [hcross]; exact dvd_mul_left ..)
  have rdq := hcc.symm.dvd_of_dvd_mul_left (show r ∣ c*q by rw [← hcross]; exact dvd_mul_left ..)
  obtain rfl := Nat.dvd_antisymm qdr rdq
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hq hcross⟩

private theorem hard_cutoff_at {P T q a : ℕ} {u β : ℝ} (k : ℤ)
    (hT : 2*P<T) (hq : q ∈ Finset.Icc 1 P)
    (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hu : u = (a:ℝ)/q + k + β) (hβ : β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q))
    (hw : cutoffWidth T q ≤ 1/2) (f : ℝ → ℂ) :
    hardArcPacketModel P (cutoffWidth T) f u = (GoldbachMajorArc.unitMean q a)^2 * f β := by
  have hn (r : ℕ) (hr : r ∈ Finset.Icc 1 P) (c : ℕ)
      (hc : c ∈ (Finset.range r).filter (fun c => c.Coprime r))
      (hd : ¬ (q=r ∧ a=c)) : rationalArcPacket (cutoffWidth T) f r c u = 0 := by
    have hh : ¬ inCutoffArc T r c u := fun h => hd (cutoff_center_unique hT
      (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
      (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2 ⟨k,β,hu,hβ⟩ h)
    simp only [rationalArcPacket,cutoff_packet_outside hh,mul_zero]
  simp only [hardArcPacketModel,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem q hq (fun r hr h => Finset.sum_eq_zero
    (fun c hc => hn r hr c hc (fun he => h he.1.symm))),
    Finset.sum_eq_single_of_mem a ha (fun c hc h => hn q hq c hc (fun he => h he.2.symm))]
  simp only [rationalArcPacket,cutoff_packet_at k hu hβ hw]

private theorem hard_cutoff_outside {P T : ℕ} {u : ℝ}
    (h : ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ¬ inCutoffArc T q a u) (f : ℝ → ℂ) : hardArcPacketModel P (cutoffWidth T) f u = 0 := by
  simp only [hardArcPacketModel,Finset.sum_apply]
  exact Finset.sum_eq_zero (fun q hq => Finset.sum_eq_zero (fun a ha => by
    simp only [rationalArcPacket,cutoff_packet_outside (h q hq a ha),mul_zero]))

-- Totient-square estimate from DynThinWindowExceptions.
private theorem cutoff_totient_square (q : ℕ) : q ≤ 2 * q.totient^2 ∧ (¬2∣q → q ≤ q.totient^2) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ p j, mul_pow]
      have pos := pow_pos hp.pos j
      by_cases he : p=2
      · subst p
        constructor
        · simp only [Nat.reduceSub,one_pow,mul_one]; nlinarith only [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt pos),sq_nonneg (((2:ℕ)^j)-1), Nat.mul_le_mul_left (2^j) pos]
        · intro h; exact (h (dvd_mul_left ..)).elim
      · have h3 : 3 ≤ p := by have := hp.two_le; omega
        have hloc : p ≤ (p-1)^2 := by
          have h2 : 2 ≤ p-1 := by omega
          nlinarith only [Nat.mul_le_mul_left (p-1) h2, show p ≤ 2*(p-1) by omega]
        have hmain : p^j*p ≤ (p^j)^2*(p-1)^2 := by
          apply Nat.mul_le_mul _ hloc
          nlinarith only [Nat.mul_le_mul_left (p^j) pos]
        exact ⟨by omega,fun _=>hmain⟩
  | coprime q r hq hr hqr iq ir =>
    rw [Nat.totient_mul hqr,mul_pow]
    constructor
    · by_cases hd : 2∣q
      · have hnd : ¬2∣r := by
          intro hr2
          have h := Nat.dvd_gcd hd hr2
          rw [hqr.gcd_eq_one] at h
          omega
        simpa [Nat.mul_assoc] using Nat.mul_le_mul iq.1 (ir.2 hnd)
      · calc
          q*r ≤ q.totient^2*(2*r.totient^2) := Nat.mul_le_mul (iq.2 hd) ir.1
          _ = _ := by ring
    · intro h
      exact Nat.mul_le_mul (iq.2 fun hd => h (dvd_mul_of_dvd_left hd _))
        (ir.2 fun hd => h (dvd_mul_of_dvd_right hd _))

private theorem cutoff_totient_row_bound (w : ℝ) (hw : 0 ≤ w) {q : ℕ} (hq : 0 < q) :
    2*w / (q.totient:ℝ) ≤ 4*w / Real.sqrt (q:ℝ) := by
  have h : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast (cutoff_totient_square q).1
  have hs : Real.sqrt (q:ℝ) ≤ 2*q.totient := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by nlinarith only [h,sq_nonneg (q.totient:ℝ)]⟩
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hs hw]

-- Use reduced numerators in [0,q), allowing the integer translate of the center 0.
private theorem circle_dirichlet_approximant (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (Q : ℕ) (hQ : 0<Q) :
    ∃ (q a : ℕ) (k : ℤ) (β : ℝ), 0<q ∧ q≤Q ∧ a<q ∧ a.Coprime q ∧
      u=(a:ℝ)/q+k+β ∧ |β| ≤ cutoffWidth Q q := by
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le u hQ
  have hdpos : (0:ℝ)<s.den := Nat.cast_pos.mpr s.pos
  have hQpos : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  rw [Rat.cast_def, mul_comm ((Q:ℝ)+1) (s.den:ℝ)] at hs
  have hclose : |u*s.den-s.num|<1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [←abs_of_pos hdpos,←abs_mul,abs_of_pos hdpos, sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    apply h.trans_lt
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu'⟩ := abs_lt.mp hclose
  have hα0 : 0≤u*s.den := mul_nonneg hu.1 hdpos.le
  have hα1 : u*(s.den:ℝ)≤(s.den:ℝ) := by simpa using mul_le_mul_of_nonneg_right hu.2 hdpos.le
  have hnlo : (-1:ℤ)<s.num := by exact_mod_cast (show (-1:ℝ)<s.num by linarith)
  have hnhi : s.num<(s.den:ℤ)+1 := by exact_mod_cast (show (s.num:ℝ)<s.den+1 by linarith)
  have hcast : (s.num.natAbs:ℤ)=s.num := by rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs:ℝ)=s.num := by
    calc (s.num.natAbs:ℝ) = ((s.num.natAbs:ℤ):ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z:ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs:ℤ) ≤ s.den by omega)
  rw [←hcast'] at hs
  let β := u-(s.num.natAbs:ℝ)/s.den
  have hβ : |β| ≤ cutoffWidth Q s.den := hs.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hdpos.le))
  rcases lt_or_eq_of_le hle with hh | hh
  · exact ⟨s.den,s.num.natAbs,0,β,s.pos,hd,hh,s.reduced,by dsimp [β]; simp,hβ⟩
  · have hd₁ := (Nat.coprime_self _).mp (hh ▸ s.reduced)
    refine ⟨s.den,0,1,β,s.pos,hd,s.pos,by simp [hd₁],?_,hβ⟩
    simp [β,hh,hd₁]

private def primeWindowApprox (I : Finset ℕ) (Q : ℕ) (E : ℝ) : Prop :=
  ∀ (q : ℕ), 0<q → q≤Q → ∀ (a : ℕ), a<q → a.Coprime q → ∀ (k : ℤ) (β : ℝ),
    |β|≤cutoffWidth Q q → ‖windowWave (I.filter Nat.Prime) (fun p => Real.log p) ((a:ℝ)/q+k+β) -
      GoldbachMajorArc.unitMean q a * windowWave I (fun _ => 1) β‖ ≤ E

private theorem cutoff_bounded_wave (I : Finset ℕ) (β : ℝ) :
    ‖windowWave I (fun _ => 1) β‖ ≤ (I.card:ℝ) := by
  unfold windowWave
  apply (norm_sum_le _ _).trans
  simp [norm_phase_one]

private theorem cutoff_mean_le_one (q a : ℕ) (hq : 0<q) (ha : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 := by
  apply (reduced_center_mean_norm_le hq ha).trans
  apply (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
  exact_mod_cast Nat.totient_pos.mpr hq

private theorem cutoff_product_perturbation (A B F G : ℂ) (K E : ℝ)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (hF : ‖F-A‖≤E) (hG : ‖G-B‖≤E) :
    ‖A*B-F*G‖ ≤ 2*K*E+E^2 := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hF
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have hg : ‖G‖ ≤ K+E := calc
    _ ≤ ‖G-B‖+‖B‖ := by simpa using norm_add_le (G-B) B
    _ ≤ _ := by linarith
  calc
    _ = ‖A*(B-G)+(A-F)*G‖ := by congr 1; ring
    _ ≤ ‖A‖*‖B-G‖+‖A-F‖*‖G‖ := by simpa only [norm_mul] using norm_add_le (A*(B-G)) ((A-F)*G)
    _ ≤ K*E+E*(K+E) := by
      rw [norm_sub_rev B G,norm_sub_rev A F]
      exact add_le_add (mul_le_mul hA hG (norm_nonneg _) hK)
        (mul_le_mul hF hg (norm_nonneg _) hE)
    _ = _ := by ring

private theorem rational_model_on_minor (l r q a Q P T : ℕ) (u β : ℝ) (k : ℤ)
    (hQ : 2≤Q) (hqt : 0<q) (hqQ : q≤Q) (ha : a.Coprime q)
    (hT : Q≤T) (hβ : |β|≤cutoffWidth Q q) (hu : u=(a:ℝ)/q+k+β)
    (hoff : q≤P → ¬inCutoffArc T q a u) (K S : ℝ) (hK : ((Finset.Icc l r).card:ℝ)≤K)
    (hshort : (P:ℝ)*T≤S) (hlarge : ∀ q, P<q → q≤Q → K/(q.totient:ℝ)≤S) :
    ‖GoldbachMajorArc.unitMean q a * windowWave (Finset.Icc l r) (fun _ => 1) β‖ ≤ S := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hqt
  have hQ' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hT' : (0:ℝ) < T := by exact_mod_cast (show 0<T by omega)
  rw [norm_mul]
  by_cases hlow : q≤P
  · have hw : cutoffWidth T q ≤ |β| := by
      by_contra! hn
      have h := abs_lt.mp hn
      exact hoff hlow ⟨k,β,hu,h.1,h.2.le⟩
    have hwpos : 0 < cutoffWidth T q := by unfold cutoffWidth; positivity
    have hh : |β| ≤ 1/2 := hβ.trans (one_div_le_one_div_of_le (by norm_num) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]))
    have hr := interval_wave_off_center l r β (hwpos.trans_le hw) hh
    have hβpos := hwpos.trans_le hw
    have hquot : 1 / (2*|β|) ≤ (q:ℝ)*T := by
      apply (div_le_iff₀ (by positivity : 0<2*|β|)).mpr
      have hm := (div_le_iff₀ (by positivity : 0<(q:ℝ)*T)).mp hw
      nlinarith
    apply (mul_le_mul_of_nonneg_right (cutoff_mean_le_one q a hqt ha) (norm_nonneg _)).trans
    rw [one_mul]
    exact hr.trans (hquot.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hlow) hT'.le).trans hshort))
  · calc
      _ ≤ (1/(q.totient:ℝ))*K := mul_le_mul (reduced_center_mean_norm_le hqt ha)
        ((cutoff_bounded_wave _ _).trans hK) (norm_nonneg _) (by positivity)
      _ = _ := by ring
      _ ≤ _ := hlarge q (by omega) hqQ

private theorem frozen_product_of_rational_windows (t H W P T Q : ℕ) (E S : ℝ)
    (hW : 0<W) (hH : H≤W) (hP : 0<P) (hPQ : P≤Q) (hQ : 2≤Q) (hQT : Q≤T)
    (hsep : 2*P<T) (hE : 0≤E) (hS : 0≤S)
    (hshort : (P:ℝ)*T≤S) (hlarge : ∀ q : ℕ, P<q → q≤Q → 2*(W:ℝ)/(q.totient:ℝ)≤S)
    (hJ : primeWindowApprox (Finset.Icc (t/2+1-W) (t/2)) Q E)
    (hV : primeWindowApprox (Finset.Icc (t-t/2) (t-t/2+W+H-2)) Q E) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, ‖frozenCutoffModel t H W P T u - frozenLogProduct t H W u‖ ≤
      4*(W:ℝ)*E + (E+S)^2 := by
  intro u hu
  let J := Finset.Icc (t/2+1-W) (t/2)
  let V := Finset.Icc (t-t/2) (t-t/2+W+H-2)
  let D (I : Finset ℕ) (β : ℝ) := windowWave I (fun _ => 1) β
  let F (I : Finset ℕ) := windowWave (I.filter Nat.Prime) (fun p => Real.log p) u
  have hcardJ : (J.card:ℝ) ≤ 2*(W:ℝ) := by
    exact_mod_cast (show J.card ≤ 2*W by dsimp [J]; rw [Nat.card_Icc]; omega)
  have hcardV : (V.card:ℝ) ≤ 2*(W:ℝ) := by
    exact_mod_cast (show V.card ≤ 2*W by dsimp [V]; rw [Nat.card_Icc]; omega)
  by_cases hm : ∃ q ∈ Finset.Icc 1 P, ∃ a ∈ (Finset.range q).filter (fun a => a.Coprime q), inCutoffArc T q a u
  · obtain ⟨q,hq,a,ha,k,β,hu',hβ⟩ := hm
    have hq0 := (Finset.mem_Icc.mp hq).1
    have hqP := (Finset.mem_Icc.mp hq).2
    have hqa : (1:ℝ) ≤ q := by exact_mod_cast hq0
    have hT : (2:ℝ)≤T := by exact_mod_cast (hQ.trans hQT)
    have hTT : 2 ≤ (q:ℝ)*T := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqa) (Nat.cast_nonneg T : (0:ℝ)≤T)]
    have hw : cutoffWidth T q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hTT
    have hβ' : |β|≤cutoffWidth Q q := (abs_le.mpr ⟨hβ.1.le,hβ.2⟩).trans
      (one_div_le_one_div_of_le (by positivity : 0<(q:ℝ)*Q)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hQT) (Nat.cast_nonneg q)))
    let c := GoldbachMajorArc.unitMean q a
    have near (I : Finset ℕ) (hI : primeWindowApprox I Q E) : ‖F I - c*D I β‖ ≤ E := by
      dsimp only [F,D,c]
      rw [hu']
      exact hI q hq0 (hqP.trans hPQ) a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_filter.mp ha).2 k β hβ'
    have main (I : Finset ℕ) (hi : (I.card:ℝ) ≤ 2*(W:ℝ)) : ‖c*D I β‖ ≤ 2*(W:ℝ) := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (cutoff_mean_le_one q a hq0 (Finset.mem_filter.mp ha).2)
        (norm_nonneg _)).trans
      simpa only [one_mul] using (cutoff_bounded_wave I β).trans hi
    have heval : frozenCutoffModel t H W P T u = (c*D J β)*(c*D V β) := by
      change hardArcPacketModel P (cutoffWidth T) (frozenWindowKernel t H W) u = _
      rw [hard_cutoff_at k hsep hq ha hu' hβ hw]
      change c^2*(D J β*D V β)=_
      ring
    rw [heval]
    apply (cutoff_product_perturbation _ _ (F J) (F V) _ _ (main J hcardJ)
      (main V hcardV) (near J hJ) (near V hV)).trans
    nlinarith only [mul_nonneg hE hS,sq_nonneg S]
  · have hn (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ)
        (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
        ¬inCutoffArc T q a u := fun hc => hm ⟨q,hq,a,ha,hc⟩
    have hzero : frozenCutoffModel t H W P T u = 0 := hard_cutoff_outside hn _
    obtain ⟨q,a,k,β,hq,hqQ,ha,hcop,hu',hβ⟩ := circle_dirichlet_approximant u hu Q (hP.trans_le hPQ)
    have hoff (h : q≤P) := hn q (Finset.mem_Icc.mpr ⟨hq,h⟩) a
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hcop⟩)
    have minor (l r : ℕ) (hI : primeWindowApprox (Finset.Icc l r) Q E)
        (hK : ((Finset.Icc l r).card:ℝ)≤2*(W:ℝ)) : ‖F (Finset.Icc l r)‖ ≤ E+S := by
      let M := GoldbachMajorArc.unitMean q a * D (Finset.Icc l r) β
      have hM : ‖M‖≤S := rational_model_on_minor l r q a Q P T u β k hQ hq hqQ hcop
        hQT hβ hu' hoff (2*(W:ℝ)) S hK hshort hlarge
      have hnear : ‖F (Finset.Icc l r)-M‖ ≤ E := by
        simpa only [F,M,D,← hu'] using hI q hq hqQ a ha hcop k β hβ
      calc
        _ ≤ ‖F (Finset.Icc l r)-M‖+‖M‖ := by simpa using norm_add_le (F (Finset.Icc l r)-M) M
        _ ≤ _ := add_le_add hnear hM
    rw [hzero,zero_sub,norm_neg]
    change ‖F J*F V‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul (minor _ _ hJ hcardJ) (minor _ _ hV hcardV) (norm_nonneg _) (by positivity)).trans
    nlinarith only [mul_nonneg (Nat.cast_nonneg W : (0:ℝ)≤W) hE]

-- Only the two individual prime sums need approximation near reduced rationals.
private def HasRationalPrimeWindows (b : ℕ) : Prop :=
  ∃ (A : ℝ) (m₀ : ℕ), 0<A ∧ ∀ m ≥ m₀, ∀ l ≤ m, ∀ t : ℕ, b^m ≤ t → t < b^(m+1) →
    let X := (b:ℝ)^m
    let H := b^l
    let x := t/2
    let y := (x:ℝ)^(2/3:ℝ)
    let W := ⌊(2/3:ℝ)*y⌋₊
    let Q := GrhScale.dirichlet X
    let E := A*(W:ℝ)*X^(-(1/100:ℝ))
    1 ≤ W → W ≤ x → y/2 ≤ W → (W:ℝ) ≤ (2/3:ℝ)*y → W ≤ b^7*H → H ≤ W →
      (2*W+H)^3 ≤ t^2 → Q+W≤x →
      primeWindowApprox (Finset.Icc (t/2+1-W) (t/2)) Q E ∧
      primeWindowApprox (Finset.Icc (t-t/2) (t-t/2+W+H-2)) Q E

open Filter in
private theorem cutoff_sup_of_rational_windows (b : ℕ) (hb : 2≤b) (hwin : HasRationalPrimeWindows b) :
    HasWindowSupApproximation b := by
  obtain ⟨A,m₀,hA,hwin⟩ := hwin
  obtain ⟨m₁,hm₁⟩ := GrhScale.digit_row_scales b hb
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have htend := tendsto_pow_atTop_atTop_of_one_lt hb'
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.mp (htend.eventually GrhScale.moduli_below_windows)
  obtain ⟨m₃,hm₃⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (4:ℝ))
  let C := 4*A + (A+8)^2
  refine ⟨C,0,max (max m₀ m₁) (max m₂ m₃),by dsimp [C]; positivity,?_⟩
  intro m hm l hl t ht ht' X H x y W hW hWx hWlow hWup hWH hHW hgeom
  have hm₀' : m₀ ≤ m := le_trans (le_max_left _ _) ((le_max_left _ _).trans hm)
  have hm₁' : m₁ ≤ m := le_trans (le_max_right _ _) ((le_max_left _ _).trans hm)
  have hm₂' : m₂ ≤ m := le_trans (le_max_left _ _) ((le_max_right _ _).trans hm)
  have hm₃' : m₃ ≤ m := le_trans (le_max_right _ _) ((le_max_right _ _).trans hm)
  have hX : 4 ≤ X := hm₃ m hm₃'
  have hXt : X ≤ (t:ℝ) := by dsimp only [X]; exact_mod_cast ht
  let P := GrhScale.major X
  let T := GrhScale.width X
  let Q := GrhScale.dirichlet X
  let d := X^(-(1/100:ℝ))
  let E := A*(W:ℝ)*d
  let S := 8*(W:ℝ)*d
  obtain ⟨hP,hQ,hPQ,hQT,hsep,hsz,hPt,_⟩ := hm₁ m hm₁' t W ht hWlow
  have hdpos : 0 ≤ d := Real.rpow_nonneg (by linarith : 0≤X) _
  have hd : d ≤ 1 := by
    calc
      _ ≤ X^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hoff := hm₂ m hm₂' t W hXt hWup
  obtain ⟨hJ,hV⟩ := hwin m hm₀' l hl t ht ht' hW hWx hWlow hWup hWH hHW hgeom hoff
  obtain ⟨hS,hsmall,hbig⟩ := GrhScale.minor_budgets hX hXt hWlow
  have hlarge (q : ℕ) (hpq : P<q) (_ : q≤Q) : 2*(W:ℝ)/(q.totient:ℝ)≤S :=
    (cutoff_totient_row_bound _ (Nat.cast_nonneg W) (by omega)).trans (hbig q hpq)
  have he : 0≤E := by dsimp only [E]; positivity
  refine ⟨P,T,hP,hQ.trans hQT.le,hsz,hPt,?_⟩
  intro u hu
  apply (frozen_product_of_rational_windows t H W P T Q E S hW hHW hP hPQ hQ hQT.le
    hsep he hS hsmall hlarge hJ hV u hu).trans
  rw [Real.rpow_zero,mul_one]
  change 4*(W:ℝ)*E+(E+S)^2 ≤ C*(W:ℝ)^2*d
  have hd2 := mul_le_mul_of_nonneg_left hd hdpos
  have hdiff : 0 ≤ d-d^2 := by nlinarith only [hd2]
  dsimp only [E,S,C]
  nlinarith only [mul_nonneg (sq_nonneg ((A+8)*(W:ℝ))) hdiff]

/-! ## Character expansion of a rational additive phase -/

section
open private orthogonality parseval_star sum_units_eq_sum_coprime from Conjectures.Goldbach.ShortProgressionsMeanTheta
open private phase_modulo norm_phase from Conjectures.Goldbach.ArcMajorFloor
open Finset

private def centerCharacterCoeff (q a : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ u : (ZMod q)ˣ, GoldbachMajorArc.phase (((u : ZMod q).val:ℝ)*((a:ℝ)/q)) *
    star (χ (u : ZMod q))) / (q.totient:ℂ)

private theorem centerCharacterCoeff_one (q a : ℕ) [NeZero q] :
    centerCharacterCoeff q a 1 = GoldbachMajorArc.unitMean q a := by
  simp only [centerCharacterCoeff,MulChar.one_apply_coe,star_one,mul_one,GoldbachMajorArc.unitMean]
  rw [sum_units_eq_sum_coprime q (fun n => GoldbachMajorArc.phase ((n:ℝ)*((a:ℝ)/q)))]

private theorem centerCharacterCoeff_norm (q a : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖centerCharacterCoeff q a χ‖ ≤ Real.sqrt q.totient := by
  let G (u : (ZMod q)ˣ) := GoldbachMajorArc.phase (((u : ZMod q).val:ℝ)*((a:ℝ)/q))
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsq : ∑ χ : DirichletCharacter ℂ q, ‖centerCharacterCoeff q a χ‖^2 = 1 := by
    simp only [centerCharacterCoeff,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
    change (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, G u * star (χ (u:ZMod q))‖^2) / _ = _
    rw [parseval_star]
    simp only [G,norm_phase,one_pow,sum_const,card_univ,ZMod.card_units_eq_totient,
      nsmul_eq_mul,mul_one]
    field_simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun _ : DirichletCharacter ℂ q => (1:ℝ)) (fun χ => ‖centerCharacterCoeff q a χ‖)
  simp only [one_mul, one_pow, sum_const,card_univ,nsmul_eq_mul,mul_one,hcard,hsq] at cs
  exact (Real.le_sqrt (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)).mpr cs

private theorem centerCharacterCoeff_invert (q a n : ℕ) [NeZero q] (hn : n.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * χ (n : ZMod q)) =
      phase (n:ℤ) ((a:ℝ)/q) := by
  let G (u : (ZMod q)ˣ) := GoldbachMajorArc.phase (((u : ZMod q).val:ℝ)*((a:ℝ)/q))
  let v := ZMod.unitOfCoprime n hn
  have hχ (χ : DirichletCharacter ℂ q) : χ (n:ZMod q) = χ (v:ZMod q) := rfl
  have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hinv : (∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * χ (v:ZMod q)) = G v := by
    simp only [centerCharacterCoeff, div_mul_eq_mul_div₀,← sum_div]
    apply (div_eq_iff hφ).mpr
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    change (∑ u : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q,
      G u * (star (χ (u:ZMod q))*χ (v:ZMod q))) = G v * _
    have swap (u : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) : star (χ (u:ZMod q))*χ (v:ZMod q) = χ (v:ZMod q)*star (χ (u:ZMod q)) := mul_comm _ _
    simp_rw [swap, ← Finset.mul_sum,orthogonality]
    simp [mul_ite]
  simp_rw [hχ]
  rw [hinv]
  simp only [G,v,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  rw [← phase_modulo (NeZero.pos q)]
  unfold GoldbachMajorArc.phase phase
  push_cast
  congr 1
  ring

end

private theorem windowWave_int_shift (I : Finset ℕ) (w : ℕ → ℝ) (a β : ℝ) (k : ℤ) :
    windowWave I w (a+k+β) = windowWave I w (a+β) := by
  unfold windowWave
  apply Finset.sum_congr rfl
  intro n _
  have hp := (packet_phase_periodic (n:ℤ)).int_mul k (a+β)
  simpa only [mul_one,show a+(k:ℝ)+β=a+β+k by ring] using congrArg (fun z : ℂ => ((w n:ℝ):ℂ)*z) hp

namespace GrhKernel
open MeasureTheory

private noncomputable def tail (y : ℝ) : ℝ := (1 + |y|) ^ (-(3 / 2) : ℝ)

private theorem tail_integrable : Integrable tail := by
  unfold tail
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := (3 / 2 : ℝ)) (by norm_num))

noncomputable def massConstant : ℝ := 10 * (1 + ∫ y, tail y)

theorem massConstant_pos : 0 < massConstant := by
  have hn : 0 ≤ ∫ y, tail y := integral_nonneg (fun y => by dsimp [tail]; positivity)
  dsimp [massConstant]
  linarith

private theorem log_packet_bound {q T : ℝ} (hq : 1 ≤ q) (hT : 0 < T) (c y : ℝ) :
    Real.log (2 * q * (2 + |c + T*y|)) ≤
      5 * Real.log (2 * q * (2 + |c| + T)) * (1 + |y|) ^ (1/2 : ℝ) := by
  let D := 2 + |c| + T
  let z := 1 + |y|
  have hc : 0 ≤ |c| := abs_nonneg _
  have hy : 0 ≤ |y| := abs_nonneg _
  have hD : 2 ≤ D := by dsimp [D]; linarith
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have harg : 2 ≤ 2*q*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ D by linarith)]
  have hL : 1/2 ≤ Real.log (2*q*D) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) harg)
  have hzpow : 1 ≤ z ^ (1/2 : ℝ) := Real.one_le_rpow hz (by norm_num)
  have hzlog : Real.log z ≤ 2 * z ^ (1/2 : ℝ) := by
    have := Real.log_le_rpow_div (by linarith : 0 ≤ z) (by norm_num : 0 < (1/2:ℝ))
    linarith
  have htriangle := abs_add_le c (T*y)
  rw [abs_mul, abs_of_pos hT] at htriangle
  have hwidth : 2 + |c + T*y| ≤ D*z := by
    dsimp [D,z]
    nlinarith [mul_nonneg hc hy]
  calc
    _ ≤ Real.log ((2*q*D)*z) := by
      apply Real.log_le_log (by positivity)
      rw [mul_assoc (2*q)]
      exact mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ = Real.log (2*q*D) + Real.log z := by rw [Real.log_mul (by positivity) (by linarith)]
    _ ≤ _ := by
      change _ ≤ 5 * Real.log (2*q*D) * z ^ (1/2 : ℝ)
      nlinarith [mul_nonneg (show 0 ≤ Real.log (2*q*D) by linarith) (sub_nonneg.mpr hzpow),
        mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ z ^ (1/2:ℝ) by positivity)]

/-- The vertical-line weight in the GRH logarithmic derivative bound costs
one logarithm evaluated at the center and width. The input is the zeroth
and second Fourier derivative bound, normalized at `c + T*y`. -/
theorem log_weighted_mass {K : ℝ → ℂ} {A q T : ℝ} (c : ℝ)
    (hA : 0 ≤ A) (hq : 1 ≤ q) (hT : 0 < T) (hK : AEStronglyMeasurable K)
    (hdecay : ∀ y : ℝ, ‖K (c + T*y)‖ * (1 + y^2) ≤ A) :
    Integrable (fun t : ℝ => ‖K t‖ * Real.log (2*q*(2+|t|))) ∧
    (∫ t : ℝ, ‖K t‖ * Real.log (2*q*(2+|t|))) ≤
      massConstant * A * T * Real.log (2*q*(2+|c|+T)) := by
  let L := Real.log (2*q*(2+|c|+T))
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg c,
      mul_nonneg (show 0 ≤ q-1 by linarith) (show 0 ≤ 2+|c|+T by positivity)]
  have hlog (t : ℝ) : 0 ≤ Real.log (2*q*(2+|t|)) := Real.log_nonneg (by
    nlinarith [abs_nonneg t, mul_nonneg (show 0 ≤ q-1 by linarith) (abs_nonneg t)])
  have hpacket (t : ℝ) : ‖K t‖ * Real.log (2*q*(2+|t|)) ≤
      (10*A*L) * tail ((t-c)/T) := by
    let y := (t-c)/T
    let z := 1 + |y|
    have hy : c + T*y = t := by dsimp [y]; field_simp; ring
    have hz : 0 < z := by dsimp [z]; positivity
    have hshape : z^2 ≤ 2*(1+y^2) := by
      dsimp [z]
      nlinarith [sq_abs y, sq_nonneg (|y|-1)]
    have hbound : ‖K t‖ * z^2 ≤ 2*A := by
      have h := hdecay y
      rw [hy] at h
      nlinarith [mul_nonneg (norm_nonneg (K t)) (sub_nonneg.mpr hshape)]
    have hKle : ‖K t‖ ≤ 2*A * z^(-(2:ℝ)) := by
      rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, Real.rpow_two]
      exact (le_div_iff₀ (by positivity)).mpr hbound
    have hwt := log_packet_bound hq hT c y
    rw [hy] at hwt
    calc
      _ ≤ (2*A * z^(-(2:ℝ))) * (5*L*z^(1/2:ℝ)) :=
        mul_le_mul hKle hwt (hlog t) (by positivity)
      _ = (10*A*L) * (z^(-(2:ℝ)) * z^(1/2:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hz]
        change (10*A*L) * z^(_ : ℝ) = (10*A*L) * z^(-(3/2):ℝ)
        norm_num
  have hiTail : Integrable (fun t : ℝ => tail ((t-c)/T)) :=
    (tail_integrable.comp_div hT.ne').comp_sub_right c
  have hiBound := hiTail.const_mul (10*A*L)
  have hi : Integrable (fun t : ℝ => ‖K t‖ * Real.log (2*q*(2+|t|))) := by
    have hmeas : Measurable (fun t : ℝ => Real.log (2*q*(2+|t|))) :=
      Real.measurable_log.comp (by fun_prop)
    apply hiBound.mono' (hK.norm.mul hmeas.aestronglyMeasurable)
    filter_upwards with t
    change ‖‖K t‖ * Real.log (2*q*(2+|t|))‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hlog t))]
      using hpacket t
  refine ⟨hi,(integral_mono hi hiBound hpacket).trans ?_⟩
  have ht : (∫ t : ℝ, tail ((t-c)/T)) = T * ∫ y, tail y := by
    rw [integral_sub_right_eq_self (fun t : ℝ => tail (t/T)) c,
      Measure.integral_comp_div, abs_of_pos hT, smul_eq_mul]
  rw [integral_const_mul, ht]
  change _ ≤ massConstant * A * T * L
  dsimp [massConstant]
  nlinarith only [mul_nonneg (mul_nonneg hA hT.le) hL]
end GrhKernel

/-! ## The GRH contour estimate for smooth short windows -/

section
open Complex DirichletCharacter Filter MeasureTheory Set GoldbachR581
open scoped Topology Interval ContDiff

-- The left edge is strictly to the right of every nontrivial zero.
private theorem short_contour_log_bound (g : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (σ t : ℝ), 13/25 ≤ σ → σ ≤ 2 → (σ = 13/25 ∨ 1 ≤ |t|) →
      ‖Goldbach.contourLog χ (verticalPoint σ t)‖ ≤ C * Goldbach.logHeight q t := by
  obtain ⟨C,hC,hlog⟩ := Goldbach.uniform_dirichlet_log_control
  refine ⟨51*C+3,by positivity,?_⟩
  intro q _ χ σ t hσ hσ' hedge
  let z := verticalPoint σ t
  have hsep (ρ : ℂ) (hr : 0 < ρ.re) (hz : Goldbach.regularizedL χ ρ = 0) :
      (1/50:ℝ) ≤ ‖z-ρ‖ := by
    have h := Complex.re_le_norm (z-ρ)
    rw [sub_re, Goldbach.regularizedL_zero_line χ g hr hz] at h
    have hzr : z.re = σ := verticalPoint_re ..
    linarith
  have hder := hlog q χ σ t (1/50) ⟨by linarith,hσ'⟩ (by norm_num) hsep
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases h : χ = 1 <;> simp [Goldbach.principalFlag,h]
  have hdist : (1/3:ℝ) ≤ ‖z-1‖ := by
    rcases hedge with rfl | ht
    · have h := Complex.re_le_norm (1-z)
      rw [sub_re,one_re,show z.re = 13/25 from verticalPoint_re ..,norm_sub_rev] at h
      linarith
    · have h := Complex.abs_im_le_norm (z-1)
      rw [sub_im,one_im,sub_zero,show z.im = t from verticalPoint_im ..] at h
      linarith
  have hpole : ‖Goldbach.principalFlag χ/(z-1)‖ ≤ 3 := by
    rw [norm_div]
    apply (div_le_iff₀ (show 0 < ‖z-1‖ by linarith)).mpr
    linarith
  change ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ/(z-1)‖ ≤ _
  have hn := norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) (Goldbach.principalFlag χ/(z-1))
  rw [norm_neg] at hn
  change ‖logDeriv (Goldbach.regularizedL χ) z‖ ≤ _ at hder
  norm_num at hder
  nlinarith only [hn,hpole,hder,Goldbach.logHeight_ge_one q t]

-- On the new rectangle the only residue is the pole of the principal character.
private theorem short_contour_residue (g : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℂ → ℂ) (hK : AnalyticOnNhd ℂ K univ)
    (T : ℝ) (hT : 0 < T) :
    Goldbach.rectBoundaryIntegral (fun z => Goldbach.contourLog χ z*K z) (13/25) 2 (-T) T =
      (2*(Real.pi:ℂ)*I)*(Goldbach.principalFlag χ*K 1) := by
  classical
  have h := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (Goldbach.regularizedL χ) K ∅ (Goldbach.principalFlag χ)
    (a:=13/25) (b:=2) (c := -T) (d:=T)
    (by norm_num) (by norm_num) (neg_lt_zero.mpr hT) hT
    (Goldbach.analytic_regularizedL χ |>.mono (subset_univ _)) (hK.mono (subset_univ _))
    (fun z hz => by
      simp only [Finset.notMem_empty, iff_false]
      intro hzero
      have hzr := hz.1.1
      have hz' := Goldbach.regularizedL_zero_line χ g (show 0 < z.re by linarith) hzero
      linarith)
    (by simp) (by simp) (Goldbach.regularizedL_ne_zero_at_one χ)
  simpa [Goldbach.contourLog] using h

-- The logarithmic weight is integrable for every smooth compactly supported window.
private theorem short_laplace_log_integrable (q : ℕ) [NeZero q] (σ : ℝ) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Integrable (fun t => Goldbach.logHeight q t * ‖laplaceTransform h (verticalPoint σ t)‖) := by
  let K := fun t => laplaceTransform h (verticalPoint σ t)
  let D := fun t => laplaceTransform (deriv h) (verticalPoint σ t)
  have hK : Integrable K := integrable_laplace_vertical hs hc σ
  have hD : Integrable D := integrable_laplace_vertical (contDiff_infty_iff_deriv.mp hs).2 hc.deriv σ
  have hq : (0:ℝ) < q := by exact_mod_cast q.pos_of_neZero
  have hHt : Continuous (Goldbach.logHeight q) := by
    unfold Goldbach.logHeight
    apply Continuous.log (f := fun t : ℝ => 2*(q:ℝ)*(2+|t|)) (by fun_prop)
    intro t
    exact (mul_pos (mul_pos zero_lt_two hq) (by positivity)).ne'
  apply (((hK.norm.const_mul 2).add hD.norm).const_mul (2*(q:ℝ))).mono'
    (hHt.aestronglyMeasurable.mul hK.norm.aestronglyMeasurable)
  filter_upwards with t
  change ‖Goldbach.logHeight q t*‖K t‖‖ ≤ 2*(q:ℝ)*(2*‖K t‖+‖D t‖)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (zero_le_one.trans (Goldbach.logHeight_ge_one q t)) (norm_nonneg _))]
  have hder : |t| *‖K t‖ ≤ ‖D t‖ := by
    rw [show D t = -(verticalPoint σ t) * K t from laplaceTransform_deriv hs hc _,norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_right (by simpa using Complex.abs_im_le_norm (verticalPoint σ t)) (norm_nonneg _)
  have hh : Goldbach.logHeight q t ≤ 2*(q:ℝ)*(2+|t|) := Real.log_le_self (by positivity)
  change Goldbach.logHeight q t * ‖K t‖ ≤ _
  calc
    _ ≤ (2*(q:ℝ)*(2+|t|))*‖K t‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = 2*(q:ℝ)*(2*‖K t‖+|t| *‖K t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hder _) (by positivity)

-- The horizontal edges vanish at every large height, uniformly in their real coordinate.
private theorem short_horizontal_limit {ι : Type*} {l : Filter ι} (u : ι → ℝ)
    (hu : Tendsto (fun i => |u i|) l atTop) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) {a b : ℝ} (hab : tsupport h ⊆ Icc a b)
    {C : ℝ} (hC : 0 < C) (hF : ∀ σ t : ℝ, 13/25 ≤ σ → σ ≤ 2 → 1 ≤ |t| →
      ‖Goldbach.contourLog χ (verticalPoint σ t)‖ ≤ C*Goldbach.logHeight q t) :
    Tendsto (fun i => ∫ σ in (13/25:ℝ)..2, Goldbach.contourLog χ (verticalPoint σ (u i)) *
      laplaceTransform h (verticalPoint σ (u i))) l (𝓝 0) := by
  let D := ((∫ x : ℝ, ‖h x‖)+(∫ x : ℝ, ‖iteratedDeriv 2 h x‖))*Real.exp (2*(|a|+|b|))
  let M := 6*C*(q:ℝ)*D
  have limit : Tendsto (fun i => (2-13/25:ℝ)*M/|u i|) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x:=(2-13/25:ℝ)*M)).mul (tendsto_inv_atTop_zero.comp hu)
  apply squeeze_zero_norm' _ limit
  filter_upwards [hu.eventually_ge_atTop 1] with i ht
  let t := u i
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have hNorm (σ : ℝ) (hσ : σ ∈ Ι (13/25:ℝ) 2) :
      ‖Goldbach.contourLog χ (verticalPoint σ t)*laplaceTransform h (verticalPoint σ t)‖ ≤ M/|t| := by
    rw [Set.uIoc_of_le (by norm_num)] at hσ
    have hσ0 : 0 ≤ σ := by linarith [hσ.1]
    have he (v : ℝ) (hv : |v| ≤ |a|+|b|) : σ*v ≤ 2*(|a|+|b|) := calc
      _ ≤ σ*(|a|+|b|) := mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv) hσ0
      _ ≤ _ := mul_le_mul_of_nonneg_right hσ.2 (by positivity)
    have hExp : max (σ*a) (σ*b) ≤ 2*(|a|+|b|) := max_le (he _ (by linarith [abs_nonneg b]))
      (he _ (by linarith [abs_nonneg a]))
    have hK := laplaceTransform_contour_bound hs hab 2 (verticalPoint σ t)
    rw [verticalPoint_im,verticalPoint_re] at hK
    have hD : |t|^2 * ‖laplaceTransform h (verticalPoint σ t)‖ ≤ D := by
      apply (le_trans _ hK).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
        (add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _))))
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlog : Goldbach.logHeight q t ≤ 6*(q:ℝ)*|t| := by
      apply (Real.log_le_self (by positivity : 0 ≤ 2*(q:ℝ)*(2+|t|))).trans
      nlinarith only [mul_nonneg hq (sub_nonneg.mpr ht)]
    have hF' := (hF σ t hσ.1.le hσ.2 ht).trans (mul_le_mul_of_nonneg_left hlog hC.le)
    rw [norm_mul,le_div_iff₀ ht0]
    calc
      _ ≤ (C*(6*(q:ℝ)*|t|))*‖laplaceTransform h (verticalPoint σ t)‖*|t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF' (norm_nonneg _)) ht0.le
      _ = (6*C*(q:ℝ))*(|t|^2 *‖laplaceTransform h (verticalPoint σ t)‖) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left hD (by positivity)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hNorm).trans_eq (by norm_num; ring)

-- GRH bounds a smooth character sum by the log-weighted transform on Re(s) = 13/25.
private theorem short_mangoldt_laplace_bound (g : Goldbach.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (h : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ h → tsupport h ⊆ Icc a b →
      ‖mangoldtSum χ h - Goldbach.principalFlag χ*laplaceTransform h 1‖ ≤
        B * ∫ t : ℝ, Goldbach.logHeight q t * ‖laplaceTransform h (verticalPoint (13/25) t)‖ := by
  obtain ⟨C,hC,hF⟩ := short_contour_log_bound g
  let c := 1/(2*Real.pi)
  refine ⟨c*C,by dsimp [c]; positivity,?_⟩
  intro q _ χ h a b hs hab
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  let K := laplaceTransform h
  let G := fun z => Goldbach.contourLog χ z*K z
  let U := fun t => G (verticalPoint 2 t)
  let J := fun t => G (verticalPoint (13/25) t)
  let H := fun t => ∫ σ in (13/25:ℝ)..2, G (verticalPoint σ t)
  let main := Goldbach.principalFlag χ*K 1
  let w := fun t => Goldbach.logHeight q t*‖K (verticalPoint (13/25) t)‖
  have hw : Integrable w := short_laplace_log_integrable q _ hs hc
  have he (t : ℝ) : Goldbach.contourLog χ (verticalPoint 2 t) =
      -logDeriv χ.LFunction (verticalPoint 2 t) := by
    let z := verticalPoint 2 t
    have hzr : z.re = 2 := verticalPoint_re ..
    have hn : z ≠ 1 := fun e => by rw [e,one_re] at hzr; norm_num at hzr
    have hreg := Goldbach.logDeriv_regularizedL_eq χ hn
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hn) (by rw [hzr]; norm_num))
    change -logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ/(z-1) = _
    rw [hreg]
    ring
  have hi : Integrable U := by
    obtain ⟨A,_,hA⟩ := norm_logDeriv_dirichletL_le_of_re_ge χ (σ:=2) (by norm_num)
    apply ((integrable_laplace_vertical hs hc 2).norm.const_mul A).mono'
    · have hv : Continuous (verticalPoint 2) := by unfold verticalPoint; fun_prop
      apply Continuous.aestronglyMeasurable
      apply continuous_iff_continuousAt.mpr
      intro t
      let z := verticalPoint 2 t
      have ho : dirichletOrder χ z = 0 := dirichletOrder_eq_zero_of_one_le_re χ
        (by rw [show z.re = 2 from verticalPoint_re ..]; norm_num)
        (Or.inl (fun eq => by have hh := verticalPoint_re 2 t; change z.re = 2 at hh; rw [eq] at hh; norm_num at hh))
      have hov : meromorphicOrderAt χ.LFunction z = 0 := by
        simpa only [ho,WithTop.coe_zero] using (dirichletOrder_spec χ z).symm
      obtain ⟨han,hn⟩ := analytic_ne_zero_of_dirichlet_order_zero hov
      have hder : AnalyticAt ℂ (logDeriv χ.LFunction) z := han.deriv.div han hn
      simpa only [U,G,he,K,Pi.mul_apply,Pi.neg_apply] using
        ((hder.continuousAt.neg.mul (analyticAt_laplaceTransform hs.continuous hc z).continuousAt).comp'
          (f:=verticalPoint 2) hv.continuousAt)
    · filter_upwards with t
      simp only [U,G,he,norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_right (hA _ (verticalPoint_re 2 t).ge) (norm_nonneg _)
  have hsum : mangoldtSum χ h = c • ∫ t : ℝ, U t := by
    rw [mangoldtSum_eq_rightLine χ hs hc (by norm_num : (1:ℝ)<2)]
    simp only [U,G,he,c,Complex.real_smul,one_div,K,Complex.ofReal_inv]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => mul_comm _ _)
  let v := fun n : ℕ => (n:ℝ)+1
  have hv : Tendsto v atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hv' : Tendsto (fun n => -v n) atTop atBot := tendsto_neg_atTop_atBot.comp hv
  have hv0 (n : ℕ) : 0 < v n := by dsimp [v]; positivity
  have hhor (d : ℕ → ℝ) (hd : Tendsto (fun i => |d i|) atTop atTop) :
      Tendsto (fun n => H (d n)) atTop (𝓝 0) := short_horizontal_limit d hd χ hs hab hC
        (fun σ t hσ hσ' ht => hF _ _ _ _ hσ hσ' (Or.inr ht))
  have hpos := hhor v (by simpa only [abs_of_pos (hv0 _)] using hv)
  have hneg := hhor (fun n => -v n) (by simpa only [abs_neg,abs_of_pos (hv0 _)] using hv)
  let err := fun n => I*(H (-v n)-H (v n))
  have hE : Tendsto err atTop (𝓝 0) := by simpa only [err,sub_zero,mul_zero] using (hneg.sub hpos).const_mul I
  have hrect (n : ℕ) : (∫ t in -v n..v n, U t) =
      (∫ t in -v n..v n, J t)+(2*Real.pi) • (main-(0:ℂ))+err n := by
    have hR := short_contour_residue g χ K (fun z _ => analyticAt_laplaceTransform hs.continuous hc z)
      (v n) (hv0 n)
    simpa only [sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,main,err,U,J,H,G,
      verticalPoint,Complex.ofReal_div,Complex.ofReal_ofNat] using Goldbach.right_vertical_integral_of_rect hR
  have hbound (n : ℕ) : ‖∫ t in -v n..v n, J t‖ ≤ C * ∫ t, w t := by
    have hM := hw.const_mul C
    have hmono (t : ℝ) : ‖J t‖ ≤ C*w t := by
      rw [show ‖J t‖ = ‖Goldbach.contourLog χ (verticalPoint (13/25) t)‖ * ‖K (verticalPoint (13/25) t)‖ from norm_mul ..]
      rw [show C*w t = C*Goldbach.logHeight q t*‖K (verticalPoint (13/25) t)‖ by dsimp [w]; ring]
      exact mul_le_mul_of_nonneg_right (hF q χ _ _ le_rfl (by norm_num) (Or.inl rfl)) (norm_nonneg _)
    rw [intervalIntegral.integral_of_le (by linarith [hv0 n])]
    calc
      _ ≤ ∫ t in Ioc (-v n) (v n), C*w t := norm_integral_le_of_norm_le hM.integrableOn (Eventually.of_forall hmono)
      _ ≤ ∫ t, C*w t := setIntegral_le_integral hM (ae_of_all _ (fun t => mul_nonneg hC.le
        (mul_nonneg (zero_le_one.trans (Goldbach.logHeight_ge_one q t)) (norm_nonneg _))))
      _ = _ := integral_const_mul _ _
  have hresult := Goldbach.vertical_contour_error_le hi hv' hv hE (Eventually.of_forall hrect)
    (Eventually.of_forall hbound) (Eventually.of_forall (fun _ : ℕ => (by simp : ‖(0:ℂ)‖ ≤ 0)))
  rw [hsum]
  simpa only [add_zero, mul_assoc,c] using hresult

private def shortLaplace (h : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, h u*Complex.exp (z*u)

private theorem short_laplace_split {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h) (z : ℂ) :
    shortLaplace h z = laplaceTransform (fun u => (h u).re) z +
      I*laplaceTransform (fun u => (h u).im) z := by
  let r := fun u : ℝ => ((h u).re : ℂ)*Complex.exp (z*u)
  let j := fun u : ℝ => ((h u).im : ℂ)*Complex.exp (z*u)
  have he : Continuous (fun u : ℝ => Complex.exp (z*u)) := by fun_prop
  have hs (k : ℂ → ℝ) (hk : Continuous k) (hk0 : k 0 = 0) :
      Integrable (fun u : ℝ => (k (h u) : ℂ)*Complex.exp (z*u)) := by
    apply ((continuous_ofReal.comp (hk.comp hh)).mul he).integrable_of_hasCompactSupport
    apply HasCompactSupport.mul_right
    apply hc.mono
    intro u hu
    change h u ≠ 0
    intro e
    exact hu (by simp [e,hk0])
  have hr : Integrable r := hs _ Complex.continuous_re Complex.zero_re
  have hj : Integrable j := hs _ Complex.continuous_im Complex.zero_im
  change _ = (∫ u, r u)+I*∫ u, j u
  rw [←integral_const_mul,←integral_add hr (hj.const_mul I)]
  apply integral_congr_ae
  filter_upwards with u
  change h u * _ = _+_
  rw [← Complex.re_add_im (h u)] at ⊢
  dsimp only [r,j]
  ring

private theorem short_real_laplace_reflect (h : ℝ → ℝ) (σ t : ℝ) :
    (starRingEnd ℂ) (laplaceTransform h (verticalPoint σ (-t))) = laplaceTransform h (verticalPoint σ t) := by
  unfold laplaceTransform
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with u
  simp [verticalPoint,← Complex.exp_conj]

-- Double integration by parts after removing an arbitrary carrier frequency.
open scoped FourierTransform InnerProductSpace in
private theorem short_laplace_shifted_decay (h : ℝ → ℂ) (σ T R : ℝ) (hR : 0 < R)
    (hf : ContDiff ℝ 2 (fun u : ℝ => h u * Complex.exp (verticalPoint σ T*u)))
    (hi : ∀ k ≤ 2, Integrable (iteratedDeriv k (fun u : ℝ => h u * Complex.exp (verticalPoint σ T*u)))) :
    let f := fun u : ℝ => h u * Complex.exp (verticalPoint σ T*u)
    ∀ t : ℝ, ‖shortLaplace h (verticalPoint σ t)‖ ≤
      ((∫ u, ‖f u‖) + (∫ u, ‖iteratedDeriv 2 f u‖)/R^2)/(1+((t-T)/R)^2) := by
  intro f t
  let ξ := (T-t)/(2*Real.pi)
  have hF : shortLaplace h (verticalPoint σ t) = 𝓕 f ξ := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with u
    have hξ : -2*Real.pi*inner ℝ u ξ = (t-T)*u := by
      rw [Real.inner_apply]
      dsimp [ξ]
      field_simp
      ring
    rw [hξ,smul_eq_mul]
    change h u*Complex.exp _ = _*(h u*Complex.exp _)
    rw [show ∀ (A B C : ℂ), A*(B*C) = B*(A*C) by intros; ring, ← Complex.exp_add]
    congr 2
    unfold verticalPoint
    push_cast
    ring
  have hder := congrFun (Real.fourier_iteratedDeriv (N:=(2:ℕ∞)) hf
    (fun k hk => hi k (by exact_mod_cast hk)) (n:=2) (by norm_num)) ξ
  have heq : 2*(Real.pi:ℂ)*I*(ξ:ℂ) = ((T-t:ℝ):ℂ)*I := by
    dsimp [ξ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hfreq : (t-T)^2 * ‖𝓕 f ξ‖ ≤ ∫ u, ‖iteratedDeriv 2 f u‖ := by
    have hb := Real.norm_fourier_le_integral_norm (iteratedDeriv 2 f) ξ
    rw [hder,heq,norm_smul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at hb
    simpa only [sub_sq_comm T t] using hb
  have h0 := Real.norm_fourier_le_integral_norm f ξ
  rw [hF,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)),mul_add,mul_one,div_pow,mul_div_assoc']
  apply add_le_add h0
  exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using hfreq) (sq_pos_of_pos hR).le

private theorem short_complex_mangoldt_bound (g : Goldbach.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (h : ℝ → ℂ) (a b : ℝ), ContDiff ℝ ∞ h → tsupport h ⊆ Icc a b →
      ‖mangoldtSum χ (fun s => (h s).re) + I*mangoldtSum χ (fun s => (h s).im) -
        Goldbach.principalFlag χ*shortLaplace h 1‖ ≤
        B * ∫ t : ℝ, Goldbach.logHeight q t * ‖shortLaplace h (verticalPoint (13/25) t)‖ := by
  obtain ⟨C,hC,hchar⟩ := short_mangoldt_laplace_bound g
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ h a b hs hab
  let r := fun s => (h s).re
  let j := fun s => (h s).im
  let σ : ℝ := 13/25
  let W := Goldbach.logHeight q
  let R := fun t => laplaceTransform r (verticalPoint σ t)
  let J := fun t => laplaceTransform j (verticalPoint σ t)
  let K := fun t => shortLaplace h (verticalPoint σ t)
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have bnd (k : ℂ → ℝ) (hk : k 0 = 0) : tsupport (fun s => k (h s)) ⊆ Icc a b := by
    apply Set.Subset.trans (closure_mono _) hab
    intro u hu
    change h u ≠ 0
    intro e
    exact hu (by simp [e,hk])
  have hr := bnd Complex.re rfl
  have hj := bnd Complex.im rfl
  have hr' : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hs
  have hj' : ContDiff ℝ ∞ j := Complex.imCLM.contDiff.comp hs
  have hcomp (f : ℝ → ℝ) (hf : tsupport f ⊆ Icc a b) : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hf
  have wr : Integrable (fun t => W t*‖R t‖) := short_laplace_log_integrable q σ hr' (hcomp r hr)
  have wj : Integrable (fun t => W t*‖J t‖) := short_laplace_log_integrable q σ hj' (hcomp j hj)
  have he (t : ℝ) : K t = R t+I*J t := short_laplace_split hs.continuous hc _
  have hf (t : ℝ) : (starRingEnd ℂ) (K (-t)) = R t-I*J t := by
    rw [he,map_add,map_mul]
    change (starRingEnd ℂ) (laplaceTransform r (verticalPoint σ (-t))) +
      (starRingEnd ℂ) I*(starRingEnd ℂ) (laplaceTransform j (verticalPoint σ (-t))) = _
    rw [short_real_laplace_reflect, short_real_laplace_reflect, Complex.conj_I]
    ring
  have hR (t : ℝ) : ‖R t‖+‖J t‖ ≤ ‖K t‖+‖K (-t)‖ := by
    have eqR : 2*R t = K t+(starRingEnd ℂ) (K (-t)) := by rw [he,hf]; ring
    have eqJ : 2*(I*J t) = K t-(starRingEnd ℂ) (K (-t)) := by rw [he,hf]; ring
    have a := (congrArg norm eqR).trans_le (norm_add_le ..)
    have b := (congrArg norm eqJ).trans_le (norm_sub_le ..)
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_I,one_mul,Complex.norm_conj] at a b
    linarith
  have hcR : Continuous R := (differentiable_laplaceTransform hr'.continuous (hcomp r hr)).continuous.comp
    (by unfold verticalPoint; fun_prop)
  have hcJ : Continuous J := (differentiable_laplaceTransform hj'.continuous (hcomp j hj)).continuous.comp
    (by unfold verticalPoint; fun_prop)
  have hcK : Continuous K := by
    rw [show K = fun t => R t+I*J t from funext he]
    exact hcR.add (continuous_const.mul hcJ)
  have hq : (0:ℝ) < q := by exact_mod_cast q.pos_of_neZero
  have hW : Continuous W := by
    apply Continuous.log (f := fun t : ℝ => 2*(q:ℝ)*(2+|t|)) (by fun_prop)
    intro t
    exact (mul_pos (mul_pos zero_lt_two hq) (by positivity)).ne'
  have hpos (t : ℝ) : 0 ≤ W t := zero_le_one.trans (Goldbach.logHeight_ge_one q t)
  have wk : Integrable (fun t => W t*‖K t‖) := by
    apply (wr.add wj).mono' ((hW.mul hcK.norm).aestronglyMeasurable)
    filter_upwards with t
    change ‖W t*‖K t‖‖ ≤ W t*‖R t‖+W t*‖J t‖
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hpos t) (norm_nonneg _)),←mul_add,he]
    apply mul_le_mul_of_nonneg_left _ (hpos t)
    simpa only [norm_mul,Complex.norm_I,one_mul] using norm_add_le (R t) (I*J t)
  have wkm : Integrable (fun t => W t*‖K (-t)‖) := by
    simpa only [W,Goldbach.logHeight,abs_neg] using wk.comp_neg
  have hflip : (∫ t : ℝ, W t*‖K (-t)‖) = ∫ t : ℝ, W t*‖K t‖ := by
    simpa only [W,Goldbach.logHeight,abs_neg] using integral_neg_eq_self (fun t => W t*‖K t‖) volume
  have hmass : (∫ t, W t*‖R t‖)+(∫ t, W t*‖J t‖) ≤ 2*∫ t, W t*‖K t‖ := by
    rw [←integral_add wr wj,two_mul]
    calc
      _ ≤ ∫ t, W t*‖K t‖+W t*‖K (-t)‖ := by
        apply integral_mono (wr.add wj) (wk.add wkm)
        intro t
        simpa only [mul_add,Pi.add_apply] using mul_le_mul_of_nonneg_left (hR t) (hpos t)
      _ = _ := by rw [integral_add wk wkm,hflip]
  have hreal := hchar q χ r a b hr' hr
  have himag := hchar q χ j a b hj' hj
  have split := short_laplace_split hs.continuous hc (1:ℂ)
  change shortLaplace h 1 = laplaceTransform r 1+I*laplaceTransform j 1 at split
  rw [split]
  have hrearr (A B F P Q : ℂ) : A+I*B-F*(P+I*Q) = (A-F*P)+I*(B-F*Q) := by ring
  rw [hrearr]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (add_le_add hreal himag).trans
  change C*(∫ t, W t*‖R t‖)+C*(∫ t, W t*‖J t‖) ≤ (2*C)*∫ t, W t*‖K t‖
  rw [←mul_add,mul_comm 2 C,mul_assoc]
  exact mul_le_mul_of_nonneg_left hmass hC.le

-- The arithmetic bound now uses only two ordinary integrals of the demodulated weight.
private theorem short_character_window_derivative_bound (g : Goldbach.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (h : ℝ → ℂ) (a b T R : ℝ), ContDiff ℝ ∞ h → tsupport h ⊆ Icc a b → 0 < R →
      let f := fun u : ℝ => h u*Complex.exp (verticalPoint (13/25) T*u)
      let A := (∫ u, ‖f u‖)+(∫ u, ‖iteratedDeriv 2 f u‖)/R^2
      ‖mangoldtSum χ (fun u => (h u).re)+I*mangoldtSum χ (fun u => (h u).im) -
        Goldbach.principalFlag χ*shortLaplace h 1‖ ≤
        B*A*R*Real.log (2*(q:ℝ)*(2+|T|+R)) := by
  obtain ⟨C,hC,hchar⟩ := short_complex_mangoldt_bound g
  refine ⟨C*GrhKernel.massConstant,mul_pos hC GrhKernel.massConstant_pos,?_⟩
  intro q _ χ h a b T R hs hab hR f A
  have hc : HasCompactSupport h := isCompact_Icc.of_isClosed_subset isClosed_closure hab
  have hf : ContDiff ℝ ∞ f := by
    apply hs.mul
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfc : HasCompactSupport f := hc.mul_right
  have hi (k : ℕ) : Integrable (iteratedDeriv k f) := by
    apply (hf.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
    induction k with
    | zero => simpa using hfc
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  let K := fun t => shortLaplace h (verticalPoint (13/25) t)
  have hA : 0 ≤ A := add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (sq_nonneg _))
  have hcK : Continuous K := by
    have aux (k : ℂ → ℝ) (hk : Continuous k) (hz : k 0 = 0) :
        Continuous (fun t => laplaceTransform (fun u => k (h u)) (verticalPoint (13/25) t)) := by
      have hck : HasCompactSupport (fun u => k (h u)) := by
        apply hc.mono
        intro u hu e
        exact hu (by simp [e,hz])
      exact (differentiable_laplaceTransform (hk.comp hs.continuous) hck).continuous.comp
        (by unfold verticalPoint; fun_prop)
    rw [show K = fun t => laplaceTransform (fun u => (h u).re) (verticalPoint (13/25) t) +
          I*laplaceTransform (fun u => (h u).im) (verticalPoint (13/25) t) from
      funext (fun _ => short_laplace_split hs.continuous hc _)]
    exact (aux _ Complex.continuous_re rfl).add (continuous_const.mul (aux _ Complex.continuous_im rfl))
  have hdecay (y : ℝ) : ‖K (T+R*y)‖*(1+y^2) ≤ A := by
    have H := short_laplace_shifted_decay h (13/25) T R hR (hf.of_le (by simp))
      (fun k _ => hi k) (T+R*y)
    have hid : (T+R*y-T)/R = y := by field_simp; ring
    rw [hid] at H
    exact (le_div_iff₀ (by positivity)).mp H
  have hq : (1:ℝ) ≤ q := by exact_mod_cast q.pos_of_neZero
  have hmass := (GrhKernel.log_weighted_mass T hA hq hR hcK.aestronglyMeasurable hdecay).2
  apply (hchar q χ h a b hs hab).trans
  calc
    _ = C*(∫ t, ‖K t‖*Real.log (2*(q:ℝ)*(2+|t|))) := by simp only [K,Goldbach.logHeight,mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmass hC.le).trans_eq (by ring)

end

/-! ## Smoothing the endpoints of the prime windows -/

section
open Real MeasureTheory Set
open scoped ContDiff
open private norm_phase from Conjectures.Goldbach.ArcMajorFloor

private def windowTaper (L R U y : ℝ) : ℝ :=
  Real.smoothTransition ((y-L)/U)*Real.smoothTransition ((R-y)/U)

private theorem windowTaper_range (L R U y : ℝ) : windowTaper L R U y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩

private theorem windowTaper_smooth (L R U : ℝ) : ContDiff ℝ ∞ (windowTaper L R U) :=
  (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const U)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const U))

private theorem windowTaper_eq_one {L R U y : ℝ} (hU : 0<U) (hl : L+U≤y) (hr : y+U≤R) :
    windowTaper L R U y = 1 := by
  unfold windowTaper
  rw [smoothTransition.one_of_one_le ((le_div_iff₀ hU).mpr (by linarith)),
    smoothTransition.one_of_one_le ((le_div_iff₀ hU).mpr (by linarith)),mul_one]

private theorem windowTaper_eq_zero {L R U y : ℝ} (hU : 0<U) (ho : y≤L ∨ R≤y) :
    windowTaper L R U y = 0 := by
  unfold windowTaper
  rcases ho with h|h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hU.le),zero_mul]
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hU.le),mul_zero]

private def taperedPhase (L R U β y : ℝ) : ℂ :=
  (windowTaper L R U y:ℂ) * GoldbachMajorArc.phase (y*β)

private theorem taperedPhase_contDiff (L R U β : ℝ) : ContDiff ℝ ∞ (taperedPhase L R U β) := by
  unfold taperedPhase GoldbachMajorArc.phase
  have hc : ContDiff ℝ ∞ (fun y : ℝ => 2*Real.pi*(y*β)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (windowTaper_smooth ..)).mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const))

private theorem taperedPhase_log_support {L R U β : ℝ} (hL : 0<L) (hR : 0<R) (hU : 0<U) :
    tsupport (fun s => taperedPhase L R U β (Real.exp s)) ⊆ Icc (Real.log L) (Real.log R) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra ho
  apply hs
  change taperedPhase L R U β (Real.exp s)=0
  rw [taperedPhase,windowTaper_eq_zero hU,Complex.ofReal_zero,zero_mul]
  rcases lt_or_ge s (Real.log L) with h|h
  · exact Or.inl ((Real.lt_log_iff_exp_lt hL).mp h).le
  · exact Or.inr ((Real.log_le_iff_le_exp hR).mp (lt_of_not_ge (fun hu => ho ⟨h,hu⟩)).le)

private theorem taperedPhase_pole {L R U β : ℝ} (hL : 0<L) (hLR : L≤R) (hU : 0<U) :
    (∫ s : ℝ, taperedPhase L R U β (Real.exp s)*Complex.exp (s:ℂ)) =
      ∫ y in L..R, taperedPhase L R U β y := by
  have hR := hL.trans_le hLR
  have hs := taperedPhase_log_support (β:=β) hL hR hU
  have hlr := Real.log_le_log hL hLR
  let h := fun s : ℝ => taperedPhase L R U β (Real.exp s)*Complex.exp (s:ℂ)
  have hsub : Function.support h ⊆ Icc (Real.log L) (Real.log R) := by
    intro s hmem
    apply hs
    apply subset_closure
    intro hz
    exact hmem (by simp [h,hz])
  change (∫ s, h s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (Real.log L) (Real.log R)) (fun s hn => Classical.byContradiction (fun he => hn (hsub he))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  have he : ∀ s, h s = Real.exp s • taperedPhase L R U β (Real.exp s) := by
    intro s
    simp [h,Complex.real_smul,Complex.ofReal_exp,mul_comm]
  simp_rw [he]
  simpa only [Function.comp_apply,Real.exp_log hL,Real.exp_log hR] using
    (intervalIntegral.integral_deriv_smul_comp (a:=Real.log L) (b:=Real.log R)
      (f:=Real.exp) (f':=Real.exp) (g:=taperedPhase L R U β)
      (fun s _ => Real.hasDerivAt_exp s) Real.continuous_exp.continuousOn
      (taperedPhase_contDiff ..).continuous)

-- Two transition intervals have total length at most 2U.
private theorem taper_removal_integral {L R U β : ℝ} (hU : 0<U) (hwidth : L+2*U≤R) :
    ‖(∫ y in L..R, taperedPhase L R U β y) -
      ∫ y in L..R, GoldbachMajorArc.phase (y*β)‖ ≤ 2*U := by
  let g := fun y => taperedPhase L R U β y - GoldbachMajorArc.phase (y*β)
  have cf : Continuous (fun y : ℝ => GoldbachMajorArc.phase (y*β)) := by unfold GoldbachMajorArc.phase; fun_prop
  have cg : Continuous g := (taperedPhase_contDiff ..).continuous.sub cf
  have hn (y : ℝ) : ‖g y‖ ≤ 1 := by
    have hr := windowTaper_range L R U y
    dsimp [g,taperedPhase]
    rw [← sub_one_mul,norm_mul,norm_phase,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith [hr.1]
  have hj (a b : ℝ) (hab : a≤b) : ‖∫ y in a..b,g y‖ ≤ b-a := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) (a:=a) (b:=b) (fun y _ => hn y))
  have hm : (∫ y in (L+U)..(R-U), g y) = 0 := by
    apply (intervalIntegral.integral_congr_Ioo_of_le (g:=fun _ : ℝ => (0:ℂ)) (by linarith) ?_).trans intervalIntegral.integral_zero
    intro y hy
    simp [g,taperedPhase,windowTaper_eq_one hU hy.1.le (by linarith [hy.2])]
  rw [← intervalIntegral.integral_sub ((taperedPhase_contDiff ..).continuous.intervalIntegrable _ _)
    (cf.intervalIntegrable _ _)]
  change ‖∫ y in L..R, g y‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=R-U) (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b:=L+U) (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    hm,add_zero]
  exact (norm_add_le _ _).trans ((add_le_add (hj L (L+U) (by linarith)) (hj (R-U) R (by linarith))).trans (by linarith))

private theorem integral_phase_sum_error (l r : ℕ) (hlr : l≤r) (β : ℝ) :
    ‖(∫ y in (l:ℝ)..((r:ℝ)+1), GoldbachMajorArc.phase (y*β)) -
      windowWave (Finset.Icc l r) (fun _=>1) β‖ ≤ ((r+1-l:ℕ):ℝ)*(2*Real.pi*|β|) := by
  let f := fun y : ℝ => GoldbachMajorArc.phase (y*β)
  have cf : Continuous f := by unfold f GoldbachMajorArc.phase; fun_prop
  have incl (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (j:ℝ) ((j:ℝ)+1)) :
      ‖f y-f j‖ ≤ 2*Real.pi*|β| := by
    have eq : f y-f j = f j * (GoldbachMajorArc.phase ((y-j)*β)-1) := by
      unfold f
      rw [mul_sub_one]
      congr 1
      unfold GoldbachMajorArc.phase
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [eq,norm_mul,norm_phase,one_mul]
    unfold GoldbachMajorArc.phase
    rw [mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)),
      abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    nlinarith only [mul_le_mul_of_nonneg_left (show (y-j)*|β| ≤ 1*|β| from
      mul_le_mul_of_nonneg_right (by linarith [hy.2]) (abs_nonneg β)) (by positivity : 0≤2*Real.pi)]
  have hcell (j : ℕ) : ‖(∫ y in (j:ℝ)..((j:ℝ)+1), f y) - f j‖ ≤ 2*Real.pi*|β| := by
    have h0 : (∫ _y in (j:ℝ)..((j:ℝ)+1), f j)=f j := by simp
    rw [← h0,← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    convert intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*Real.pi*|β|) (a:=(j:ℝ)) (b:=(j:ℝ)+1)
      (fun y hy => incl j y (by rw [Set.uIoc_of_le (by linarith)] at hy; exact ⟨hy.1.le,hy.2⟩)) using 1
    simp
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun j : ℕ => (j:ℝ))
    (show l ≤ r+1 by omega) (fun j _ => cf.intervalIntegrable (μ:=volume) _ _)
  have hf (j : ℕ) : f j=phase (j:ℤ) β := by unfold f GoldbachMajorArc.phase phase; push_cast; congr 1; ring
  simp only [Nat.cast_add,Nat.cast_one] at he
  rw [← he]
  unfold windowWave
  simp only [Complex.ofReal_one,one_mul,← hf,← Finset.Ico_add_one_right_eq_Icc,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s:=Finset.Ico l (r+1)) (fun j _ => hcell j)

private theorem tapered_window_main_error (l r U : ℕ) (β : ℝ) (hl : 1≤l) (hlr : l≤r)
    (hU : 0<U) (hgap : l+2*U≤r+1) :
    let h := fun s : ℝ => taperedPhase l ((r:ℝ)+1) U β (Real.exp s)
    ‖(∫ s : ℝ, h s * Complex.exp (1*(s:ℂ))) - windowWave (Finset.Icc l r) (fun _=>1) β‖ ≤
      2*(U:ℝ)+((r+1-l:ℕ):ℝ)*(2*Real.pi*|β|) := by
  intro h
  simp only [h,one_mul]
  have hL : 0<(l:ℝ) := by exact_mod_cast hl
  have hR : (l:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast (show l≤r+1 by omega)
  have hU' : 0<(U:ℝ) := by exact_mod_cast hU
  rw [taperedPhase_pole hL hR hU']
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ y in (l:ℝ)..((r:ℝ)+1), GoldbachMajorArc.phase (y*β)) _).trans
    (add_le_add (taper_removal_integral hU' (by exact_mod_cast hgap)) (integral_phase_sum_error l r hlr β))

private theorem tapered_natural_samples (l r U : ℕ) (β : ℝ) (hl : 2≤l) (hU : 0<U) :
    let h := fun s : ℝ => taperedPhase l ((r:ℝ)+1) U β (Real.exp s)
    let w := fun n : ℕ => windowTaper l ((r:ℝ)+1) U n
    (∀ n : ℕ, n ∉ Finset.Icc l r → h (Real.log n)=0) ∧
    (∀ n ∈ Finset.Icc l r, h (Real.log n)=(w n:ℂ)*phase (n:ℤ) β) ∧
    (∀ n ∈ Finset.Icc l r, w n ∈ Set.Icc 0 1) ∧
    (∀ n ∈ Finset.Icc l r, l+U≤n → n+U≤r → w n=1) := by
  intro h w
  have hU' : 0<(U:ℝ) := by exact_mod_cast hU
  refine ⟨?_,?_,fun n _ => windowTaper_range ..,?_⟩
  · intro n hn
    dsimp [h,taperedPhase]
    rw [windowTaper_eq_zero hU',Complex.ofReal_zero,zero_mul]
    by_cases hz : n=0
    · subst n
      left
      simp
      exact_mod_cast (show 1≤l by omega)
    · rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hz)]
      by_cases hnl : n<l
      · left; exact_mod_cast hnl.le
      · right
        exact_mod_cast (show r+1 ≤ n by
          by_contra! h'
          exact hn (Finset.mem_Icc.mpr ⟨le_of_not_gt hnl,by omega⟩))
  · intro n hn
    have hnp : 0<n := by have := (Finset.mem_Icc.mp hn).1; omega
    dsimp only [h,w,taperedPhase]
    rw [Real.exp_log (by exact_mod_cast hnp)]
    congr 1
    unfold GoldbachMajorArc.phase phase
    push_cast
    congr 1
    ring
  · intro n _ hn hn'
    apply windowTaper_eq_one hU' (by exact_mod_cast hn)
    exact_mod_cast (show n+U ≤ r+1 by omega)

end

section
open Real Set
open scoped ContDiff

private theorem transition_derivatives_bounded :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y : ℝ, |deriv smoothTransition y| ≤ M ∧
      |deriv (deriv smoothTransition) y| ≤ M := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := hs.iterate_deriv 1
  have hdd := hs.iterate_deriv 2
  have hd' : Continuous (deriv smoothTransition) := hd.continuous
  have hdd' : Continuous (deriv (deriv smoothTransition)) := hdd.continuous
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1) hd'.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) 1) hdd'.continuousOn
  let M := max 1 (max B D)
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨M,hM,?_⟩
  intro y
  by_cases hy : y ∈ Icc (0:ℝ) 1
  · exact ⟨(hB _ hy).trans ((le_max_left _ _).trans (le_max_right ..)),
      (hD _ hy).trans ((le_max_right _ _).trans (le_max_right ..))⟩
  · have away (S : Set ℝ) (hS : IsOpen S) (c : ℝ) (hc : S.EqOn smoothTransition (fun _ => c))
        (hyS : y∈S) : deriv smoothTransition y = 0 ∧ deriv (deriv smoothTransition) y = 0 := by
      exact ⟨by simpa using hc.deriv hS hyS,by simpa using ((hc.deriv hS).deriv hS) hyS⟩
    have hz : deriv smoothTransition y = 0 ∧ deriv (deriv smoothTransition) y = 0 := by
      by_cases h : y<0
      · exact away (Iio 0) isOpen_Iio 0 (fun x hx => smoothTransition.zero_of_nonpos hx.le) h
      · exact away (Ioi 1) isOpen_Ioi 1 (fun x hx => smoothTransition.one_of_one_le hx.le)
          (lt_of_not_ge (fun h' => hy ⟨le_of_not_gt h,h'⟩))
    simpa [hz.1,hz.2] using (zero_le_one.trans hM)

private theorem windowTaper_derivatives :
    ∃ K : ℝ, 0 < K ∧ ∀ L R U : ℝ, 0<U → ∀ y : ℝ,
      |deriv (windowTaper L R U) y| ≤ K/U ∧
      |deriv (deriv (windowTaper L R U)) y| ≤ K/U^2 := by
  obtain ⟨M,hM,hbound⟩ := transition_derivatives_bounded
  have hM0 : 0<M := zero_lt_one.trans_le hM
  refine ⟨2*M+2*M^2,by positivity,?_⟩
  intro L R U hU y
  let a := fun y : ℝ => (y-L)/U
  let b := fun y : ℝ => (R-y)/U
  let A := fun y : ℝ => smoothTransition (a y)
  let B := fun y : ℝ => smoothTransition (b y)
  let A₁ := fun y : ℝ => deriv smoothTransition (a y)/U
  let B₁ := fun y : ℝ => -(deriv smoothTransition (b y)/U)
  let A₂ := fun y : ℝ => deriv (deriv smoothTransition) (a y)/U^2
  let B₂ := fun y : ℝ => deriv (deriv smoothTransition) (b y)/U^2
  have ha (v : ℝ) : HasDerivAt a (1/U) v :=
    ((hasDerivAt_id v).sub_const L).div_const U
  have hb (v : ℝ) : HasDerivAt b (-(1/U)) v := by
    simpa [b,div_eq_mul_inv] using ((hasDerivAt_id v).const_sub R).div_const U
  have ds : Differentiable ℝ smoothTransition := smoothTransition.contDiff.differentiable (n:=1) (by simp)
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have dds : Differentiable ℝ (deriv smoothTransition) :=
    (hS.iterate_deriv 1).differentiable (by simp)
  have hA (v : ℝ) : HasDerivAt A (A₁ v) v := by
    simpa [A,A₁,Function.comp_def,div_eq_mul_inv] using (ds (a v)).hasDerivAt.comp v (ha v)
  have hB (v : ℝ) : HasDerivAt B (B₁ v) v := by
    simpa [B,B₁,Function.comp_def,div_eq_mul_inv] using (ds (b v)).hasDerivAt.comp v (hb v)
  have hA₁ (v : ℝ) : HasDerivAt A₁ (A₂ v) v := by
    convert (((dds (a v)).hasDerivAt.comp v (ha v)).div_const U) using 1
    dsimp [A₂]; ring
  have hB₁ (v : ℝ) : HasDerivAt B₁ (B₂ v) v := by
    convert ((((dds (b v)).hasDerivAt.comp v (hb v)).div_const U).neg) using 1
    · funext z; rfl
    · dsimp [B₂]; ring
  have hp : deriv (windowTaper L R U) = fun v => A₁ v*B v + A v*B₁ v :=
    funext fun v => ((hA v).mul (hB v)).deriv
  have hp₂ : deriv (deriv (windowTaper L R U)) y =
      (A₂ y*B y + A₁ y*B₁ y) + (A₁ y*B₁ y + A y*B₂ y) := by
    rw [hp]
    exact (((hA₁ y).mul (hB y)).add ((hA y).mul (hB₁ y))).deriv
  have bA : |A y| ≤ 1 := (abs_of_nonneg (smoothTransition.nonneg _)) ▸ smoothTransition.le_one _
  have bB : |B y| ≤ 1 := (abs_of_nonneg (smoothTransition.nonneg _)) ▸ smoothTransition.le_one _
  have bA₁ : |A₁ y| ≤ M/U := by simpa [A₁,abs_div,abs_of_pos hU] using div_le_div_of_nonneg_right (hbound (a y)).1 hU.le
  have bB₁ : |B₁ y| ≤ M/U := by simpa [B₁,abs_div,abs_of_pos hU] using div_le_div_of_nonneg_right (hbound (b y)).1 hU.le
  have bA₂ : |A₂ y| ≤ M/U^2 := by simpa [A₂,abs_div,abs_of_nonneg (sq_nonneg U)] using div_le_div_of_nonneg_right (hbound (a y)).2 (sq_nonneg U)
  have bB₂ : |B₂ y| ≤ M/U^2 := by simpa [B₂,abs_div,abs_of_nonneg (sq_nonneg U)] using div_le_div_of_nonneg_right (hbound (b y)).2 (sq_nonneg U)
  constructor
  · rw [hp]
    calc
      _ ≤ |A₁ y| * |B y| + |A y| * |B₁ y| := by simpa only [abs_mul] using abs_add_le (A₁ y*B y) (A y*B₁ y)
      _ ≤ M/U*1 + 1*(M/U) := add_le_add (mul_le_mul bA₁ bB (abs_nonneg _) (by positivity))
        (mul_le_mul bA bB₁ (abs_nonneg _) zero_le_one)
      _ ≤ _ := by apply (le_div_iff₀ hU).mpr; field_simp; nlinarith [sq_nonneg M]
  · rw [hp₂]
    calc
      _ ≤ (|A₂ y| * |B y| + |A₁ y| * |B₁ y|) + (|A₁ y| * |B₁ y|+|A y| * |B₂ y|) := by
        apply (abs_add_le _ _).trans
        simpa only [abs_mul] using add_le_add (abs_add_le (A₂ y*B y) (A₁ y*B₁ y))
          (abs_add_le (A₁ y*B₁ y) (A y*B₂ y))
      _ ≤ (M/U^2*1+(M/U)*(M/U))+((M/U)*(M/U)+1*(M/U^2)) := by
        gcongr
      _ = _ := by ring

end

/-! ## Returning to the sum over genuine primes -/

section
open Finset GoldbachR581 GoldbachMajorArc
open private primeWeight_le_mangoldt sum_primeWeight from Conjectures.Goldbach.ArcMajorFloor

private def centerOnUnits (q a n : ℕ) : ℂ :=
  if n.Coprime q then phase (n:ℤ) ((a:ℝ)/q) else 0

private theorem centerOnUnits_norm (q a n : ℕ) : ‖centerOnUnits q a n‖ ≤ 1 := by
  unfold centerOnUnits
  split <;> simp [norm_phase_one]

private theorem centerOnUnits_character (q a n : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * χ (n:ZMod q)) = centerOnUnits q a n := by
  by_cases hn : n.Coprime q
  · simpa only [centerOnUnits,ite_eq_left hn] using centerCharacterCoeff_invert q a n hn
  · simp only [centerOnUnits,ite_eq_right hn]
    exact sum_eq_zero fun χ _ => by rw [χ.map_nonunit (fun he => hn ((ZMod.isUnit_iff_coprime ..).mp he)),mul_zero]

private def complexKernelMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) (h : ℝ → ℂ) : ℂ :=
  mangoldtSum χ (fun y => (h y).re) + mangoldtSum χ (fun y => (h y).im) * Complex.I

private theorem complexKernelMangoldt_finite (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ℝ → ℂ) (hout : ∀ n : ℕ, n ∉ I → h (Real.log n) = 0) :
    complexKernelMangoldt χ h = ∑ n ∈ I, χ (n:ZMod q) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * h (Real.log n) := by
  have finite (v : ℝ → ℝ) (hv : ∀ n : ℕ, n ∉ I → v (Real.log n) = 0) :
      mangoldtSum χ v = ∑ n ∈ I, χ (n:ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * (v (Real.log n) : ℂ) := by
    unfold mangoldtSum
    apply tsum_eq_sum
    intro n hn
    rw [hv n hn,Complex.ofReal_zero,mul_zero]
  unfold complexKernelMangoldt
  rw [finite _ (fun n hn => by simp [hout n hn]),finite _ (fun n hn => by simp [hout n hn]),
    sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  calc
    _ = χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)*
      (((h (Real.log n)).re:ℂ)+((h (Real.log n)).im:ℂ)*Complex.I) := by ring
    _ = _ := by rw [Complex.re_add_im]

private theorem kernel_character_sum (q a : ℕ) [NeZero q] (I : Finset ℕ) (h : ℝ → ℂ)
    (hout : ∀ n : ℕ, n ∉ I → h (Real.log n)=0) :
    (∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * complexKernelMangoldt χ h) =
      ∑ n ∈ I, centerOnUnits q a n * (ArithmeticFunction.vonMangoldt n:ℂ) * h (Real.log n) := by
  simp_rw [complexKernelMangoldt_finite I _ h hout,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [← centerOnUnits_character q a n,sum_mul,sum_mul]
  apply sum_congr rfl
  intro χ _
  ring

private theorem window_prime_power_mass (l r : ℕ) (hr : 1 ≤ r) :
    (∑ n ∈ Icc l r, (ArithmeticFunction.vonMangoldt n-primeWeight n)) ≤ 2*Real.sqrt r*Real.log r := by
  have hs : Icc l r ⊆ range (r+1) := fun n hn => mem_range.mpr (by have := (mem_Icc.mp hn).2; omega)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sub_nonneg.mpr (primeWeight_le_mangoldt n))).trans
  rw [sum_sub_distrib,sum_primeWeight,Nat.range_succ_eq_Icc_zero]
  have hpsi := Chebyshev.psi_eq_sum_Icc (r:ℝ)
  rw [Nat.floor_natCast] at hpsi
  rw [← hpsi]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hr)

private def cutoffEdges (l r U : ℕ) : Finset ℕ :=
  (Ico l (l+U)) ∪ Icc (r+1-U) r

private theorem cutoffEdges_card (l r U : ℕ) : (cutoffEdges l r U).card ≤ 2*U := by
  apply (Finset.card_union_le _ _).trans
  rw [Nat.card_Ico,Nat.card_Icc]
  omega

-- The endpoint and prime-power costs are paid in the original additive sum.
private theorem smooth_kernel_hard_window (q a l r U : ℕ) [NeZero q] (β : ℝ)
    (h : ℝ → ℂ) (w : ℕ → ℝ) (hr : 1 ≤ r)
    (hprime : ∀ n ∈ Icc l r, n.Prime → q<n)
    (hout : ∀ n : ℕ, n ∉ Icc l r → h (Real.log n)=0)
    (hin : ∀ n ∈ Icc l r, h (Real.log n) = (w n:ℂ)*phase (n:ℤ) β)
    (hw : ∀ n ∈ Icc l r, w n ∈ Set.Icc 0 1)
    (hflat : ∀ n ∈ Icc l r, l+U ≤ n → n+U ≤ r → w n=1) :
    ‖windowWave ((Icc l r).filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+β) -
      ∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * complexKernelMangoldt χ h‖ ≤
      (2*(U:ℝ))*Real.log r + 2*Real.sqrt r*Real.log r := by
  let I := Icc l r
  let A (n : ℕ) := centerOnUnits q a n * phase (n:ℤ) β
  have hhard : windowWave (I.filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+β) =
      ∑ n ∈ I, A n * (primeWeight n:ℂ) := by
    unfold windowWave
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hc := hp.coprime_iff_not_dvd.mpr (fun hd => (not_lt_of_ge (Nat.le_of_dvd (NeZero.pos q) hd)) (hprime n hn hp))
      simp only [A,primeWeight,centerOnUnits,ite_eq_left hp,ite_eq_left hc,packet_phase_add]
      ring
    · simp [primeWeight,hp]
  have hsmooth : (∑ χ : DirichletCharacter ℂ q, centerCharacterCoeff q a χ * complexKernelMangoldt χ h) =
      ∑ n ∈ I, A n * ((w n * ArithmeticFunction.vonMangoldt n : ℝ):ℂ) := by
    rw [kernel_character_sum _ _ _ _ hout]
    apply sum_congr rfl
    intro n hn
    rw [hin n hn,Complex.ofReal_mul]
    dsimp only [A]; ring
  rw [hhard,hsmooth,← sum_sub_distrib]
  have hpp (n : ℕ) : 0 ≤ primeWeight n := by
    by_cases hp : n.Prime
    · simpa only [primeWeight,ite_eq_left hp] using Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ n)
    · simp [primeWeight,hp]
  have herr (n : ℕ) (hn : n∈I) :
      ‖A n*(primeWeight n:ℂ)-A n*((w n*ArithmeticFunction.vonMangoldt n:ℝ):ℂ)‖ ≤
        (if n∈cutoffEdges l r U then Real.log r else 0) + (ArithmeticFunction.vonMangoldt n-primeWeight n) := by
    have hnorm : ‖A n‖≤1 := by simpa only [A,norm_mul,norm_phase_one,mul_one] using centerOnUnits_norm q a n
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) hnorm).trans
    have hd := sub_nonneg.mpr (primeWeight_le_mangoldt n)
    have h₁ := (hw n hn).1
    have h₂ := (hw n hn).2
    have hpbound : primeWeight n ≤ Real.log r := by
      apply (primeWeight_le_mangoldt n).trans
      by_cases hn0 : n=0
      · simp [hn0,Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ r)]
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hn0)) (by exact_mod_cast (mem_Icc.mp hn).2))
    by_cases hedge : n∈cutoffEdges l r U
    · rw [ite_eq_left hedge]
      apply abs_le.mpr
      constructor <;> nlinarith only [hpbound,hpp n,hd,mul_nonneg h₁ hd,
        mul_nonneg (sub_nonneg.mpr h₂) hd,mul_nonneg h₁ (hpp n),
        mul_nonneg (sub_nonneg.mpr h₂) (hpp n)]
    · have hbounds := mem_Icc.mp hn
      have he : n ∉ Ico l (l+U) ∧ n ∉ Icc (r+1-U) r := by simpa [cutoffEdges] using hedge
      have hf := hflat n hn (by by_contra! hf; exact he.1 (mem_Ico.mpr ⟨hbounds.1,hf⟩))
        (by by_contra! hf; exact he.2 (mem_Icc.mpr ⟨by omega,hbounds.2⟩))
      rw [ite_eq_right hedge,hf,one_mul,abs_of_nonpos (by linarith),zero_add,neg_sub]
  apply (norm_sum_le _ _).trans ((sum_le_sum herr).trans ?_)
  rw [sum_add_distrib,← sum_filter]
  have hcard : (I.filter (fun n => n∈cutoffEdges l r U)).card ≤ 2*U :=
    (card_le_card (show I.filter (fun n => n∈cutoffEdges l r U) ⊆ cutoffEdges l r U from
      fun n hn => (mem_filter.mp hn).2)).trans (cutoffEdges_card l r U)
  simp only [sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (Real.log_nonneg (by exact_mod_cast hr))) (window_prime_power_mass l r hr)

-- Reconstruction keeps the endpoint and continuous-main-term errors outside the character factor.
private theorem rational_prime_error_of_smooth_kernel (q a l r U : ℕ) [NeZero q] (β : ℝ)
    (h : ℝ → ℂ) (w : ℕ → ℝ) (hr : 1 ≤ r) (hac : a.Coprime q)
    (hprime : ∀ n ∈ Icc l r, n.Prime → q<n)
    (hout : ∀ n : ℕ, n ∉ Icc l r → h (Real.log n)=0)
    (hin : ∀ n ∈ Icc l r, h (Real.log n) = (w n:ℂ)*phase (n:ℤ) β)
    (hw : ∀ n ∈ Icc l r, w n ∈ Set.Icc 0 1)
    (hflat : ∀ n ∈ Icc l r, l+U ≤ n → n+U ≤ r → w n=1)
    (K : ℂ) (B L : ℝ)
    (htrans : ∀ χ : DirichletCharacter ℂ q, ‖complexKernelMangoldt χ h-(if χ=1 then K else 0)‖≤B)
    (hmain : ‖K-windowWave (Icc l r) (fun _ => 1) β‖≤L) :
    ‖windowWave ((Icc l r).filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+β) -
      GoldbachMajorArc.unitMean q a * windowWave (Icc l r) (fun _ => 1) β‖ ≤
      2*(U:ℝ)*Real.log r + 2*Real.sqrt r*Real.log r + Real.sqrt q.totient*B + L := by
  let A := centerCharacterCoeff q a
  let c := GoldbachMajorArc.unitMean q a
  let F := windowWave ((Icc l r).filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+β)
  let D := windowWave (Icc l r) (fun _ => 1) β
  let J := ∑ χ : DirichletCharacter ℂ q, A χ * complexKernelMangoldt χ h
  have hE := smooth_kernel_hard_window q a l r U β h w hr hprime hout hin hw hflat
  change ‖F-J‖ ≤ _ at hE
  have hB := (norm_nonneg _).trans (htrans 1)
  have hpole : c*K = ∑ χ : DirichletCharacter ℂ q, A χ * (if χ=1 then K else 0) := by
    simp [A,c,mul_ite,centerCharacterCoeff_one]
  have han : ‖J-c*K‖ ≤ Real.sqrt q.totient*B := by
    dsimp only [J]
    rw [hpole,← sum_sub_distrib]
    simp_rw [← mul_sub]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ χ, ‖A χ‖*B := sum_le_sum (fun χ _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (htrans χ) (norm_nonneg _))
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (centerCharacterCoeff_norm q a) hB
  have hc : ‖c*K-c*D‖ ≤ L := by
    rw [← mul_sub,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hmain
    apply (reduced_center_mean_norm_le (NeZero.pos q) hac).trans
    exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).mpr
      (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  calc
    ‖F-c*D‖ ≤ ‖F-J‖ + ‖J-c*D‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖F-J‖ + (‖J-c*K‖+‖c*K-c*D‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ _ := by linarith only [hE,han,hc]

end

namespace GrhMass
open Real Set MeasureTheory
open scoped ContDiff

noncomputable def carrier (σ γ x s : ℝ) : ℂ :=
  Complex.exp (((σ*s : ℝ) : ℂ) + ((γ*(Real.exp s-x*s) : ℝ) : ℂ) * Complex.I)

noncomputable def slope (σ γ x s : ℝ) : ℂ :=
  (σ : ℂ) + ((γ*(Real.exp s-x) : ℝ) : ℂ) * Complex.I

noncomputable def physical (w : ℝ → ℝ) (σ γ x s : ℝ) : ℂ :=
  (w (Real.exp s) : ℂ) * carrier σ γ x s

private theorem carrier_deriv (σ γ x s : ℝ) :
    HasDerivAt (carrier σ γ x) (carrier σ γ x s * slope σ γ x s) s := by
  have h₁ := ((hasDerivAt_id s).const_mul σ).ofReal_comp
  have h₂ := (((Real.hasDerivAt_exp s).sub ((hasDerivAt_id s).const_mul x)).const_mul γ).ofReal_comp
  unfold carrier slope
  convert (h₁.add (h₂.mul_const Complex.I)).cexp using 1 <;> simp [id_eq, mul_comm]

private theorem slope_deriv (σ γ x s : ℝ) :
    HasDerivAt (slope σ γ x) (((γ*Real.exp s : ℝ) : ℂ)*Complex.I) s := by
  have h := (((Real.hasDerivAt_exp s).sub_const x).const_mul γ).ofReal_comp
  unfold slope
  exact (h.mul_const Complex.I).const_add (σ : ℂ)

private theorem physical_first {w : ℝ → ℝ} (hw : Differentiable ℝ w) (σ γ x s : ℝ) :
    HasDerivAt (physical w σ γ x)
      (((deriv w (Real.exp s)*Real.exp s : ℝ) : ℂ)*carrier σ γ x s +
        (w (Real.exp s) : ℂ)*(carrier σ γ x s*slope σ γ x s)) s := by
  exact (((hw _).hasDerivAt.comp s (Real.hasDerivAt_exp s)).ofReal_comp).mul (carrier_deriv σ γ x s)

private theorem physical_second {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hw' : Differentiable ℝ (deriv w)) (σ γ x s : ℝ) :
    let v := Real.exp s
    let C := carrier σ γ x s
    let E := slope σ γ x s
    iteratedDeriv 2 (physical w σ γ x) s =
      C * ((((deriv (deriv w) v)*v^2 + deriv w v*v : ℝ) : ℂ) +
        2*((deriv w v*v : ℝ) : ℂ)*E + (w v : ℂ)*(E^2 + ((γ*v:ℝ):ℂ)*Complex.I)) := by
  have hfun : deriv (physical w σ γ x) = fun u =>
      (((deriv w (Real.exp u)*Real.exp u : ℝ) : ℂ)*carrier σ γ x u +
        (w (Real.exp u) : ℂ)*(carrier σ γ x u*slope σ γ x u)) :=
    funext fun u => (physical_first hw σ γ x u).deriv
  rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have hv := Real.hasDerivAt_exp s
  have hwv := ((hw _).hasDerivAt.comp s hv).ofReal_comp
  have hwv' := (((hw' _).hasDerivAt.comp s hv).mul hv).ofReal_comp
  have hC := carrier_deriv σ γ x s
  have hE := slope_deriv σ γ x s
  apply ((hwv'.mul hC).add (hwv.mul (hC.mul hE))).deriv.trans
  dsimp only [Pi.mul_apply, Function.comp_apply]
  push_cast
  ring

private theorem norm_cast_real (r : ℝ) : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]

private theorem carrier_norm (σ γ x s : ℝ) :
    ‖carrier σ γ x s‖ = (Real.exp s)^σ := by
  rw [carrier, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [mul_comm σ s, Real.exp_mul]

/-- Uniform pointwise estimates on the physical window. Its two edges each
occupy a band of width `U`. The center removes the apparent derivative of
size `|β|x` from the first derivative of the phase. -/
theorem physical_pointwise {w : ℝ → ℝ} {x W U β γ T K s : ℝ}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hK : 0 ≤ K) (hU : 0 < U) (hUW : U ≤ W) (hx : 0 < x)
    (hT : 1 ≤ T) (hxT : x/U ≤ 2*T) (hbT : |β| * W ≤ T) (hg : |γ| ≤ 8*|β|)
    (hv : Real.exp s ≤ 2*x) (hs : |Real.exp s-x| ≤ 3*W)
    (h₀ : |w (Real.exp s)| ≤ 1) (h₁ : |deriv w (Real.exp s)| ≤ K/U)
    (h₂ : |deriv (deriv w) (Real.exp s)| ≤ K/U^2) :
    ‖physical w (13/25) γ x s‖ ≤ 2*x^(13/25:ℝ) ∧
    ‖iteratedDeriv 2 (physical w (13/25) γ x) s‖ ≤
      (2*x^(13/25:ℝ)) * ((220*K+657)*T^2) := by
  let v := Real.exp s
  let E := slope (13/25) γ x s
  have hv0 : 0 < v := Real.exp_pos _
  have hT0 : 0 ≤ T := by linarith
  have hT2 : T ≤ T^2 := by nlinarith [mul_nonneg hT0 (sub_nonneg.mpr hT)]
  have hvT : v/U ≤ 4*T := by
    have h := div_le_div_of_nonneg_right hv hU.le
    change v/U ≤ 2*x/U at h
    rw [mul_div_assoc] at h
    linarith
  have hb : |β| * U ≤ T := (mul_le_mul_of_nonneg_left hUW (abs_nonneg _)).trans hbT
  have hbx : |β| * x ≤ 2*T^2 := by
    have a := mul_le_mul hb hxT (div_nonneg hx.le hU.le) hT0
    field_simp at a
    nlinarith
  have hC : ‖carrier (13/25) γ x s‖ ≤ 2*x^(13/25:ℝ) := by
    rw [carrier_norm]
    calc
      _ ≤ (2*x)^(13/25:ℝ) := Real.rpow_le_rpow hv0.le hv (by norm_num)
      _ = 2^(13/25:ℝ) * x^(13/25:ℝ) := Real.mul_rpow (by norm_num) hx.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (13/25:ℝ) ≤ 1)
  have hE : ‖E‖ ≤ 25*T := by
    have hprod := mul_le_mul hg hs (abs_nonneg _) (by positivity)
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_cast_real, Complex.norm_I, mul_one, abs_mul]
    norm_num
    nlinarith
  have hg' : ‖((γ*v:ℝ):ℂ)*Complex.I‖ ≤ 32*T^2 := by
    simp only [norm_mul, norm_cast_real, Complex.norm_I, mul_one, abs_mul, abs_of_pos hv0]
    have hh := mul_le_mul hg hv hv0.le (by positivity)
    dsimp only [v] at *
    nlinarith
  have h₁' : |deriv w v| * v ≤ 4*K*T := by
    calc
      _ ≤ (K/U)*v := mul_le_mul_of_nonneg_right h₁ hv0.le
      _ = K*(v/U) := by ring
      _ ≤ K*(4*T) := by gcongr
      _ = _ := by ring
  have h₂' : |deriv (deriv w) v| * v^2 ≤ 16*K*T^2 := by
    calc
      _ ≤ (K/U^2)*v^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      _ = K*(v/U)^2 := by ring
      _ ≤ K*(4*T)^2 := by gcongr
      _ = _ := by ring
  have hbase : ‖physical w (13/25) γ x s‖ ≤ 2*x^(13/25:ℝ) := by
    rw [physical, norm_mul, norm_cast_real]
    exact (mul_le_mul h₀ hC (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hbase,?_⟩
  rw [physical_second hw hw', norm_mul]
  apply mul_le_mul hC _ (norm_nonneg _) (by positivity)
  have hD : ‖(((deriv (deriv w) v)*v^2 + deriv w v*v : ℝ) : ℂ)‖ ≤ 20*K*T^2 := by
    rw [norm_cast_real]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_nonneg (sq_nonneg v), abs_of_pos hv0]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hT2)]
  have hF : ‖(2:ℂ)*((deriv w v*v:ℝ):ℂ)*E‖ ≤ 200*K*T^2 := by
    simp only [norm_mul, Complex.norm_ofNat, norm_cast_real, abs_mul, abs_of_pos hv0]
    calc
      _ ≤ 2*(4*K*T)*(25*T) := by gcongr
      _ = _ := by ring
  have hG : ‖(w v : ℂ)*(E^2+((γ*v:ℝ):ℂ)*Complex.I)‖ ≤ 657*T^2 := by
    rw [norm_mul, norm_cast_real]
    apply (mul_le_mul h₀ (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans
    rw [one_mul,norm_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hE 2]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hD hF) hG).trans_eq (by ring)))
end GrhMass

namespace GrhMass
open Complex MeasureTheory Set

theorem physical_eq_modulated (w : ℝ → ℝ) (σ β x s : ℝ) :
    ((w (Real.exp s):ℂ)*GoldbachMajorArc.phase (Real.exp s*β))*
      Complex.exp (GoldbachR581.verticalPoint σ (-(2*Real.pi*β)*x)*s) =
    physical w σ (2*Real.pi*β) x s := by
  unfold physical carrier GoldbachMajorArc.phase GoldbachR581.verticalPoint
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem integral_on_log_support {f : ℝ → ℂ} {L R A : ℝ}
    (hL : 0 < L) (hlr : L ≤ R) (hA : 0 ≤ A)
    (hs : tsupport f ⊆ Icc (Real.log L) (Real.log R))
    (hb : ∀ u ∈ Icc (Real.log L) (Real.log R), ‖f u‖ ≤ A) :
    (∫ u : ℝ, ‖f u‖) ≤ A*((R-L)/L) := by
  have hlog := Real.log_le_log hL hlr
  have hR := hL.trans_le hlr
  have ho (u : ℝ) (hn : u ∉ Icc (Real.log L) (Real.log R)) : ‖f u‖ = 0 := by
    apply norm_eq_zero.mpr
    by_contra he
    exact hn (hs (subset_closure he))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (Real.log L) (Real.log R)) ho,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlog]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) (a:=Real.log L) (b:=Real.log R)
    (f:=fun u => ‖f u‖) (fun u hu => by
      rw [Set.uIoc_of_le hlog] at hu
      simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hb u ⟨hu.1.le,hu.2⟩)
  have hpos := intervalIntegral.integral_nonneg (μ:=volume) hlog (fun u _ => norm_nonneg (f u))
  rw [Real.norm_eq_abs, abs_of_nonneg hpos,abs_of_nonneg (sub_nonneg.mpr hlog)] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ hA)
  rw [← Real.log_div hR.ne' hL.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hR hL)).trans_eq (by field_simp)

theorem integral_mass_of_pointwise {f : ℝ → ℂ} {L R A B : ℝ}
    (hL : 0 < L) (hlr : L ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : tsupport f ⊆ Icc (Real.log L) (Real.log R))
    (hb : ∀ u ∈ Icc (Real.log L) (Real.log R), ‖f u‖ ≤ A ∧ ‖iteratedDeriv 2 f u‖ ≤ B) :
    (∫ u : ℝ, ‖f u‖) ≤ A*((R-L)/L) ∧
    (∫ u : ℝ, ‖iteratedDeriv 2 f u‖) ≤ B*((R-L)/L) := by
  have hs' : tsupport (iteratedDeriv 2 f) ⊆ tsupport f := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ,iteratedDeriv_one]
    exact tsupport_deriv_subset.trans tsupport_deriv_subset
  exact ⟨integral_on_log_support hL hlr hA hs (fun u hu => (hb u hu).1),
    integral_on_log_support hL hlr hB (hs'.trans hs) (fun u hu => (hb u hu).2)⟩
end GrhMass

section
open Complex MeasureTheory Set GoldbachR581
open scoped ContDiff Interval

private theorem tapered_carrier_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (x W L R U β T : ℝ), 0 < x → 0 < L → L ≤ R → R ≤ 2*x →
      x-3*W ≤ L → R ≤ x+3*W → 0 < U → U ≤ W → 1 ≤ T → x/U ≤ 2*T → |β| * W ≤ T →
      let f := fun s : ℝ => taperedPhase L R U β (Real.exp s)*
        Complex.exp (verticalPoint (13/25) (-(2*Real.pi*β)*x)*s)
      (∫ s, ‖f s‖)+(∫ s, ‖iteratedDeriv 2 f s‖)/T^2 ≤ C*x^(13/25:ℝ)*((R-L)/L) := by
  obtain ⟨K,hK,hder⟩ := windowTaper_derivatives
  let C := 2*(220*K+658)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro x W L R U β T hx hL hlr hRx hLx hRwidth hU hUW hT hxT hbT f
  let h := fun s => taperedPhase L R U β (Real.exp s)
  let σ : ℝ := 13/25
  let θ := 2*Real.pi*β
  let ξ := -θ*x
  let v := (R-L)/L
  let a := 2*x^σ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlr) hL.le
  have hT0 := zero_lt_one.trans_le hT
  have hφ : f = GrhMass.physical (windowTaper L R U) σ θ x := by
    funext s
    exact GrhMass.physical_eq_modulated ..
  have hs := taperedPhase_log_support (β:=β) hL (hL.trans_le hlr) hU
  have hfs : tsupport f ⊆ Icc (Real.log L) (Real.log R) := by
    apply Set.Subset.trans (closure_mono _) hs
    intro s hmem e
    change h s = 0 at e
    change f s ≠ 0 at hmem
    apply hmem
    change h s*_ = 0
    rw [e,zero_mul]
  have hθ : |θ| ≤ 8*|β| := by
    dsimp [θ]
    rw [abs_mul,abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  have hw := (windowTaper_smooth L R U).differentiable (by simp)
  have hw' := (contDiff_infty_iff_deriv.mp (windowTaper_smooth L R U)).2.differentiable (by simp)
  have pp (s : ℝ) (hmem : s ∈ Icc (Real.log L) (Real.log R)) :
      ‖f s‖ ≤ a ∧ ‖iteratedDeriv 2 f s‖ ≤ a*((220*K+657)*T^2) := by
    have hl := (Real.log_le_iff_le_exp hL).mp hmem.1
    have hr := (Real.le_log_iff_exp_le (hL.trans_le hlr)).mp hmem.2
    rw [hφ]
    exact GrhMass.physical_pointwise hw hw' hK.le hU hUW hx hT hxT hbT hθ (hr.trans hRx)
      (abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [abs_of_nonneg (windowTaper_range ..).1]; exact (windowTaper_range ..).2)
      (hder L R U hU (Real.exp s)).1 (hder L R U hU (Real.exp s)).2
  obtain ⟨h₀,h₂⟩ := GrhMass.integral_mass_of_pointwise hL hlr ha (by positivity) hfs pp
  have h₂' : (∫ s, ‖iteratedDeriv 2 f s‖)/T^2 ≤ a*(220*K+657)*v := by
    apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
    exact h₂.trans_eq (by dsimp [v]; ring)
  have hmass : (∫ s, ‖f s‖)+(∫ s, ‖iteratedDeriv 2 f s‖)/T^2 ≤ a*(220*K+658)*v := by
    exact (add_le_add h₀ h₂').trans_eq (by dsimp [v]; ring)
  exact hmass.trans_eq (by dsimp only [C,a,σ,v]; ring)
end

/-! ## Combining the estimates on the two frozen windows -/

private def physicalWindowGeometry (x W l r : ℕ) : Prop :=
  2 ≤ l ∧ l ≤ r ∧ x ≤ 2*l ∧ r+1 ≤ 2*x ∧ W ≤ r+1-l ∧ r+1-l ≤ 2*W ∧
    x ≤ l+3*W ∧ r+1 ≤ x+3*W

private theorem frozen_physical_windows (t H W Q : ℕ) (hQ : 2≤Q) (hQW : Q+W ≤ t/2)
    (hW : 0<W) (hH : 0<H) (hHW : H≤W) (hnarrow : 4*W≤t/2) :
    let x := t/2
    (physicalWindowGeometry x W (x+1-W) x ∧ Q<x+1-W) ∧
    (physicalWindowGeometry x W (t-x) (t-x+W+H-2) ∧ Q<t-x) := by
  intro x
  dsimp only [physicalWindowGeometry,x]
  omega

open Filter in
private theorem taper_width_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ t W : ℕ, X ≤ t →
      ((t/2:ℕ):ℝ)^(2/3:ℝ)/2 ≤ W → (W:ℝ)≤(2/3:ℝ)*((t/2:ℕ):ℝ)^(2/3:ℝ) →
      let U := ⌊(W:ℝ)*X^(-(1/64:ℝ))⌋₊
      4*W ≤ t/2 ∧ 0 < U ∧ 4*U ≤ W ∧ (W:ℝ) ≤ 2*U*X^(1/64:ℝ) ∧ (U:ℝ) ≤ W*X^(-(1/64:ℝ)) := by
  filter_upwards [eventually_ge_atTop (1024:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/64:ℝ))).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (by norm_num : 0 < (2/3-1/64:ℝ))).eventually_ge_atTop 16] with X hX hXp hXgrow
  intro t W ht hlow hup U
  have hX0 : 0 < X := by linarith
  have hX4 : 4 ≤ X := by linarith
  have hwr := GrhScale.lower_window hX4 ht hlow
  have hz : 2 ≤ (W:ℝ)*X^(-(1/64:ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hwr (Real.rpow_nonneg hX0.le (-(1/64:ℝ)))
    rw [← Real.rpow_add hX0] at hh
    change 16 ≤ X^(2/3+ -(1/64):ℝ) at hXgrow
    linarith
  have hUlo := Nat.lt_floor_add_one ((W:ℝ)*X^(-(1/64:ℝ)))
  change _ < (U:ℝ)+1 at hUlo
  have hUup : (U:ℝ)≤W*X^(-(1/64:ℝ)) := Nat.floor_le (by positivity)
  have hrec : ((W:ℝ)*X^(-(1/64:ℝ)))*X^(1/64:ℝ)=W := by
    rw [mul_assoc,← Real.rpow_add hX0,neg_add_cancel,Real.rpow_zero,mul_one]
  have hx₀ : 64 ≤ t/2 := by
    have : 1024 ≤ (t:ℝ) := hX.trans ht
    have ht' : 1024 ≤ t := by exact_mod_cast this
    omega
  let x : ℝ := (t/2:ℕ)
  have hx64 : (64:ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hx₀
  have hx0 : 0<x := by linarith
  have hxc : (4:ℝ)≤x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤4^3) (by norm_num; exact hx64 : (4:ℝ)^3 ≤ x) (by norm_num : 0≤(1/3:ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)] at h
    norm_num at h
    exact h
  have hquarter : 4*(W:ℝ) ≤ x := calc
    _ ≤ x^(2/3:ℝ) * x^(1/3:ℝ) := by
      have hpos := Real.rpow_nonneg hx0.le (2/3:ℝ)
      change (W:ℝ) ≤ (2/3:ℝ)*x^(2/3:ℝ) at hup
      nlinarith only [hup,mul_le_mul_of_nonneg_left hxc hpos,hpos]
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hU1 : 0<(U:ℝ) := by linarith
  have hmult := mul_le_mul_of_nonneg_right hUup (Real.rpow_nonneg hX0.le (1/64:ℝ))
  rw [hrec] at hmult
  have hU4 : 4*(U:ℝ) ≤ W := (mul_le_mul_of_nonneg_right hXp hU1.le).trans (by simpa [mul_comm] using hmult)
  have hback := mul_le_mul_of_nonneg_right (show (W:ℝ)*X^(-(1/64:ℝ)) ≤ 2*U by linarith)
    (Real.rpow_nonneg hX0.le (1/64:ℝ))
  rw [hrec] at hback
  dsimp only [x] at hquarter
  exact ⟨by exact_mod_cast hquarter,by exact_mod_cast hU1,by exact_mod_cast hU4,hback,hUup⟩

open Filter in
private theorem taper_error_budget (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ (W U l r q : ℕ) (β : ℝ),
      1≤r → (r:ℝ)≤2*K*X → (r+1-l:ℕ)≤2*W → (U:ℝ)≤W*X^(-(1/64:ℝ)) →
      X^(2/3:ℝ)≤8*(W:ℝ) → 0<q → X^(2/9:ℝ)/2 ≤ GrhScale.dirichlet X →
      |β| ≤ 1/((q:ℝ)*GrhScale.dirichlet X) →
      2*(U:ℝ)*Real.log r+2*Real.sqrt r*Real.log r +
        (2*(U:ℝ)+((r+1-l:ℕ):ℝ)*(2*Real.pi*|β|)) ≤
        (2+16*Real.sqrt (2*K)+8*Real.pi)*(W:ℝ)*X^(-(1/100:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*K),
    (Real.tendsto_log_atTop).eventually_ge_atTop 1,digit_model_log_budget 3 1 (1/512) (by norm_num) (by norm_num)]
    with X hX hKX hlog hlogb
  intro W U l r q β hr hrK hw hU hW hq hQ hβ
  have hX0 : 0<X := by linarith
  have h1 : 1≤X := by linarith
  have hlogr : Real.log r ≤ 2*Real.log X := by
    have h := hrK.trans (mul_le_mul_of_nonneg_right hKX hX0.le)
    apply (Real.log_le_log (by exact_mod_cast hr) h).trans_eq
    rw [Real.log_mul hX0.ne' hX0.ne']; ring
  have hlogs : 1+Real.log r ≤ X^(1/512:ℝ) := by
    have hh := hlogb 1 (3*(Real.log X)^ (1:ℝ)) zero_le_one (by simp)
    simp only [one_mul,Real.rpow_one] at hh
    linarith
  have hE : (U:ℝ)*(1+Real.log r) ≤ (W:ℝ)*X^(-(1/100:ℝ)) := calc
    _ ≤ ((W:ℝ)*X^(-(1/64:ℝ)))*X^(1/512:ℝ) := mul_le_mul hU hlogs
      (by linarith [Real.log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ r)]) (by positivity)
    _ ≤ _ := by rw [mul_assoc,← Real.rpow_add hX0]; gcongr; norm_num
  have hs : Real.sqrt r ≤ Real.sqrt (2*K) * X^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul (by linarith : 0 ≤ 2*K)]; exact Real.sqrt_le_sqrt hrK
  have hs' : Real.sqrt r * Real.log r ≤ (Real.sqrt (2*K)*8)*(W:ℝ)*X^(-(1/100:ℝ)) := calc
    _ ≤ (Real.sqrt (2*K)*X^(1/2:ℝ))*X^(1/512:ℝ) := mul_le_mul hs (by linarith)
      (Real.log_nonneg (by exact_mod_cast hr)) (by positivity)
    _ = Real.sqrt (2*K)*(X^(1/2:ℝ)*X^(1/512:ℝ)) := by ring
    _ ≤ Real.sqrt (2*K)*(X^(2/3:ℝ)*X^(-(1/100:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hX0.le (-(1/100:ℝ)))
      nlinarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (2*K))]
  have hQr : 0 < (GrhScale.dirichlet X:ℝ) := by linarith [Real.rpow_pos_of_pos hX0 (2/9:ℝ)]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hfreq : |β| ≤ 2*X^(-(1/100:ℝ)) := calc
    _ ≤ 1/((q:ℝ)*GrhScale.dirichlet X) := hβ
    _ ≤ 1/(X^(2/9:ℝ)/2) := one_div_le_one_div_of_le (by positivity)
      (hQ.trans ((le_mul_of_one_le_left (by positivity) hq1)))
    _ = 2*X^(-(2/9:ℝ)) := by rw [Real.rpow_neg hX0.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (by norm_num)
  have hwidth : ((r+1-l:ℕ):ℝ) ≤ 2*(W:ℝ) := by exact_mod_cast hw
  have hb := mul_le_mul hwidth (mul_le_mul_of_nonneg_left hfreq (show 0≤2*Real.pi by positivity))
    (show 0≤2*Real.pi*|β| by positivity) (show 0≤2*(W:ℝ) by positivity)
  nlinarith only [hE,hs',hb]
open Filter in
private theorem taper_character_budget (B C K : ℝ) (hB : 0<B) (hC : 0<C) (hK : 1≤K) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ X : ℝ in atTop, ∀ (x W β : ℝ) (q : ℕ),
      X ≤ 4*x → x ≤ K*X → 1≤W → W≤x → X^(2/3:ℝ)≤8*W → W≤K*X^(2/3:ℝ) →
      0<q → q≤GrhScale.dirichlet X → X^(2/9:ℝ)/2≤GrhScale.dirichlet X →
      |β| ≤ 1/((q:ℝ)*GrhScale.dirichlet X) →
      let T := -(2*Real.pi*β*x)
      let R := GrhScale.packetWidth X x W β
      Real.sqrt q.totient * (B*(C*(x^(13/25:ℝ)*(W/x)))*R*Real.log (2*(q:ℝ)*(2+|T|+R))) ≤
        A*W*X^(-(1/100:ℝ)) := by
  let K₁ := 4*K*(16+2*K)*(Real.log (2*(2+10*K))+3)
  have hlogK := Real.log_nonneg (show 1 ≤ 2*(2+10*K) by linarith)
  have hK₁ : 0<K₁ := by dsimp [K₁]; positivity
  refine ⟨B*C*K₁,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    digit_model_log_budget 1 1 (1/400) zero_lt_one (by norm_num)] with X hX hLX hl
  intro x W β q hxlo hx hW hWx hlo hup hq hqQ hQ hβ T R
  have hx0 : 0<x := by linarith
  have h0 := zero_lt_one.trans_le hX
  have hc : |T|≤2*Real.pi*|β| *x := by
    simp only [T,abs_neg,abs_mul,abs_of_pos hx0,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),le_refl]
  have hp := GrhScale.packet_budget hX hLX hK hxlo hx hW hWx hlo hup hq hqQ hQ hβ hc
  have hf : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hR : 0 ≤ R := by dsimp only [R,GrhScale.packetWidth]; positivity
  have hlog : 0 ≤ Real.log (2*(q:ℝ)*(2+|T|+R)) := Real.log_nonneg (by
    nlinarith [abs_nonneg T,mul_nonneg (sub_nonneg.mpr hq1) (add_nonneg (abs_nonneg T) hR)])
  have hs := hl 1 (Real.log X) zero_le_one (by simp)
  simp only [one_mul] at hs
  have hsave : Real.log X*X^(-(1/80:ℝ)) ≤ X^(-(1/100:ℝ)) := calc
    _ ≤ X^(1/400:ℝ)*X^(-(1/80:ℝ)) := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg h0.le _)
    _ = _ := by rw [← Real.rpow_add h0]; norm_num
  calc
    _ ≤ Real.sqrt q * (B*(C*(x^(13/25:ℝ)*(W/x)))*R*Real.log (2*(q:ℝ)*(2+|T|+R))) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = (B*C)*(Real.sqrt q*(x^(13/25:ℝ)*(W/x))*R*Real.log (2*(q:ℝ)*(2+|T|+R))) := by ring
    _ ≤ (B*C)*(K₁*W*Real.log X*X^(-(1/80:ℝ))) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (B*C*K₁*W)*(Real.log X*X^(-(1/80:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsave (by positivity)

section
open MeasureTheory Filter GoldbachR581
open scoped ContDiff

-- The physical estimate uses the demodulated smooth cutoff before taking its Fourier transform.
private def TaperCarrierEstimate : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (X β : ℝ) (x W U l r : ℕ), 1≤X → 0<W → W≤x → 0<U → 4*U≤W →
    (W:ℝ)≤2*U*X^(1/64:ℝ) → physicalWindowGeometry x W l r →
    let R := GrhScale.packetWidth X x W β
    let T := -(2*Real.pi*β*x)
    let f := fun s : ℝ => taperedPhase l ((r:ℝ)+1) U β (Real.exp s) *
      Complex.exp (verticalPoint (13/25) T * s)
    (∫ s, ‖f s‖)+(∫ s, ‖iteratedDeriv 2 f s‖)/R^2 ≤ C*((x:ℝ)^(13/25:ℝ)*((W:ℝ)/x))

private theorem rational_window_taper_estimate (g : Goldbach.GRH) :
    ∃ B : ℝ, 0<B ∧ ∀ (q a l r U : ℕ) [NeZero q] (β c R M : ℝ),
      2≤l → l≤r → q<l → a.Coprime q → 0<U → l+2*U≤r+1 → 0<R →
      let h := fun s : ℝ => taperedPhase l ((r:ℝ)+1) U β (Real.exp s)
      let f := fun s : ℝ => h s*Complex.exp (verticalPoint (13/25) c*s)
      (∫ s, ‖f s‖)+(∫ s, ‖iteratedDeriv 2 f s‖)/R^2 ≤ M →
      ‖windowWave ((Finset.Icc l r).filter Nat.Prime) (fun n=>Real.log n) ((a:ℝ)/q+β) -
        GoldbachMajorArc.unitMean q a * windowWave (Finset.Icc l r) (fun _=>1) β‖ ≤
        (2*(U:ℝ)*Real.log r+2*Real.sqrt r*Real.log r +
          (2*(U:ℝ)+((r+1-l:ℕ):ℝ)*(2*Real.pi*|β|))) +
        Real.sqrt q.totient*(B*M*R*Real.log (2*(q:ℝ)*(2+|c|+R))) := by
  obtain ⟨B,hB,hder⟩ := short_character_window_derivative_bound g
  refine ⟨B,hB,?_⟩
  intro q a l r U _ β c R M hl hlr hql hac hU hgap hR h f hm
  let K := shortLaplace h 1
  let w := fun n : ℕ => windowTaper l ((r:ℝ)+1) U n
  have hd : ContDiff ℝ ∞ h := (taperedPhase_contDiff ..).comp Real.contDiff_exp
  have hs : tsupport h ⊆ Set.Icc (Real.log l) (Real.log ((r:ℝ)+1)) :=
    taperedPhase_log_support (by exact_mod_cast (show 0<l by omega)) (by positivity) (by exact_mod_cast hU)
  obtain ⟨hout,hin,hw,hflat⟩ := tapered_natural_samples l r U β hl hU
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hlog : 0≤Real.log (2*(q:ℝ)*(2+|c|+R)) := Real.log_nonneg (by
    nlinarith only [hq,abs_nonneg c,hR,mul_nonneg (sub_nonneg.mpr hq) (add_nonneg (abs_nonneg c) hR.le)])
  have char (χ : DirichletCharacter ℂ q) :
      ‖complexKernelMangoldt χ h-(if χ=1 then K else 0)‖ ≤ B*M*R*Real.log (2*(q:ℝ)*(2+|c|+R)) := by
    have hh := hder q χ h _ _ c R hd hs hR
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hB.le) hR.le) hlog)
    dsimp only [complexKernelMangoldt,K]
    by_cases he : χ=1
    · simpa only [Goldbach.principalFlag,ite_eq_left he,mul_comm Complex.I,one_mul] using hh
    · simpa only [Goldbach.principalFlag,ite_eq_right he,mul_comm Complex.I,zero_mul] using hh
  have hp : ‖K-windowWave (Finset.Icc l r) (fun _=>1) β‖ ≤ 2*(U:ℝ)+((r+1-l:ℕ):ℝ)*(2*Real.pi*|β|) :=
    tapered_window_main_error l r U β (by omega) hlr hU hgap
  exact (rational_prime_error_of_smooth_kernel q a l r U β h w (by omega) hac
    (fun n hn _ => hql.trans_le (Finset.mem_Icc.mp hn).1) hout hin hw hflat K _ _ char hp).trans_eq (by ring)

private theorem rational_windows_of_taper_estimate (g : Goldbach.GRH) (b : ℕ) (hb : 2≤b)
    (hphys : TaperCarrierEstimate) : HasRationalPrimeWindows b := by
  obtain ⟨C,hC,hmass⟩ := hphys
  obtain ⟨B,hB,hwind⟩ := rational_window_taper_estimate g
  let K := (b:ℝ)
  have hK : 1 ≤ K := by dsimp only [K]; exact_mod_cast (show 1≤b by omega)
  obtain ⟨A,hA,hchar⟩ := taper_character_budget B C K hB hC hK
  let D := 2+16*Real.sqrt (2*K)+8*Real.pi
  have hD : 0<D := by dsimp [D]; positivity
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have htend := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hev : ∀ᶠ X : ℝ in atTop, 4≤X ∧
        (∀ t W : ℕ, X ≤ t → ((t/2:ℕ):ℝ)^(2/3:ℝ)/2 ≤ W →
        (W:ℝ)≤(2/3:ℝ)*((t/2:ℕ):ℝ)^(2/3:ℝ) →
        let U := ⌊(W:ℝ)*X^(-(1/64:ℝ))⌋₊
        4*W≤t/2 ∧ 0<U ∧ 4*U≤W ∧ (W:ℝ)≤2*U*X^(1/64:ℝ) ∧ (U:ℝ)≤W*X^(-(1/64:ℝ))) :=
    (eventually_ge_atTop (4:ℝ)).and taper_width_eventually
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (htend.eventually (hev.and ((taper_error_budget K hK).and hchar)))
  obtain ⟨m₁,hm₁⟩ := GrhScale.digit_row_scales b hb
  refine ⟨D+A,max m₀ m₁,add_pos hD hA,?_⟩
  intro m hm j hj t ht ht' X H x y W Q E hW hWx hlow hup _ hHW _ hQW
  obtain ⟨⟨hX,hwidth⟩,hcost,hchar'⟩ := hm₀ m ((le_max_left _ _).trans hm)
  have hx : X ≤ (t:ℝ) := by dsimp only [X]; exact_mod_cast ht
  have htK : (t:ℝ)≤ K*X := by
    dsimp only [K,X]; rw [← pow_succ']; exact_mod_cast ht'.le
  have hX1 : 1≤X := by linarith
  have hWlow := GrhScale.lower_window hX hx hlow
  have hWup := GrhScale.upper_window (by linarith : 0≤X) (by omega : 1≤b) htK hup
  have xK : (x:ℝ) ≤ K*X := (show (x:ℝ) ≤ t by dsimp only [x];exact_mod_cast Nat.div_le_self t 2).trans htK
  have h4x : X ≤ 4*(x:ℝ) := hx.trans (by exact_mod_cast (show t≤4*x by dsimp only [x];omega))
  let U := ⌊(W:ℝ)*X^(-(1/64:ℝ))⌋₊
  obtain ⟨hnarrow,hU,h4U,hback,hUup⟩ := hwidth t W hx hlow hup
  change 4*U ≤ W at h4U
  obtain ⟨_,hQ,_,_,_,_,_,hQlo⟩ := hm₁ m ((le_max_right _ _).trans hm) t W ht hlow
  have hH : 0<H := pow_pos (by omega) _
  obtain ⟨⟨geomJ,hlJ⟩,⟨geomV,hlV⟩⟩ := frozen_physical_windows t H W Q hQ hQW hW hH hHW hnarrow
  have one (l r : ℕ) (hg : physicalWindowGeometry x W l r) (hQl : Q<l) :
      primeWindowApprox (Finset.Icc l r) Q E := by
    intro q hq hqQ a ha hac k β hβ
    let _ : NeZero q := ⟨hq.ne'⟩
    let c := -(2*Real.pi*β*x)
    let R := GrhScale.packetWidth X x W β
    let M := C*((x:ℝ)^(13/25:ℝ)*((W:ℝ)/x))
    have hx0 : 0<(x:ℝ) := by exact_mod_cast (show 0<x from lt_of_lt_of_le (show 0<W from hW) hWx)
    have hW0 : 0<(W:ℝ) := by exact_mod_cast hW
    have hX0 := zero_lt_one.trans_le hX1
    have hR : 0<R := by dsimp only [R,GrhScale.packetWidth]; positivity
    have hh := hmass X β x W U l r hX1 hW hWx hU h4U hback hg
    obtain ⟨hl,hlr,_,hr2,hN,hN',_,_⟩ := hg
    have hg' := hwind q a l r U β c R M hl hlr (hqQ.trans_lt hQl) hac hU (by omega) hR hh
    have hrK : (r:ℝ)≤2*K*X := by
      have hrn : (r:ℝ) ≤ 2*x := by exact_mod_cast (show r≤2*x by omega)
      linarith
    have cost := hcost W U l r q β (by omega) hrK hN' hUup hWlow hq hQlo hβ
    have ch := hchar' x W β q h4x xK (by exact_mod_cast hW) (by exact_mod_cast hWx) hWlow hWup hq hqQ hQlo hβ
    rw [windowWave_int_shift]
    apply hg'.trans
    change _ ≤ (D+A)*(W:ℝ)*X^(-(1/100:ℝ))
    change _ ≤ D*(W:ℝ)*X^(-(1/100:ℝ)) at cost
    dsimp only at ch
    exact (add_le_add cost ch).trans_eq (by ring)
  exact ⟨one _ _ geomJ hlJ,one _ _ geomV hlV⟩
end

private theorem physical_carrier_estimate : TaperCarrierEstimate := by
  obtain ⟨C,hC,hphys⟩ := tapered_carrier_mass
  refine ⟨4*C,by positivity,?_⟩
  intro X β x W U l r hX hW hWx hU h4U hback hg T c f
  obtain ⟨hl,hlr,hxL,hrx,_,hd,hreachL,hreachR⟩ := hg
  have hx : 0 < (x:ℝ) := by exact_mod_cast (hW.trans_le hWx)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have hU' : 0 < (U:ℝ) := by exact_mod_cast hU
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  have hXpow : 1≤X^(1/64:ℝ) := Real.one_le_rpow hX (by norm_num)
  have hT : 1≤T := by
    have hsub : 1≤ (x:ℝ)*X^(1/64:ℝ)/W := (one_le_div hW').mpr <| calc
      (W:ℝ) ≤ x := by exact_mod_cast hWx
      _ ≤ _ := le_mul_of_one_le_right hx.le hXpow
    dsimp only [T,GrhScale.packetWidth]
    linarith [mul_nonneg (abs_nonneg β) hW'.le]
  have hTdeep : (x:ℝ)/U≤2*T := by
    have hlow : (x:ℝ)/U≤2*((x:ℝ)*X^(1/64:ℝ)/W) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hU' hW').mpr
      nlinarith only [mul_le_mul_of_nonneg_left hback hx.le]
    dsimp only [T,GrhScale.packetWidth]
    linarith [mul_nonneg (abs_nonneg β) hW'.le]
  have hTfreq : |β| * (W:ℝ) ≤ T := by
    dsimp only [T,GrhScale.packetWidth]
    linarith [div_nonneg (mul_nonneg hx.le (zero_le_one.trans hXpow)) hW'.le]
  have hwidth : (r:ℝ)+1-l≤2*W := by
    have he : r+1 ≤ 2*W+l := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast he)
  have hlb : (x:ℝ) ≤ 2*l := by exact_mod_cast hxL
  have hratio : ((r:ℝ)+1-l)/l ≤ 4*((W:ℝ)/x) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hl' hx).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hwidth hx.le, mul_le_mul_of_nonneg_left hlb hW'.le]
  have hm := hphys x W l ((r:ℝ)+1) U β T hx hl'
    (by exact_mod_cast (show l≤r+1 by omega)) (by exact_mod_cast hrx)
    (sub_le_iff_le_add.mpr (by exact_mod_cast hreachL)) (by exact_mod_cast hreachR)
    hU' (by exact_mod_cast (show U≤W by omega)) hT hTdeep hTfreq
  have hh : (∫ s, ‖f s‖)+(∫ s, ‖iteratedDeriv 2 f s‖)/T^2 ≤
      C*(x:ℝ)^(13/25:ℝ)*(((r:ℝ)+1-l)/l) := by
    simpa only [f,c,neg_mul] using hm
  exact hh.trans ((mul_le_mul_of_nonneg_left hratio (show 0≤C*(x:ℝ)^(13/25:ℝ) by positivity)).trans_eq (by ring))

/-! ## The uniform window estimate and the digital exception bound -/

-- The two true short prime windows are uniformly approximated on the entire circle.
private theorem frozen_window_sup_of_grh (g : Goldbach.GRH) (b : ℕ) (hb : 2 ≤ b) :
    HasWindowSupApproximation b :=
  cutoff_sup_of_rational_windows b hb (rational_windows_of_taper_estimate g b hb physical_carrier_estimate)

-- For a fixed base the same exponent and constant work for all digit alphabets.
private theorem central_uniform_of_dirichlet_grh (g : Goldbach.GRH) (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)
      ((S.filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ p+q=n ∧ (p.dist q)^3 ≤ n^2)).card : ℝ) ≤
        C*(1+(S.card : ℝ))^(1-δ) :=
  central_uniform_of_window_sup b hb (frozen_window_sup_of_grh g b hb)

-- The quantifiers and the prime-pair condition agree with the assigned statement.
theorem digitalCentralRepresentations_of_grh (hGRH : Goldbach.GRH) :
    ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)
        ((S.filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^3 ≤ n^2)).card : ℝ) ≤
          C*(1+(S.card : ℝ))^(1-δ) := by
  intro b hb D hD hs
  obtain ⟨δ,C,hδ,hδ',hC,hcount⟩ := central_uniform_of_dirichlet_grh hGRH b hb
  exact ⟨δ,C,hδ,hδ',hC,hcount D hD hs⟩

end
end DigitalCentral

open scoped Classical in
/-- For every allowed digit alphabet the even targets lacking a central prime pair
have a power saving relative to the size of the digit set, uniformly in its length. -/
theorem Conjectures.Goldbach.DigitalCentralRepresentations :
    ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)
        ((S.filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
          Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ (Nat.dist p q)^3 ≤ n^2)).card : ℝ) ≤
          C * (1 + (S.card : ℝ))^(1-δ) :=
  DigitalCentral.digitalCentralRepresentations_of_grh LFunction_eq_zero_re
