import Mathlib
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

open scoped BigOperators

namespace ChowlaReflectedTypeIProof

section GrhApBound

private lemma grh_q7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := by
  intro Q _ χ z hp hz₀ hz₁ hz
  exact (LFunction_eq_zero_re_of_isPrimitive Q χ hp z hz₀ hz₁ hz).le

private lemma moebius_mul_eq (g m : ℕ) (hg : Squarefree g) :
    (ArithmeticFunction.moebius (g * m) : ℤ) =
      if m.Coprime g then (ArithmeticFunction.moebius g : ℤ) * (ArithmeticFunction.moebius m : ℤ)
      else 0 := by
  split_ifs with hcop
  · exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
  · have hnot_sf : ¬ Squarefree (g * m) := by
      intro hsf
      have hne : Nat.gcd m g ≠ 1 := hcop
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_left m g)
      have hpg : p ∣ g := hpdvd.trans (Nat.gcd_dvd_right m g)
      have hsq : p * p ∣ g * m := mul_dvd_mul hpg hpm
      exact hp.not_isUnit (hsf p hsq)
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf

private lemma ap_moebius_coprime_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (M E a X : ℕ), 1 ≤ M → 1 ≤ E →
      |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
        (ArithmeticFunction.moebius n : ℝ)| ≤
        C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
          ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
  classical
  obtain ⟨C₀, hC₀, hq9r⟩ := GoldbachQuasiRh.q9r (Θ := (1 : ℝ) / 2) (eps := (1 : ℝ) / 1000)
    (by norm_num) (by norm_num) grh_q7f (by norm_num)
  refine ⟨C₀, hC₀, ?_⟩
  intro M E a X hM hE
  set g := Nat.gcd a M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
  by_cases hgood : Squarefree g ∧ g.Coprime E
  · rcases hgood with ⟨hg_sf, hg_copE⟩
    set M' := M / g
    set a' := a / g
    have hgM : g ∣ M := Nat.gcd_dvd_right a M
    have hga : g ∣ a := Nat.gcd_dvd_left a M
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd (by omega) hgM) hg_pos
    have hM_eq : g * M' = M := Nat.mul_div_cancel' hgM
    have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
    have ha'_cop : a'.Coprime M' := by
      have h := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa [g, a', M'] using h
    have : NeZero M' := ⟨by omega⟩
    have : NeZero (E * g) := ⟨by positivity⟩
    by_cases hXg : X / g = 0
    · have hempty : (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hcond
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
        have hgn : g ∣ n := by
          have hmod : n % g = a % g := by
            rw [← Nat.mod_mod_of_dvd n hgM, hcond.1, Nat.mod_mod_of_dvd a hgM]
          rw [Nat.mod_eq_zero_of_dvd hga] at hmod
          exact Nat.dvd_of_mod_eq_zero hmod
        have hle : g ≤ n := Nat.le_of_dvd (by omega) hgn
        have : 1 ≤ X / g := Nat.div_pos (hle.trans hnX) hg_pos
        omega
      rw [hempty, Finset.sum_empty, abs_zero]
      positivity
    · have hXg_pos : 1 ≤ X / g := Nat.pos_of_ne_zero hXg
      have hreidx :
          (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
            (ArithmeticFunction.moebius n : ℝ)) =
          (ArithmeticFunction.moebius g : ℝ) *
            ∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
              (ArithmeticFunction.moebius m : ℝ) := by
        have hmap :
            (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
              (ArithmeticFunction.moebius n : ℝ)) =
            ∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime E),
              (ArithmeticFunction.moebius (g * m) : ℝ) := by
          refine Finset.sum_bij (fun n _ => n / g) ?_ ?_ ?_ ?_
          · intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hIcc, hmod, hcopE⟩
            rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnX⟩
            have hgn : g ∣ n := by
              have hm : n % g = a % g := by
                rw [← Nat.mod_mod_of_dvd n hgM, hmod, Nat.mod_mod_of_dvd a hgM]
              rw [Nat.mod_eq_zero_of_dvd hga] at hm
              exact Nat.dvd_of_mod_eq_zero hm
            have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg_pos,
              Nat.div_le_div_right hnX⟩, ?_, ?_⟩
            · have hmul_mod : (g * (n / g)) % (g * M') = (g * a') % (g * M') := by
                rwa [hn_eq, hM_eq, ha_eq]
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmul_mod
              exact Nat.eq_of_mul_eq_mul_left hg_pos hmul_mod
            · rw [← hn_eq] at hcopE
              exact (Nat.coprime_mul_iff_left.mp hcopE).2
          · intro n₁ hn₁ n₂ hn₂ heq
            have hgn1 : g ∣ n₁ := by
              have hm : n₁ % g = a % g := by
                rw [← Nat.mod_mod_of_dvd n₁ hgM, (Finset.mem_filter.mp hn₁).2.1, Nat.mod_mod_of_dvd a hgM]
              rw [Nat.mod_eq_zero_of_dvd hga] at hm; exact Nat.dvd_of_mod_eq_zero hm
            have hgn2 : g ∣ n₂ := by
              have hm : n₂ % g = a % g := by
                rw [← Nat.mod_mod_of_dvd n₂ hgM, (Finset.mem_filter.mp hn₂).2.1, Nat.mod_mod_of_dvd a hgM]
              rw [Nat.mod_eq_zero_of_dvd hga] at hm; exact Nat.dvd_of_mod_eq_zero hm
            calc
              n₁ = g * (n₁ / g) := (Nat.mul_div_cancel' hgn1).symm
              _ = g * (n₂ / g) := by rw [heq]
              _ = n₂ := Nat.mul_div_cancel' hgn2
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hIcc, hmod, hcopE⟩
            rcases Finset.mem_Icc.mp hIcc with ⟨hm1, hmX⟩
            refine ⟨g * m, ?_, Nat.mul_div_right m hg_pos⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_, ?_⟩
            · calc
                g * m ≤ g * (X / g) := Nat.mul_le_mul_left g hmX
                _ ≤ X := Nat.mul_div_le X g
            · rw [← hM_eq, ← ha_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
            · exact Nat.coprime_mul_iff_left.mpr ⟨hg_copE, hcopE⟩
          · intro n hn
            have hgn : g ∣ n := by
              have hm : n % g = a % g := by
                rw [← Nat.mod_mod_of_dvd n hgM, (Finset.mem_filter.mp hn).2.1, Nat.mod_mod_of_dvd a hgM]
              rw [Nat.mod_eq_zero_of_dvd hga] at hm; exact Nat.dvd_of_mod_eq_zero hm
            rw [Nat.mul_div_cancel' hgn]
        rw [hmap, Finset.mul_sum]
        have hstep :
            (∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime E),
              (ArithmeticFunction.moebius (g * m) : ℝ)) =
            ∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime E),
              if m.Coprime g then
                (ArithmeticFunction.moebius g : ℝ) * (ArithmeticFunction.moebius m : ℝ)
              else 0 := by
          apply Finset.sum_congr rfl
          intro m _
          have hm := moebius_mul_eq g m hg_sf
          split_ifs with hc
          · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at hm
            exact_mod_cast hm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hm
            exact_mod_cast hm
        rw [hstep, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m
        simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
        tauto
      rw [hreidx, abs_mul]
      have hμg_le : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hg_sf
        rw [h]
        norm_cast
        simp
      have hinner :
          |∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
            (ArithmeticFunction.moebius m : ℝ)| ≤
          C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
            ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
        set S_C : ℂ :=
          ∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
            ((ArithmeticFunction.moebius m : ℤ) : ℂ)
        have hnorm_eq :
            |∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
              (ArithmeticFunction.moebius m : ℝ)| = ‖S_C‖ := by
          have hcast : S_C = ((∑ m ∈ (Finset.Icc 1 (X / g)).filter
              (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
              (ArithmeticFunction.moebius m : ℝ) : ℝ) : ℂ) := by
            simp only [S_C, Complex.ofReal_sum, Complex.ofReal_intCast]
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        have ha'_unit : IsUnit (a' : ZMod M') := (ZMod.isUnit_iff_coprime a' M').mpr ha'_cop
        have hphi_pos : (0 : ℝ) < (M'.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hM'_pos
        have horth : (M'.totient : ℂ) * S_C =
            ∑ χ : DirichletCharacter ℂ M',
              χ (a' : ZMod M')⁻¹ *
                ∑ m ∈ Finset.Icc 1 (X / g),
                  χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                    ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                    ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) := by
          have hstep1 : (M'.totient : ℂ) * S_C =
              ∑ m ∈ Finset.Icc 1 (X / g),
                (if (a' : ZMod M') = (m : ZMod M') then (M'.totient : ℂ) else 0) *
                  (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                  ((ArithmeticFunction.moebius m : ℤ) : ℂ) := by
            simp only [S_C, Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro m _
            have hmod_iff : m % M' = a' % M' ↔ (a' : ZMod M') = (m : ZMod M') := by
              rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
            by_cases h1 : m % M' = a' % M' <;> by_cases h2 : m.Coprime (E * g)
            · have h1' : (a' : ZMod M') = (m : ZMod M') := hmod_iff.mp h1
              rw [if_pos ⟨h1, h2⟩, if_pos h1', if_pos h2]; ring
            · simp only [h2, and_false, ↓reduceIte, mul_zero, zero_mul]
            · have hne : (a' : ZMod M') ≠ (m : ZMod M') := fun h => h1 (hmod_iff.mpr h)
              simp only [h1, false_and, ↓reduceIte, hne, mul_zero, zero_mul]
            · simp only [h2, and_false, ↓reduceIte, mul_zero, zero_mul]
          rw [hstep1]
          have hstep2 :
              (∑ m ∈ Finset.Icc 1 (X / g),
                (if (a' : ZMod M') = (m : ZMod M') then (M'.totient : ℂ) else 0) *
                  (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                  ((ArithmeticFunction.moebius m : ℤ) : ℂ)) =
              ∑ m ∈ Finset.Icc 1 (X / g),
                ∑ χ : DirichletCharacter ℂ M',
                  χ (a' : ZMod M')⁻¹ *
                    (χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                      ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                      ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [← DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha'_unit (m : ZMod M'),
              Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro χ _
            simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
            ring
          rw [hstep2, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro χ _
          rw [Finset.mul_sum]
        have hnorm_phi : (M'.totient : ℝ) * ‖S_C‖ = ‖(M'.totient : ℂ) * S_C‖ := by
          rw [norm_mul, Complex.norm_natCast]
        have hcard_char : (Fintype.card (DirichletCharacter ℂ M') : ℝ) = (M'.totient : ℝ) := by
          have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M'
          rw [Nat.card_eq_fintype_card] at hc
          exact_mod_cast hc
        have hbound_sum :
            ‖(M'.totient : ℂ) * S_C‖ ≤
            (M'.totient : ℝ) * (C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
              ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) := by
          rw [horth]
          calc
            ‖∑ χ : DirichletCharacter ℂ M',
                χ (a' : ZMod M')⁻¹ *
                  ∑ m ∈ Finset.Icc 1 (X / g),
                    χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                      ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                      ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))‖
                ≤ ∑ χ : DirichletCharacter ℂ M',
                    ‖χ (a' : ZMod M')⁻¹ *
                      ∑ m ∈ Finset.Icc 1 (X / g),
                        χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                          ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                          ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))‖ := norm_sum_le _ _
            _ ≤ ∑ _χ : DirichletCharacter ℂ M',
                  C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                    ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
                  apply Finset.sum_le_sum
                  intro χ _
                  rw [norm_mul]
                  have hχ1 : ‖χ (a' : ZMod M')⁻¹‖ ≤ 1 := χ.norm_le_one _
                  have hq := hq9r M' (E * g) (X / g) hXg_pos χ 0
                  have hq0a : GoldbachQuasiRh.q0a ((1 : ℝ) / 2) = (3 : ℝ) / 4 := by
                    dsimp [GoldbachQuasiRh.q0a]; norm_num
                  rw [hq0a, abs_zero, add_zero] at hq
                  have hprod_eq : (M' : ℝ) * ((E * g : ℕ) : ℝ) * 2 = 2 * (M : ℝ) * (E : ℝ) := by
                    have hMR : (g : ℝ) * (M' : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
                    rw [Nat.cast_mul, ← hMR]
                    ring
                  have hX_le : ((X / g : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by
                    have : X / g ≤ X := Nat.div_le_self X g
                    have : ((X / g : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
                    linarith
                  have hX_pow : ((X / g : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤
                      ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by norm_num)
                  have hnorm_le :
                      ‖∑ m ∈ Finset.Icc 1 (X / g),
                        χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                          ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                          ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))‖ ≤
                      C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                        ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
                    calc
                      _ ≤ C₀ * ((M' : ℝ) * ((E * g : ℕ) : ℝ) * 2) ^ ((1 : ℝ) / 1000) *
                            ((X / g : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := hq
                      _ = C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                            ((X / g : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by rw [hprod_eq]
                      _ ≤ C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                            ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) :=
                            mul_le_mul_of_nonneg_left hX_pow (by positivity)
                  calc
                    ‖χ (a' : ZMod M')⁻¹‖ *
                        ‖∑ m ∈ Finset.Icc 1 (X / g),
                          χ (m : ZMod M') * (if m.Coprime (E * g) then (1 : ℂ) else 0) *
                            ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                            ((m : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))‖
                        ≤ 1 * (C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                            ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) :=
                          mul_le_mul hχ1 hnorm_le (norm_nonneg _) zero_le_one
                    _ = _ := one_mul _
            _ = (M'.totient : ℝ) * (C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                  ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char]
        rw [← hnorm_phi] at hbound_sum
        exact le_of_mul_le_mul_left hbound_sum hphi_pos
      calc
        |(ArithmeticFunction.moebius g : ℝ)| *
            |∑ m ∈ (Finset.Icc 1 (X / g)).filter (fun m => m % M' = a' % M' ∧ m.Coprime (E * g)),
              (ArithmeticFunction.moebius m : ℝ)|
            ≤ 1 * (C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
                ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) :=
              mul_le_mul hμg_le hinner (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  · have hzero :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
          (ArithmeticFunction.moebius n : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hmod, hcopE⟩
      have hgM : g ∣ M := Nat.gcd_dvd_right a M
      have hga : g ∣ a := Nat.gcd_dvd_left a M
      have hgn : g ∣ n := by
        have hm : n % g = a % g := by
          rw [← Nat.mod_mod_of_dvd n hgM, hmod, Nat.mod_mod_of_dvd a hgM]
        rw [Nat.mod_eq_zero_of_dvd hga] at hm
        exact Nat.dvd_of_mod_eq_zero hm
      by_cases hsf : Squarefree g
      · exfalso
        have hcop_gE : g.Coprime E := Nat.Coprime.coprime_dvd_left hgn hcopE
        exact hgood ⟨hsf, hcop_gE⟩
      · have hnot_sf_n : ¬ Squarefree n := fun h => hsf (h.squarefree_of_dvd hgn)
        have h0 : ArithmeticFunction.moebius n = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf_n
        simp [h0]
    rw [hzero, abs_zero]
    positivity

private lemma factorization_prod_prime_pow (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) (p : ℕ) (hp : p ∈ S) :
    (∏ q ∈ S, q ^ e q).factorization p = e p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hp (Finset.notMem_empty p)
  | @insert a s ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ e q) ≠ 0 :=
      (Finset.prod_pos (fun q hq => pow_pos (hsP q hq).pos _)).ne'
    rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ haP.ne_zero) hprod_ne,
      Finsupp.add_apply, haP.factorization_pow]
    rcases Finset.mem_insert.mp hp with rfl | hps
    · have hnot : (∏ q ∈ s, q ^ e q).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        obtain ⟨q, hq, hqp⟩ := haP.prime.exists_mem_finset_dvd hdvd
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq haP (hsP q hq)).mp (haP.dvd_of_dvd_pow hqp)
        exact ha (heq ▸ hq)
      rw [Finsupp.single_eq_same, hnot, add_zero]
    · have hne : p ≠ a := fun h => ha (h ▸ hps)
      rw [Finsupp.single_eq_of_ne hne, zero_add, ih hsP hps]

private lemma liouville_eq_sum_sq_moebius (n : ℕ) (hn : 1 ≤ n) :
    (ArithmeticFunction.liouville n : ℝ) =
      ∑ c ∈ (Finset.Icc 1 n).filter (fun c => c ^ 2 ∣ n),
        (ArithmeticFunction.moebius (n / c ^ 2) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  let c₀ : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)
  have hmul : s * c₀ ^ 2 = n := by
    have h1 : s * c₀ ^ 2 = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simp only [s, c₀, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h1]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have hc₀_pos : 0 < c₀ :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hs_pos : 0 < s :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hc₀_sq_dvd : c₀ ^ 2 ∣ n := ⟨s, by linarith⟩
  have hc₀_le : c₀ ≤ n := by
    have h1 : c₀ ≤ c₀ ^ 2 := by nlinarith
    exact h1.trans (Nat.le_of_dvd (by omega) hc₀_sq_dvd)
  have hs_sf : Squarefree s := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_dvd_n : p ∣ n := (dvd_of_mul_right_dvd hpp).trans ⟨c₀ ^ 2, hmul.symm⟩
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_n, hn0⟩
    have hfac_s : s.factorization p = n.factorization p % 2 :=
      factorization_prod_prime_pow n.primeFactors (fun q => n.factorization q % 2)
        (fun q hq => Nat.prime_of_mem_primeFactors hq) p hp_mem
    have hge2 : 2 ≤ s.factorization p := by
      have h1 : p ^ 2 ∣ s := by simpa [sq] using hpp
      exact (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp h1
    omega
  have hmem_c₀ : c₀ ∈ (Finset.Icc 1 n).filter (fun c => c ^ 2 ∣ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc₀_pos, hc₀_le⟩, hc₀_sq_dvd⟩
  have hsum_single :
      (∑ c ∈ (Finset.Icc 1 n).filter (fun c => c ^ 2 ∣ n),
        (ArithmeticFunction.moebius (n / c ^ 2) : ℝ)) =
      (ArithmeticFunction.moebius (n / c₀ ^ 2) : ℝ) := by
    refine Finset.sum_eq_single c₀ ?_ (fun h => absurd hmem_c₀ h)
    intro c hc hne
    rcases Finset.mem_filter.mp hc with ⟨hIcc, hcdvd⟩
    have hc_pos : 0 < c := (Finset.mem_Icc.mp hIcc).1
    have hcdvd_c₀ : c ∣ c₀ := by
      rw [← Nat.factorization_le_iff_dvd hc_pos.ne' hc₀_pos.ne']
      intro p
      by_cases hp : p.Prime
      · have h1 : (c ^ 2).factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hc_pos.ne') hn0).mpr hcdvd p
        have h2 : n.factorization p = s.factorization p + 2 * c₀.factorization p := by
          rw [← hmul, Nat.factorization_mul hs_pos.ne' (pow_ne_zero 2 hc₀_pos.ne'),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have h3 : (c ^ 2).factorization p = 2 * c.factorization p := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have h4 : s.factorization p ≤ 1 := by
          by_contra hgt
          have hsq : p ^ 2 ∣ s := (hp.pow_dvd_iff_le_factorization hs_pos.ne').mpr (by omega)
          exact hp.not_isUnit (hs_sf p (by simpa [sq] using hsq))
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    obtain ⟨k, hk⟩ := hcdvd_c₀
    have hk_ge2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hk; omega
      have hk1 : k ≠ 1 := fun h => hne (by rw [h, mul_one] at hk; exact hk.symm)
      omega
    have hdiv_eq : n / c ^ 2 = s * k ^ 2 := by
      have h1 : n = (s * k ^ 2) * c ^ 2 := by rw [← hmul, hk]; ring
      rw [h1, Nat.mul_div_cancel _ (pow_pos hc_pos 2)]
    have hnot_sf : ¬ Squarefree (n / c ^ 2) := by
      rw [hdiv_eq]
      intro hsf
      have hkdvd : k * k ∣ s * k ^ 2 := ⟨s, by ring⟩
      have hku : IsUnit k := hsf k hkdvd
      rw [Nat.isUnit_iff] at hku
      omega
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]
  rw [hsum_single]
  have hdiv_c₀ : n / c₀ ^ 2 = s := by
    rw [← hmul, Nat.mul_div_cancel _ (pow_pos hc₀_pos 2)]
  rw [hdiv_c₀]
  have hliouv : ArithmeticFunction.liouville n = ArithmeticFunction.moebius s := by
    have hln : ArithmeticFunction.liouville n = (-1 : ℤ) ^ n.primeFactorsList.length := by
      simp [ArithmeticFunction.liouville_apply, ArithmeticFunction.cardFactors_apply, hn0]
    have hms : ArithmeticFunction.moebius s = (-1 : ℤ) ^ s.primeFactorsList.length := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hs_sf, ArithmeticFunction.cardFactors_apply]
    have hlen : n.primeFactorsList.length = s.primeFactorsList.length + 2 * c₀.primeFactorsList.length := by
      rw [← hmul, (Nat.perm_primeFactorsList_mul hs_pos.ne' (pow_ne_zero 2 hc₀_pos.ne')).length_eq,
        List.length_append, sq, (Nat.perm_primeFactorsList_mul hc₀_pos.ne' hc₀_pos.ne').length_eq,
        List.length_append]
      omega
    rw [hln, hms, hlen, pow_add, pow_mul]
    norm_num
  exact_mod_cast hliouv

private lemma fixed_M_e_c_bound (C₀ : ℝ) (hC₀_nn : 0 ≤ C₀)
    (hap : ∀ (M E a X : ℕ), 1 ≤ M → 1 ≤ E →
      |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
        (ArithmeticFunction.moebius n : ℝ)| ≤
        C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
          ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000))
    (H M e c : ℕ) (hH : 1 ≤ H) (hM : 1 ≤ M) (he : 1 ≤ e) (hc : 1 ≤ c)
    (he_sf : Squarefree e) (heM : e.Coprime M) :
    |∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ c ^ 2 ∣ u),
      (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
      C₀ * (2 * (M : ℝ) * (e : ℝ)) ^ ((1 : ℝ) / 1000) *
        ((H : ℝ) / (c : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
  classical
  set g₁ := Nat.gcd (c ^ 2) M
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right (c ^ 2) (by omega)
  by_cases hg₁H : g₁ ∣ H
  · set M₁ := M / g₁
    set c₁ := c ^ 2 / g₁
    set H₁ := H / g₁
    have hg₁M : g₁ ∣ M := Nat.gcd_dvd_right (c ^ 2) M
    have hg₁c : g₁ ∣ c ^ 2 := Nat.gcd_dvd_left (c ^ 2) M
    have hM₁_pos : 0 < M₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hg₁M) hg₁_pos
    have hM₁_le : M₁ ≤ M := Nat.div_le_self M g₁
    have hc₁_cop : c₁.Coprime M₁ := by
      have h := Nat.coprime_div_gcd_div_gcd hg₁_pos
      simpa [g₁, c₁, M₁] using h
    set e' := e / Nat.gcd e (c ^ 2)
    have he'_dvd : e' ∣ e := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left e (c ^ 2))
    have he'_pos : 0 < e' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left e (c ^ 2)))
      (Nat.gcd_pos_of_pos_left (c ^ 2) (by omega))
    have he'_le : e' ≤ e := Nat.div_le_self e _
    have he'_sf : Squarefree e' := he_sf.squarefree_of_dvd he'_dvd
    have he'M₁ : e'.Coprime M₁ :=
      (heM.coprime_dvd_left he'_dvd).coprime_dvd_right (Nat.div_dvd_of_dvd hg₁M)
    have hprod_cop : (c₁ * e').Coprime M₁ := hc₁_cop.mul_left he'M₁
    have : NeZero M₁ := ⟨by omega⟩
    have hunit : IsUnit ((c₁ * e' : ℕ) : ZMod M₁) := (ZMod.isUnit_iff_coprime _ _).mpr hprod_cop
    set a_z : ZMod M₁ := ((c₁ * e' : ℕ) : ZMod M₁)⁻¹ * (H₁ : ZMod M₁)
    set a₂ : ℕ := a_z.val
    have ha₂_eq : ((c₁ * e' * a₂ : ℕ) : ZMod M₁) = (H₁ : ZMod M₁) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      dsimp only [a_z]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
    have hdiv_iff : ∀ w : ℕ, e ∣ c ^ 2 * w ↔ e' ∣ w := by
      intro w
      set ge := Nat.gcd e (c ^ 2)
      set c₂ := c ^ 2 / ge
      have hge_pos : 0 < ge := Nat.gcd_pos_of_pos_left (c ^ 2) (by omega)
      have he_eq : ge * e' = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e (c ^ 2))
      have hc2_eq : ge * c₂ = c ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right e (c ^ 2))
      have hcop_ec : e'.Coprime c₂ := by
        have h := Nat.coprime_div_gcd_div_gcd hge_pos
        simpa [e', ge, c₂] using h
      constructor
      · intro h
        rw [← he_eq, ← hc2_eq, mul_assoc] at h
        have h1 : e' ∣ c₂ * w := (mul_dvd_mul_iff_left hge_pos.ne').mp h
        exact hcop_ec.dvd_of_dvd_mul_left h1
      · intro h
        rw [← he_eq, ← hc2_eq, mul_assoc]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)
    have hcong_iff : ∀ v : ℕ, (c ^ 2 * (e' * v)) % M = H % M ↔ v % M₁ = a₂ % M₁ := by
      intro v
      have hM_eq : g₁ * M₁ = M := Nat.mul_div_cancel' hg₁M
      have hc_eq : g₁ * c₁ = c ^ 2 := Nat.mul_div_cancel' hg₁c
      have hH_eq : g₁ * H₁ = H := Nat.mul_div_cancel' hg₁H
      have h1 : (c ^ 2 * (e' * v)) % M = H % M ↔ (c₁ * e' * v) % M₁ = H₁ % M₁ := by
        rw [← hM_eq, ← hc_eq, ← hH_eq, show g₁ * c₁ * (e' * v) = g₁ * (c₁ * e' * v) by ring,
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg₁_pos h, fun h => by rw [h]⟩
      rw [h1]
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
      constructor
      · intro hz
        have hz' : ((c₁ * e' : ℕ) : ZMod M₁) * (v : ZMod M₁) = (H₁ : ZMod M₁) := by
          simpa [Nat.cast_mul, mul_assoc] using hz
        have := congrArg (fun x => ((c₁ * e' : ℕ) : ZMod M₁)⁻¹ * x) hz'
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] at this
        simpa [a₂, a_z, ZMod.natCast_zmod_val] using this
      · intro hv
        have hz : ((c₁ * e' * v : ℕ) : ZMod M₁) = ((c₁ * e' * a₂ : ℕ) : ZMod M₁) := by
          push_cast; rw [hv]
        exact hz.trans ha₂_eq
    set X := (H - 1) / (c ^ 2 * e')
    have hreidx :
        (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ c ^ 2 ∣ u),
          (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)) =
        (ArithmeticFunction.moebius e' : ℝ) *
          ∑ v ∈ (Finset.Icc 1 X).filter (fun v => v % M₁ = a₂ % M₁ ∧ v.Coprime e'),
            (ArithmeticFunction.moebius v : ℝ) := by
      have hmap :
          (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ c ^ 2 ∣ u),
            (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)) =
          ∑ v ∈ (Finset.Icc 1 X).filter (fun v => v % M₁ = a₂ % M₁),
            (ArithmeticFunction.moebius (e' * v) : ℝ) := by
        refine Finset.sum_bij (fun u _ => u / (c ^ 2 * e')) ?_ ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hIoo, hmod, heu, hc2u⟩
          rcases Finset.mem_Ioo.mp hIoo with ⟨hu0, huH⟩
          obtain ⟨w, rfl⟩ := hc2u
          have he'w : e' ∣ w := (hdiv_iff w).mp heu
          obtain ⟨v, rfl⟩ := he'w
          have hpos_ce : 0 < c ^ 2 * e' := by positivity
          have hdiv_v : c ^ 2 * (e' * v) / (c ^ 2 * e') = v := by
            rw [← mul_assoc, Nat.mul_div_cancel_left _ hpos_ce]
          rw [hdiv_v]
          have hv_pos : 1 ≤ v := by
            by_contra hv0; have : v = 0 := by omega
            subst this; simp at hu0
          have hv_le : v ≤ X := by
            have h1 : (c ^ 2 * e') * v ≤ H - 1 := by
              have hmul_eq : (c ^ 2 * e') * v = c ^ 2 * (e' * v) := by ring
              omega
            exact (Nat.le_div_iff_mul_le hpos_ce).mpr (by rw [mul_comm]; exact h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩, (hcong_iff v).mp hmod⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          rcases Finset.mem_filter.mp hu₁ with ⟨_, _, he1, hc1⟩
          rcases Finset.mem_filter.mp hu₂ with ⟨_, _, he2, hc2⟩
          obtain ⟨w₁, rfl⟩ := hc1; obtain ⟨v₁, rfl⟩ := (hdiv_iff w₁).mp he1
          obtain ⟨w₂, rfl⟩ := hc2; obtain ⟨v₂, rfl⟩ := (hdiv_iff w₂).mp he2
          have hpos_ce : 0 < c ^ 2 * e' := by positivity
          have h1 : c ^ 2 * (e' * v₁) / (c ^ 2 * e') = v₁ := by
            rw [← mul_assoc, Nat.mul_div_cancel_left _ hpos_ce]
          have h2 : c ^ 2 * (e' * v₂) / (c ^ 2 * e') = v₂ := by
            rw [← mul_assoc, Nat.mul_div_cancel_left _ hpos_ce]
          rw [h1, h2] at heq
          rw [heq]
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hIcc, hmod⟩
          rcases Finset.mem_Icc.mp hIcc with ⟨hv1, hvX⟩
          have hpos_ce : 0 < c ^ 2 * e' := by positivity
          refine ⟨c ^ 2 * (e' * v), ?_, ?_⟩
          · have hltH : c ^ 2 * (e' * v) < H := by
              have h1 : c ^ 2 * (e' * v) ≤ (c ^ 2 * e') * X := by
                rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hvX
              have h2 : (c ^ 2 * e') * X ≤ H - 1 := Nat.mul_div_le (H - 1) (c ^ 2 * e')
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by positivity, hltH⟩,
              (hcong_iff v).mpr hmod, (hdiv_iff (e' * v)).mpr (dvd_mul_right e' v), dvd_mul_right _ _⟩
          · rw [← mul_assoc, Nat.mul_div_cancel_left _ hpos_ce]
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, _, heu, hc2u⟩
          obtain ⟨w, rfl⟩ := hc2u; obtain ⟨v, rfl⟩ := (hdiv_iff w).mp heu
          have hpos_ce : 0 < c ^ 2 * e' := by positivity
          have h1 : c ^ 2 * (e' * v) / (c ^ 2 * e') = v := by
            rw [← mul_assoc, Nat.mul_div_cancel_left _ hpos_ce]
          have h2 : c ^ 2 * (e' * v) / c ^ 2 = e' * v := Nat.mul_div_cancel_left _ (pow_pos (by omega) 2)
          rw [h1, h2]
      rw [hmap, Finset.mul_sum]
      have hstep :
          (∑ v ∈ (Finset.Icc 1 X).filter (fun v => v % M₁ = a₂ % M₁),
            (ArithmeticFunction.moebius (e' * v) : ℝ)) =
          ∑ v ∈ (Finset.Icc 1 X).filter (fun v => v % M₁ = a₂ % M₁),
            if v.Coprime e' then
              (ArithmeticFunction.moebius e' : ℝ) * (ArithmeticFunction.moebius v : ℝ)
            else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        have hm := moebius_mul_eq e' v he'_sf
        split_ifs with hcop
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h)] at hm; exact_mod_cast hm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcop)] at hm; exact_mod_cast hm
      rw [hstep, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter]; tauto
    rw [hreidx, abs_mul]
    have hμe_le : |(ArithmeticFunction.moebius e' : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree he'_sf]
      norm_cast; simp
    have hap1 := hap M₁ e' a₂ X hM₁_pos he'_pos
    have hMe_le : 2 * (M₁ : ℝ) * (e' : ℝ) ≤ 2 * (M : ℝ) * (e : ℝ) := by
      have h1 : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁_le
      have h2 : (e' : ℝ) ≤ (e : ℝ) := by exact_mod_cast he'_le
      nlinarith
    have hX_le : (X : ℝ) ≤ (H : ℝ) / (c : ℝ) ^ 2 := by
      have h1 : X ≤ H / c ^ 2 := by
        calc
          X = (H - 1) / (c ^ 2 * e') := rfl
          _ ≤ H / (c ^ 2 * e') := Nat.div_le_div_right (Nat.sub_le H 1)
          _ ≤ H / c ^ 2 := Nat.div_le_div_left (Nat.le_mul_of_pos_right _ he'_pos) (pow_pos (by omega) 2)
      calc
        (X : ℝ) ≤ ((H / c ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (H : ℝ) / ((c ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (H : ℝ) / (c : ℝ) ^ 2 := by push_cast; rfl
    have hpow1 : (2 * (M₁ : ℝ) * (e' : ℝ)) ^ ((1 : ℝ) / 1000) ≤
        (2 * (M : ℝ) * (e : ℝ)) ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (by positivity) hMe_le (by norm_num)
    have hpow2 : ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤
        ((H : ℝ) / (c : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    calc
      |(ArithmeticFunction.moebius e' : ℝ)| *
          |∑ v ∈ (Finset.Icc 1 X).filter (fun v => v % M₁ = a₂ % M₁ ∧ v.Coprime e'),
            (ArithmeticFunction.moebius v : ℝ)|
          ≤ 1 * (C₀ * (2 * (M₁ : ℝ) * (e' : ℝ)) ^ ((1 : ℝ) / 1000) *
              ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) :=
            mul_le_mul hμe_le hap1 (abs_nonneg _) zero_le_one
      _ = C₀ * (2 * (M₁ : ℝ) * (e' : ℝ)) ^ ((1 : ℝ) / 1000) *
            ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := one_mul _
      _ ≤ C₀ * (2 * (M : ℝ) * (e : ℝ)) ^ ((1 : ℝ) / 1000) *
            ((H : ℝ) / (c : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
            have h1 := mul_le_mul_of_nonneg_left hpow1 hC₀_nn
            exact mul_le_mul h1 hpow2 (by positivity) (by positivity)
  · have hempty : (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ c ^ 2 ∣ u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hcond
      apply hg₁H
      have hg₁M : g₁ ∣ M := Nat.gcd_dvd_right (c ^ 2) M
      have hg₁u : g₁ ∣ u := (Nat.gcd_dvd_left (c ^ 2) M).trans hcond.2.2
      have hmod : H % g₁ = u % g₁ := by
        rw [← Nat.mod_mod_of_dvd H hg₁M, ← hcond.1, Nat.mod_mod_of_dvd u hg₁M]
      rw [Nat.mod_eq_zero_of_dvd hg₁u] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity

end GrhApBound

section SmoothRankin

private def isSmooth (z : ℝ) (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z

private lemma prod_one_add_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 + f x)) = ∑ S ∈ P.powerset, ∏ x ∈ S, f x := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, ∏ x ∈ insert a D, f x) =
            f a * ∑ D ∈ s.powerset, ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.prod_insert haD]
        rw [himg]; ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

private lemma prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) (r : ℝ) :
    (∏ x ∈ S, f x) ^ r = ∏ x ∈ S, (f x) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow hfa (Finset.prod_nonneg hfs), ih hfs]

open scoped Classical in
private lemma smooth_moebius_indicator (z : ℝ) (h : ℕ) (hh : 1 ≤ h) :
    (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) =
      ∑ d ∈ h.divisors.filter (isSmooth z), (ArithmeticFunction.moebius d : ℝ) := by
  have hh0 : h ≠ 0 := by omega
  let S : Finset ℕ := h.primeFactors.filter (fun p => (p : ℝ) ≤ z)
  let s : ℕ := ∏ p ∈ S, p ^ (h.factorization p)
  have hs_dvd : s ∣ h := by
    have hprod : ∏ p ∈ h.primeFactors, p ^ (h.factorization p) = h := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hh0
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset S h.primeFactors (fun p => p ^ h.factorization p)
      (Finset.filter_subset _ _)
  have hs_pos : 0 < s :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _)
  have hdiv_eq : h.divisors.filter (isSmooth z) = s.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdh, _⟩, hsm⟩
      refine ⟨?_, hs_pos.ne'⟩
      have hd0 : d ≠ 0 := fun h0 => hh0 (zero_dvd_iff.mp (h0 ▸ hdh))
      rw [← Nat.factorization_le_iff_dvd hd0 hs_pos.ne']
      intro p
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ d
        · have hp_mem : p ∈ S :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdh, hh0⟩, hsm p hp hpd⟩
          have hfac_s : s.factorization p = h.factorization p :=
            factorization_prod_prime_pow S (fun q => h.factorization q)
              (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) p hp_mem
          rw [hfac_s]
          exact (Nat.factorization_le_iff_dvd hd0 hh0).mpr hdh p
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · rintro ⟨hds, _⟩
      refine ⟨⟨hds.trans hs_dvd, hh0⟩, ?_⟩
      intro p hp hpd
      have hps : p ∣ s := hpd.trans hds
      obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hps
      have hqPrime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpq)
      rw [heq]
      exact (Finset.mem_filter.mp hq).2
  rw [hdiv_eq]
  have hmob : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ)) = if s = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f s) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h1
    have h2 : ∑ x ∈ s.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
        (if x.2 = 0 then (0 : ℤ) else 1) = ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * (if b = 0 then 0 else 1))]
      apply Finset.sum_congr rfl
      intro d hd
      have hsd : s / d ≠ 0 := by
        have h1 := Nat.mem_divisors.mp hd
        have hd_le : d ≤ s := Nat.le_of_dvd hs_pos h1.1
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos h1.1 hs_pos
        exact (Nat.div_pos hd_le hd_pos).ne'
      simp [hsd]
    rw [← h2]
    simpa [hs_pos.ne'] using h1
  have hs_iff : s = 1 ↔ (h = 1 ∨ z < (h.minFac : ℝ)) := by
    constructor
    · intro hs1
      by_cases hh1 : h = 1
      · left; exact hh1
      · right
        by_contra hle
        push_neg at hle
        have hp : h.minFac.Prime := Nat.minFac_prime hh1
        have hmem : h.minFac ∈ S :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd h, hh0⟩, hle⟩
        have hfac_ge : 1 ≤ h.factorization h.minFac :=
          (hp.pow_dvd_iff_le_factorization hh0).mp (by simpa using Nat.minFac_dvd h)
        have hge2 : 2 ≤ h.minFac ^ (h.factorization h.minFac) := by
          calc
            2 ≤ h.minFac := hp.two_le
            _ = h.minFac ^ 1 := (pow_one _).symm
            _ ≤ h.minFac ^ (h.factorization h.minFac) := Nat.pow_le_pow_right hp.pos hfac_ge
        have hdvd_s : h.minFac ^ (h.factorization h.minFac) ∣ s := Finset.dvd_prod_of_mem _ hmem
        rw [hs1] at hdvd_s
        have := Nat.le_of_dvd Nat.one_pos hdvd_s
        omega
    · intro hcond
      have hS_empty : S = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hle
        rcases hcond with rfl | hgt
        · simp at hp
        · have hpPrime := Nat.prime_of_mem_primeFactors hp
          have hpdvd := Nat.dvd_of_mem_primeFactors hp
          have hmin_le : h.minFac ≤ p := Nat.minFac_le_of_dvd hpPrime.two_le hpdvd
          have hminR : (h.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin_le
          linarith
      simp [s, hS_empty]
  have hcast : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) := by
    simp
  rw [hcast, hmob]
  by_cases hs1 : s = 1
  · simp [hs1, hs_iff.mp hs1]
  · have hnot : ¬ (h = 1 ∨ z < (h.minFac : ℝ)) := fun hc => hs1 (hs_iff.mpr hc)
    simp [hs1, hnot]

open scoped Classical in
private lemma rankin_smooth_tail :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ (H D : ℕ) (z : ℝ), 1 ≤ D → 8 ≤ z →
      (∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d), (1 : ℝ) / (d : ℝ)) ≤
        C_R * (D : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ) := by
  obtain ⟨Cm, hCm, hMert⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set B_m : ℝ := ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant + Cm / Real.log 2
  refine ⟨Real.exp (3 * max 0 B_m), Real.exp_pos _, ?_⟩
  intro H D z hD hz
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  set σ : ℝ := 1 / Real.log z
  have hσ_pos : 0 < σ := one_div_pos.mpr hlogz_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set Pz := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  have hsum_le_prod :
      (∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
        (1 : ℝ) / (d : ℝ) ^ (1 - σ)) ≤
      ∏ p ∈ Pz, (1 + (1 : ℝ) / (p : ℝ) ^ (1 - σ)) := by
    rw [prod_one_add_eq_powerset Pz (fun p => (1 : ℝ) / (p : ℝ) ^ (1 - σ))]
    have hmap : ∀ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
        d.primeFactors ∈ Pz.powerset := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨_, _, hsm⟩
      rw [Finset.mem_powerset]
      intro p hp
      have hpPrime := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      have hpz : (p : ℝ) ≤ z := hsm p hpPrime hpdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.one_lt.le,
        (Nat.le_floor_iff (by linarith)).mpr hpz⟩, hpPrime⟩
    have hinj : Set.InjOn (fun d : ℕ => d.primeFactors)
        (((Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d)) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have hsf1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2.1
      have hsf2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2.1
      calc
        d₁ = ∏ p ∈ d₁.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf1).symm
        _ = ∏ p ∈ d₂.primeFactors, p := by rw [heq]
        _ = d₂ := Nat.prod_primeFactors_of_squarefree hsf2
    have hval : ∀ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
        (1 : ℝ) / (d : ℝ) ^ (1 - σ) = ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) ^ (1 - σ) := by
      intro d hd
      have hsf := (Finset.mem_filter.mp hd).2.1
      have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
      rw [hprod_d, prod_rpow_eq d.primeFactors (fun p : ℕ => (p : ℝ)) (fun p _ => Nat.cast_nonneg p),
        Finset.prod_div_distrib, Finset.prod_const_one]
    let img : Finset (Finset ℕ) :=
      ((Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d)).image (fun d : ℕ => d.primeFactors)
    have himg_sub : img ⊆ Pz.powerset := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨d, hd, rfl⟩
      exact hmap d hd
    have hsum_img :
        (∑ S ∈ img, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (1 - σ)) =
        ∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
          ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) ^ (1 - σ) :=
      Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (1 - σ)) hinj
    calc
      (∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
          (1 : ℝ) / (d : ℝ) ^ (1 - σ))
          = ∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
              ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) ^ (1 - σ) := Finset.sum_congr rfl hval
      _ = ∑ S ∈ img, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (1 - σ) := hsum_img.symm
      _ ≤ ∑ S ∈ Pz.powerset, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (1 - σ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub
              (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  have hprod_le_exp : (∏ p ∈ Pz, (1 + (1 : ℝ) / (p : ℝ) ^ (1 - σ))) ≤
      Real.exp (3 * ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) := by
    have hterm : ∀ p ∈ Pz, 1 + (1 : ℝ) / (p : ℝ) ^ (1 - σ) ≤ Real.exp (3 / (p : ℝ)) := by
      intro p hp
      have hpPrime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
      have hp_le_z : (p : ℝ) ≤ z := by
        have hfl : p ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        exact (Nat.le_floor_iff (by linarith)).mp hfl
      have hp_sig : (p : ℝ) ^ σ ≤ 3 := by
        have h1 : σ * Real.log (p : ℝ) ≤ 1 := by
          have hlogp : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp_pos hp_le_z
          calc
            σ * Real.log (p : ℝ) ≤ σ * Real.log z := mul_le_mul_of_nonneg_left hlogp hσ_pos.le
            _ = 1 := by simp only [σ]; field_simp [hlogz_pos.ne']
        have h2 : (p : ℝ) ^ σ = Real.exp (σ * Real.log (p : ℝ)) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hp_pos]
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [h2]
        exact (Real.exp_le_exp.mpr h1).trans he
      have hdiv_eq : (1 : ℝ) / (p : ℝ) ^ (1 - σ) = (p : ℝ) ^ σ / (p : ℝ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one, one_div_div]
      have hle : (1 : ℝ) / (p : ℝ) ^ (1 - σ) ≤ 3 / (p : ℝ) := by
        rw [hdiv_eq]
        exact div_le_div_of_nonneg_right hp_sig hp_pos.le
      have hexp := Real.add_one_le_exp (3 / (p : ℝ))
      linarith
    calc
      (∏ p ∈ Pz, (1 + (1 : ℝ) / (p : ℝ) ^ (1 - σ)))
          ≤ ∏ p ∈ Pz, Real.exp (3 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
      _ = Real.exp (∑ p ∈ Pz, 3 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (3 * ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
  have hmert_z : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log z) + max 0 B_m := by
    have hM' := (abs_le.mp (hMert z (by linarith))).2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz_ge : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) (by linarith)
    have hCdiv : Cm / Real.log z ≤ Cm / Real.log 2 := div_le_div_of_nonneg_left hCm.le hlog2 hlogz_ge
    have hsub : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ≤
        ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊z⌋₊ := by
      unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
      exact ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
    have hBm : B_m ≤ max 0 B_m := le_max_right 0 B_m
    linarith
  have hrankin :
      (∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d), (1 : ℝ) / (d : ℝ)) ≤
      (D : ℝ) ^ (-σ) *
        ∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
          (1 : ℝ) / (d : ℝ) ^ (1 - σ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd_gt : D < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hD_le_d : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
    have hpow_le : (d : ℝ) ^ (-σ) ≤ (D : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hD_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hD_pos σ) (Real.rpow_le_rpow hD_pos.le hD_le_d hσ_pos.le)
    have heq : (1 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-σ) * ((1 : ℝ) / (d : ℝ) ^ (1 - σ)) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one, one_div_div, Real.rpow_neg hd_pos.le]
      have hne : (d : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hd_pos σ).ne'
      field_simp [hne, hd_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hexp_eval : Real.exp (3 * (Real.log (Real.log z) + max 0 B_m)) =
      Real.exp (3 * max 0 B_m) * (Real.log z) ^ (3 : ℝ) := by
    rw [mul_add, Real.exp_add, mul_comm (3 : ℝ) (Real.log (Real.log z)), Real.exp_mul,
      Real.exp_log hlogz_pos, mul_comm]
  calc
    (∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d), (1 : ℝ) / (d : ℝ))
        ≤ (D : ℝ) ^ (-σ) *
            ∑ d ∈ (Finset.Ioc D H).filter (fun d => Squarefree d ∧ isSmooth z d),
              (1 : ℝ) / (d : ℝ) ^ (1 - σ) := hrankin
    _ ≤ (D : ℝ) ^ (-σ) * (∏ p ∈ Pz, (1 + (1 : ℝ) / (p : ℝ) ^ (1 - σ))) :=
          mul_le_mul_of_nonneg_left hsum_le_prod (Real.rpow_nonneg hD_pos.le _)
    _ ≤ (D : ℝ) ^ (-σ) * Real.exp (3 * ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le_exp (Real.rpow_nonneg hD_pos.le _)
    _ ≤ (D : ℝ) ^ (-σ) * Real.exp (3 * (Real.log (Real.log z) + max 0 B_m)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hD_pos.le _)
          linarith
    _ = Real.exp (3 * max 0 B_m) * (D : ℝ) ^ (-σ) * (Real.log z) ^ (3 : ℝ) := by
          rw [hexp_eval]; ring

end SmoothRankin

section PatternBonferroni

private lemma alt_sum_choose (m k : ℕ) (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (r + 1) : ℝ) =
        ((m - 1).choose r : ℝ) + ((m - 1).choose (r + 1) : ℝ) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Nat.choose_succ_succ]
      push_cast; ring
    rw [hpascal, pow_succ]; ring

private lemma bonferroni_trunc_err {α : Type*} [DecidableEq α] (E : Finset α) (R : ℕ) :
    |(if E = ∅ then (1 : ℝ) else 0) -
      ∑ D ∈ E.powerset.filter (fun D => D.card ≤ R), (-1 : ℝ) ^ D.card| ≤
      ((E.powersetCard (R + 1)).card : ℝ) := by
  by_cases hE : E = ∅
  · subst hE
    have h1 : (∅ : Finset α).powerset.filter (fun D => D.card ≤ R) = {∅} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]
      intro rfl; simp
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h1, Finset.sum_singleton]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hE), zero_sub, abs_neg]
    have hset : E.powerset.filter (fun D => D.card ≤ R) =
        (Finset.range (R + 1)).biUnion (fun j => E.powersetCard j) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hD, hc⟩; exact ⟨D.card, by omega, hD, rfl⟩
      · rintro ⟨j, hj, hD, hc⟩; exact ⟨hD, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (R + 1) : Set ℕ) (fun j => E.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro D h1 h2
      exact hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (R + 1), ∑ D ∈ E.powersetCard j, (-1 : ℝ) ^ D.card) =
        ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (E.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hin : (∑ D ∈ E.powersetCard j, (-1 : ℝ) ^ D.card) =
          ∑ _D ∈ E.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro D hD; rw [(Finset.mem_powersetCard.mp hD).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    have hpos : 1 ≤ E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE)
    rw [hsimp, alt_sum_choose E.card R hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), Finset.card_powersetCard]
    have hle : (E.card - 1).choose R ≤ E.card.choose (R + 1) := by
      have hm_eq : E.card = (E.card - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Nat.choose_succ_succ]
      omega
    exact_mod_cast hle

private lemma prod_one_sub_eq_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    (∏ x ∈ P, (1 - f x)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * (∏ x ∈ D, f x) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : (∑ D ∈ s.powerset, (-1 : ℝ) ^ (insert a D).card * ∏ x ∈ insert a D, f x) =
            -f a * ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∏ x ∈ D, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
          rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD, pow_succ]; ring
        rw [himg]; ring
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha1 : a ∉ D₁ := fun h => ha (Finset.mem_powerset.mp hD₁ h)
        have ha2 : a ∉ D₂ := fun h => ha (Finset.mem_powerset.mp hD₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro D hD1 hD2
      rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

private lemma incl_excl_all_hit {α : Type*} [DecidableEq α] (J : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (if ∀ j ∈ J, P j then (1 : ℝ) else 0) =
      ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * (if ∀ j ∈ K, ¬ P j then (1 : ℝ) else 0) := by
  have h1 : (if ∀ j ∈ J, P j then (1 : ℝ) else 0) =
      ∏ j ∈ J, (1 - if ¬ P j then (1 : ℝ) else 0) := by
    by_cases hall : ∀ j ∈ J, P j
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      symm
      apply Finset.prod_eq_one
      intro j hj
      simp [hall j hj]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push_neg at hall
      obtain ⟨j₀, hj₀, hnot⟩ := hall
      symm
      exact Finset.prod_eq_zero hj₀ (by simp [hnot])
  rw [h1, prod_one_sub_eq_powerset]
  apply Finset.sum_congr rfl
  intro K _
  congr 1
  by_cases hK : ∀ j ∈ K, ¬ P j
  · rw [ite_eq_left_iff.mpr (fun h => absurd hK h)]
    apply Finset.prod_eq_one
    intro j hj; simp [hK j hj]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hK)]
    push_neg at hK
    obtain ⟨j₀, hj₀, hP⟩ := hK
    exact Finset.prod_eq_zero hj₀ (by simp [hP])

private lemma pat_iff_hit_not_hit (B m : ℕ) (hm : 1 ≤ m) (hit : ℕ → Prop) [DecidablePred hit]
    (J : Finset ℕ) (hJ : J ∈ (Finset.range B).powersetCard m) :
    have hJne : J.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hJ).2]; omega)
    let jmax := J.max' hJne
    let S := (Finset.range B).filter hit
    (S.filter (fun j => (S.filter (· < j)).card < m) = J) ↔
      (∀ j ∈ J, hit j) ∧ (∀ j ∈ (Finset.range (jmax + 1)) \ J, ¬ hit j) := by
  intro hJne jmax S
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  have hjmax_mem : jmax ∈ J := Finset.max'_mem J hJne
  have hjmax_lt : jmax < B := Finset.mem_range.mp (hJsub hjmax_mem)
  constructor
  · intro heq
    have hJS : J ⊆ S := by
      rw [← heq]; exact Finset.filter_subset _ _
    refine ⟨fun j hj => (Finset.mem_filter.mp (hJS hj)).2, ?_⟩
    intro j hj hhit
    rcases Finset.mem_sdiff.mp hj with ⟨hj_rng, hj_notJ⟩
    have hj_le : j ≤ jmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_rng)
    have hj_lt : j < jmax := lt_of_le_of_ne hj_le (fun h => hj_notJ (h ▸ hjmax_mem))
    have hj_in_S : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhit⟩
    have hjmax_in : jmax ∈ S.filter (fun x => (S.filter (· < x)).card < m) := heq.symm ▸ hjmax_mem
    have hcard_lt : (S.filter (· < jmax)).card < m := (Finset.mem_filter.mp hjmax_in).2
    have hsub_lt : S.filter (· < j) ⊆ S.filter (· < jmax) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxj⟩
      exact Finset.mem_filter.mpr ⟨hxS, hxj.trans hj_lt⟩
    have hj_in_J : j ∈ J := by
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨hj_in_S, (Finset.card_le_card hsub_lt).trans_lt hcard_lt⟩
    exact hj_notJ hj_in_J
  · rintro ⟨hJhit, hnot⟩
    have hJS : J ⊆ S := fun j hj => Finset.mem_filter.mpr ⟨hJsub hj, hJhit j hj⟩
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjS, hlt⟩
      by_contra hj_notJ
      have hjB : j < B := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
      have hj_gt : jmax < j := by
        by_contra hle
        have hj_rng : j ∈ Finset.range (jmax + 1) := Finset.mem_range.mpr (by omega)
        exact hnot j (Finset.mem_sdiff.mpr ⟨hj_rng, hj_notJ⟩) (Finset.mem_filter.mp hjS).2
      have hJ_sub_lt : J ⊆ S.filter (· < j) := by
        intro x hx
        have hx_le : x ≤ jmax := Finset.le_max' J x hx
        exact Finset.mem_filter.mpr ⟨hJS hx, lt_of_le_of_lt hx_le hj_gt⟩
      have hge : m ≤ (S.filter (· < j)).card := by
        rw [← hJcard]; exact Finset.card_le_card hJ_sub_lt
      omega
    · intro hjJ
      refine ⟨hJS hjJ, ?_⟩
      have hsub : S.filter (· < j) ⊆ J.erase j := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxj⟩
        have hx_le : x ≤ jmax := hxj.le.trans (Finset.le_max' J j hjJ)
        have hxJ : x ∈ J := by
          by_contra hxnotJ
          exact hnot x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hxnotJ⟩)
            (Finset.mem_filter.mp hxS).2
        exact Finset.mem_erase.mpr ⟨hxj.ne, hxJ⟩
      have hcard_er : (J.erase j).card = m - 1 := by
        rw [Finset.card_erase_of_mem hjJ, hJcard]
      have := Finset.card_le_card hsub
      omega

private lemma elem_symm_le_pow_div_fact {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℝ) (hf : ∀ x ∈ P, 0 ≤ f x) (m : ℕ) :
    (∑ D ∈ P.powersetCard m, ∏ x ∈ D, f x) ≤ (∑ x ∈ P, f x) ^ m / (m.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hE : (∅ : Finset α).powersetCard (k + 1) = ∅ := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩; simp at hc
      rw [hE, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k), zero_div]
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    cases m with
    | zero => simp
    | succ k =>
      have hsplit : (insert a s).powersetCard (k + 1) =
          s.powersetCard (k + 1) ∪ (s.powersetCard k).image (insert a) := by
        ext D
        simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases haD : a ∈ D
          · right
            refine ⟨D.erase a, ⟨?_, ?_⟩, Finset.insert_erase haD⟩
            · intro x hx
              exact (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx))).resolve_left
                (Finset.ne_of_mem_erase hx)
            · rw [Finset.card_erase_of_mem haD, hcard]; omega
          · left
            refine ⟨?_, hcard⟩
            intro x hx
            exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => haD (h ▸ hx))
        · rintro (⟨hsub, hcard⟩ | ⟨E, ⟨hsub, hcard⟩, rfl⟩)
          · exact ⟨hsub.trans (Finset.subset_insert a s), hcard⟩
          · have haE : a ∉ E := fun h => ha (hsub h)
            exact ⟨Finset.insert_subset_insert a hsub, by rw [Finset.card_insert_of_notMem haE, hcard]⟩
      have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro D hD1 hD2
        rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hD1).1 (Finset.mem_insert_self a E))
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · have himg : (∑ E ∈ s.powersetCard k, ∏ x ∈ insert a E, f x) =
            f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro E hE
          rw [Finset.prod_insert (fun h => ha ((Finset.mem_powersetCard.mp hE).1 h))]
        rw [himg, Finset.sum_insert ha]
        set S := ∑ x ∈ s, f x
        have hS_nn : 0 ≤ S := Finset.sum_nonneg hfs
        have hih1 := ih hfs (k + 1)
        have hih2 := ih hfs k
        have hbinom : S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k ≤ (f a + S) ^ (k + 1) := by
          rw [add_comm (f a) S, add_pow]
          have hpair2 : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hpair2
            (f := fun m => S ^ m * f a ^ (k + 1 - m) * ((k + 1).choose m : ℝ))
            (fun i _ _ => by positivity)
          rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle2
          have hch1 : (k + 1).choose k = k + 1 := by
            rw [Nat.choose_symm_add]; simp
          have hch2 : (k + 1).choose (k + 1) = 1 := Nat.choose_self (k + 1)
          have hsub1 : k + 1 - k = 1 := by omega
          have hsub2 : k + 1 - (k + 1) = 0 := by omega
          rw [hch1, hch2, hsub1, hsub2] at hle2
          simp only [pow_one, pow_zero, Nat.cast_one, Nat.cast_add, mul_one] at hle2
          have hrw : S ^ k * f a * ((k : ℝ) + 1) + S ^ (k + 1) =
              S ^ (k + 1) + ((k : ℝ) + 1) * f a * S ^ k := by ring
          linarith only [hle2, hrw]
        have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos k
        calc
          (∑ D ∈ s.powersetCard (k + 1), ∏ x ∈ D, f x) +
              f a * ∑ E ∈ s.powersetCard k, ∏ x ∈ E, f x
              ≤ S ^ (k + 1) / ((k + 1).factorial : ℝ) + f a * (S ^ k / (k.factorial : ℝ)) := by
                linarith [mul_le_mul_of_nonneg_left hih2 hfa]
          _ = (S ^ (k + 1) + (k + 1 : ℝ) * f a * S ^ k) / ((k + 1).factorial : ℝ) := by
                rw [hfac]
                field_simp [hkfac_pos.ne', (show (k + 1 : ℝ) ≠ 0 by positivity)]
          _ ≤ (f a + S) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right hbinom hfac_pos.le
      · intro E₁ hE₁ E₂ hE₂ heq
        have ha1 : a ∉ E₁ := fun h => ha ((Finset.mem_powersetCard.mp hE₁).1 h)
        have ha2 : a ∉ E₂ := fun h => ha ((Finset.mem_powersetCard.mp hE₂).1 h)
        have := congrArg (fun t => t.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this

private lemma divisors_card_le_two_sqrt (q : ℕ) (hq : 1 ≤ q) :
    (q.divisors.card : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  set s := Nat.sqrt q
  have hsub : q.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun d => q / d) := by
    intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdq, hq0⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
    by_cases hle : d ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q / d, ?_, Nat.div_div_self hdq hq0⟩)
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd_pos
      have hqd_le : q / d ≤ s := by
        by_contra hgt
        have h1 : (s + 1) * (s + 1) ≤ d * (q / d) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : d * (q / d) = q := Nat.mul_div_cancel' hdq
        have h3 : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
        omega
      exact Finset.mem_Icc.mpr ⟨hqd_pos, hqd_le⟩
  have hc : q.divisors.card ≤ 2 * s := by
    calc
      q.divisors.card ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun d => q / d)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun d => q / d)).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card :=
        Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * s := by rw [Nat.card_Icc]; omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg s) (Nat.cast_nonneg q)]
    have h1 : s * s ≤ q := Nat.sqrt_le q
    have h2 : (s : ℝ) * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    linarith [sq (s : ℝ)]
  have hcR : (q.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hc
  linarith

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hnm]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Nat.cast_add, Nat.cast_one] at h1
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h1, h2]
    linarith only [ih, hstep]

private lemma sum_inv_sq_tail_le (T M : ℕ) (hT : 1 ≤ T) :
    (∑ c ∈ Finset.Ioc T M, (1 : ℝ) / (c : ℝ) ^ 2) ≤ 2 / (T : ℝ) := by
  by_cases hTM : M ≤ T
  · have hE : Finset.Ioc T M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    positivity
  · have hlt : T < M := by omega
    have hterm : ∀ c ∈ Finset.Ioc T M,
        (1 : ℝ) / (c : ℝ) ^ 2 ≤ 1 / ((c - 1 : ℕ) : ℝ) - 1 / (c : ℝ) := by
      intro c hc
      have hcT : T < c := (Finset.mem_Ioc.mp hc).1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hc1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - 1)
      have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      have hEq : 1 / ((c - 1 : ℕ) : ℝ) - 1 / (c : ℝ) = 1 / (((c - 1 : ℕ) : ℝ) * (c : ℝ)) := by
        field_simp [hc_pos.ne', hc1_pos.ne']; linarith
      rw [hEq]
      apply one_div_le_one_div_of_le (by positivity)
      rw [hcast]; nlinarith
    have htele : (∑ c ∈ Finset.Ioc T M, (1 / ((c - 1 : ℕ) : ℝ) - 1 / (c : ℝ))) =
        1 / (T : ℝ) - 1 / (M : ℝ) := by
      clear hTM hterm
      induction M, hlt using Nat.le_induction with
      | base =>
        have h1 : Finset.Ioc T (T + 1) = {T + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [h1, Finset.sum_singleton, Nat.add_sub_cancel]
      | succ k hk ih =>
        have hI : Finset.Ioc T (k + 1) = insert (k + 1) (Finset.Ioc T k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Ioc T k := by simp only [Finset.mem_Ioc]; omega
        rw [hI, Finset.sum_insert hnm, ih, Nat.add_sub_cancel]; ring
    have hle1 : (∑ c ∈ Finset.Ioc T M, (1 : ℝ) / (c : ℝ) ^ 2) ≤ 1 / (T : ℝ) - 1 / (M : ℝ) := by
      rw [← htele]; exact Finset.sum_le_sum hterm
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith [show 1 / (T : ℝ) ≤ 2 / (T : ℝ) by
      exact div_le_div_of_nonneg_right (by norm_num) hT_pos.le]

private lemma sum_inv_rpow32_le (N : ℕ) :
    (∑ c ∈ Finset.Icc 1 N, (1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2)) ≤ 3 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : 1 ∉ Finset.Icc 2 N := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnm]
    simp only [Nat.cast_one, Real.one_rpow, div_one]
    have hterm : ∀ c ∈ Finset.Icc 2 N,
        (1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2) ≤
          2 * (1 / Real.sqrt ((c - 1 : ℕ) : ℝ) - 1 / Real.sqrt (c : ℝ)) := by
      intro c hc
      have hc2 : 2 ≤ c := (Finset.mem_Icc.mp hc).1
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hc1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - 1)
      have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      have hsq_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
      have hsq1_pos : 0 < Real.sqrt ((c - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hc1_pos
      have hsq_le : Real.sqrt ((c - 1 : ℕ) : ℝ) ≤ Real.sqrt (c : ℝ) :=
        Real.sqrt_le_sqrt (by rw [hcast]; linarith)
      have hdiff_id : (Real.sqrt (c : ℝ) - Real.sqrt ((c - 1 : ℕ) : ℝ)) *
          (Real.sqrt (c : ℝ) + Real.sqrt ((c - 1 : ℕ) : ℝ)) = 1 := by
        calc
          _ = Real.sqrt (c : ℝ) ^ 2 - Real.sqrt ((c - 1 : ℕ) : ℝ) ^ 2 := by ring
          _ = (c : ℝ) - ((c - 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt hc1_pos.le]
          _ = 1 := by rw [hcast]; ring
      have hrpow_eq : (c : ℝ) ^ ((3 : ℝ) / 2) = (c : ℝ) * Real.sqrt (c : ℝ) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hc_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hrpow_eq]
      have h1 : 1 / Real.sqrt ((c - 1 : ℕ) : ℝ) - 1 / Real.sqrt (c : ℝ) =
          1 / (Real.sqrt ((c - 1 : ℕ) : ℝ) * Real.sqrt (c : ℝ) *
            (Real.sqrt (c : ℝ) + Real.sqrt ((c - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (c : ℝ) + Real.sqrt ((c - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsq_pos.ne', hsq1_pos.ne', hsum_pos.ne']
        linarith
      rw [h1]
      have hden : Real.sqrt ((c - 1 : ℕ) : ℝ) * Real.sqrt (c : ℝ) *
          (Real.sqrt (c : ℝ) + Real.sqrt ((c - 1 : ℕ) : ℝ)) ≤ 2 * (c : ℝ) * Real.sqrt (c : ℝ) := by
        have hprod : Real.sqrt ((c - 1 : ℕ) : ℝ) * Real.sqrt (c : ℝ) ≤ (c : ℝ) := by
          calc
            Real.sqrt ((c - 1 : ℕ) : ℝ) * Real.sqrt (c : ℝ)
                ≤ Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) :=
                  mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
            _ = (c : ℝ) := Real.mul_self_sqrt hc_pos.le
        have hsum : Real.sqrt (c : ℝ) + Real.sqrt ((c - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (c : ℝ) := by
          linarith
        nlinarith [mul_le_mul hprod hsum (by positivity) (by positivity)]
      have hinv := one_div_le_one_div_of_le (by positivity) hden
      linarith [show 1 / ((c : ℝ) * Real.sqrt (c : ℝ)) = 2 * (1 / (2 * (c : ℝ) * Real.sqrt (c : ℝ))) by ring]
    have htele : (∑ c ∈ Finset.Icc 2 N,
        (1 / Real.sqrt ((c - 1 : ℕ) : ℝ) - 1 / Real.sqrt (c : ℝ))) ≤ 1 := by
      by_cases hN2 : N < 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
      · have hsum_eq : ∀ M : ℕ, 1 ≤ M →
            (∑ c ∈ Finset.Icc 2 (M + 1),
              (1 / Real.sqrt ((c - 1 : ℕ) : ℝ) - 1 / Real.sqrt (c : ℝ))) =
            1 - 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base =>
            have h2 : Finset.Icc 2 2 = {2} := by decide
            rw [h2, Finset.sum_singleton]; norm_num
          | succ r hr ihr =>
            have hIr : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm' : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp only [Finset.mem_Icc]; omega
            rw [hIr, Finset.sum_insert hnm', ihr, show r + 2 - 1 = r + 1 by omega]; ring
        rw [show N = (N - 1) + 1 by omega, hsum_eq (N - 1) (by omega)]
        have : (0 : ℝ) ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hmul : (∑ c ∈ Finset.Icc 2 N,
        2 * (1 / Real.sqrt ((c - 1 : ℕ) : ℝ) - 1 / Real.sqrt (c : ℝ))) ≤ 2 := by
      rw [← Finset.mul_sum]; linarith
    have hsum := (Finset.sum_le_sum hterm).trans hmul
    linarith

end PatternBonferroni

section FinalAssembly

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

private lemma log_le_inv_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have hr_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hr_pos
  rw [Real.log_rpow hx] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  exact (le_div_iff₀ hα).mpr (by linarith)

private lemma pow_div_fact_le_exp_four (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ n * Real.exp (4 * x) := by
  have h1 : (4 * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (4 * x) :=
    Real.pow_div_factorial_le_exp (4 * x) (by linarith) n
  have h2 : (4 * x) ^ n / (n.factorial : ℝ) = (4 : ℝ) ^ n * (x ^ n / (n.factorial : ℝ)) := by
    rw [mul_pow]; ring
  rw [h2] at h1
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h3 : x ^ n / (n.factorial : ℝ) ≤ Real.exp (4 * x) / (4 : ℝ) ^ n :=
    (le_div_iff₀ h4pos).mpr (by linarith)
  have h4 : (1 / 4 : ℝ) ^ n * Real.exp (4 * x) = Real.exp (4 * x) / (4 : ℝ) ^ n := by
    rw [one_div, inv_pow]; ring
  linarith

private lemma sum_tau_div_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) / (q : ℝ)) ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
  have hdiv_eq : ∀ q ∈ Finset.Icc 1 N,
      (q.divisors.card : ℝ) / (q : ℝ) =
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ q), (1 : ℝ) / (q : ℝ) := by
    intro q hq
    have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hq_le : q ≤ N := (Finset.mem_Icc.mp hq).2
    have hfilt : (Finset.Icc 1 N).filter (fun d => d ∣ q) = q.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdq⟩; exact ⟨hdq, hq_pos.ne'⟩
      · rintro ⟨hdq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq_pos, (Nat.le_of_dvd hq_pos hdq).trans hq_le⟩, hdq⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]; ring
  have hswap :
      (∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) / (q : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) := by
    calc
      (∑ q ∈ Finset.Icc 1 N, (q.divisors.card : ℝ) / (q : ℝ))
          = ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
              if d ∣ q then (1 : ℝ) / (q : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [hdiv_eq q hq, Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
              if d ∣ q then (1 : ℝ) / (q : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ) := by
            apply Finset.sum_congr rfl; intro d _; rw [← Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ d ∈ Finset.Icc 1 N,
      (∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)) ≤
        ((1 : ℝ) / (d : ℝ)) * (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ)) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hreidx :
        (∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)) =
        ∑ b ∈ Finset.Icc 1 (N / d), (1 : ℝ) / ((d * b : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun q _ => q / d) ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hIcc, hdq⟩
        rcases Finset.mem_Icc.mp hIcc with ⟨hq1, hqN⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd_pos,
          Nat.div_le_div_right hqN⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hd1 := (Finset.mem_filter.mp hq₁).2
        have hd2 := (Finset.mem_filter.mp hq₂).2
        calc
          q₁ = d * (q₁ / d) := (Nat.mul_div_cancel' hd1).symm
          _ = d * (q₂ / d) := by rw [heq]
          _ = q₂ := Nat.mul_div_cancel' hd2
      · intro b hb
        rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
        refine ⟨d * b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
          (Nat.le_div_iff_mul_le hd_pos).mp hbN |>.trans' (by rw [mul_comm])⟩, ⟨b, rfl⟩⟩,
          Nat.mul_div_cancel_left b hd_pos⟩
      · intro q hq
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2]
    rw [hreidx]
    have hfac : (∑ b ∈ Finset.Icc 1 (N / d), (1 : ℝ) / ((d * b : ℕ) : ℝ)) =
        ((1 : ℝ) / (d : ℝ)) * (∑ b ∈ Finset.Icc 1 (N / d), (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      push_cast; ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) (fun _ _ _ => by positivity)
  have hle1 : (∑ d ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by
    calc
      (∑ d ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (q : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 N, ((1 : ℝ) / (d : ℝ)) * (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ)) :=
            Finset.sum_le_sum hinner
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul, sq]
  have hsum_le := sum_inv_Icc_le N hN
  have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

private lemma count_cong_mul_le (H M e : ℕ) (hH : 1 ≤ H) (hM : 1 ≤ M) (he : 1 ≤ e)
    (heM : e.Coprime M) :
    (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u)).card : ℝ) ≤
      (H : ℝ) / ((M : ℝ) * (e : ℝ)) + 1 := by
  have : NeZero M := ⟨by omega⟩
  have hunit : IsUnit ((e : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr heM
  set a_z : ZMod M := ((e : ℕ) : ZMod M)⁻¹ * (H : ZMod M)
  set a : ℕ := a_z.val
  have ha_eq : ((e * a : ℕ) : ZMod M) = (H : ZMod M) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp only [a_z]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
  have hcong : ∀ v : ℕ, (e * v) % M = H % M ↔ v % M = a % M := by
    intro v
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    constructor
    · intro hz
      have hz' : ((e : ℕ) : ZMod M) * (v : ZMod M) = (H : ZMod M) := by simpa [Nat.cast_mul] using hz
      have := congrArg (fun x => ((e : ℕ) : ZMod M)⁻¹ * x) hz'
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul] at this
      simpa [a, a_z, ZMod.natCast_zmod_val] using this
    · intro hv
      have hz : ((e * v : ℕ) : ZMod M) = ((e * a : ℕ) : ZMod M) := by push_cast; rw [hv]
      exact hz.trans ha_eq
  have hcard_le : ((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u)).card ≤
      H / (M * e) + 1 := by
    rw [← Finset.card_range (H / (M * e) + 1)]
    refine Finset.card_le_card_of_injOn (fun u => (u / e) / M) ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨hIoo, _, _⟩
      have huH : u < H := (Finset.mem_Ioo.mp hIoo).2
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      rw [Nat.div_div_eq_div_mul, mul_comm e M]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right huH.le)
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu₁) with ⟨_, hm1, he1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu₂) with ⟨_, hm2, he2⟩
      obtain ⟨v₁, rfl⟩ := he1
      obtain ⟨v₂, rfl⟩ := he2
      have hdv1 : e * v₁ / e = v₁ := Nat.mul_div_cancel_left v₁ (by omega)
      have hdv2 : e * v₂ / e = v₂ := Nat.mul_div_cancel_left v₂ (by omega)
      dsimp only at heq
      rw [hdv1, hdv2] at heq
      have hmod1 : v₁ % M = a % M := (hcong v₁).mp hm1
      have hmod2 : v₂ % M = a % M := (hcong v₂).mp hm2
      have hv_eq : v₁ = v₂ := by
        rw [← Nat.div_add_mod v₁ M, ← Nat.div_add_mod v₂ M, heq, hmod1, hmod2]
      rw [hv_eq]
  have hdiv_le : ((H / (M * e) : ℕ) : ℝ) ≤ (H : ℝ) / ((M : ℝ) * (e : ℝ)) := by
    have hMe_pos : (0 : ℝ) < (M : ℝ) * (e : ℝ) := by positivity
    rw [le_div_iff₀ hMe_pos]
    have hmul : (H / (M * e)) * (M * e) ≤ H := Nat.div_mul_le_self H (M * e)
    exact_mod_cast hmul
  have hcast : (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u)).card : ℝ) ≤
      ((H / (M * e) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
  linarith

private lemma empty_of_not_coprime_prime_not_dvd (H M : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, p.Prime ∧ ¬ p ∣ H)
    (hncop : ¬ (∏ p ∈ D, p).Coprime M) :
    (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro u _ hcond
  rcases hcond with ⟨hmod, hdvd⟩
  have hex : ∃ p ∈ D, p ∣ M := by
    by_contra hall
    push Not at hall
    apply hncop
    exact Nat.Coprime.prod_left (fun p hp => (hD p hp).1.coprime_iff_not_dvd.mpr (hall p hp))
  obtain ⟨p, hpD, hpM⟩ := hex
  have hpu : p ∣ u := (Finset.dvd_prod_of_mem _ hpD).trans hdvd
  have hmod_p : u % p = H % p := by
    calc
      u % p = (u % M) % p := (Nat.mod_mod_of_dvd u hpM).symm
      _ = (H % M) % p := by rw [hmod]
      _ = H % p := Nat.mod_mod_of_dvd H hpM
  have hpH : p ∣ H := Nat.dvd_of_mod_eq_zero (by rw [← hmod_p, Nat.mod_eq_zero_of_dvd hpu])
  exact (hD p hpD).2 hpH

private lemma prod_primes_squarefree (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    Squarefree (∏ p ∈ D, p) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hD a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hD p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hpP := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih hsP⟩

private lemma prod_primes_dvd_of_forall_dvd (D : Finset ℕ) (u : ℕ)
    (hD : ∀ p ∈ D, p.Prime) (hdvd : ∀ p ∈ D, p ∣ u) :
    (∏ p ∈ D, p) ∣ u := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hD a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hD p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hpP := hsP p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP hpP).mpr hne
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hsP (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

open scoped Classical in
private lemma fixed_M_avoid_bound (C₀ : ℝ) (hC₀_nn : 0 ≤ C₀)
    (hap : ∀ (M E a X : ℕ), 1 ≤ M → 1 ≤ E →
      |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % M = a % M ∧ n.Coprime E),
        (ArithmeticFunction.moebius n : ℝ)| ≤
        C₀ * (2 * (M : ℝ) * (E : ℝ)) ^ ((1 : ℝ) / 1000) *
          ((X : ℝ) + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000))
    (H M R Tc : ℕ) (hH : 4 ≤ H) (hM : 1 ≤ M) (hTc : 1 ≤ Tc) (hTc_sq : Tc ^ 2 ≤ H)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ H)
    (Pmax : ℝ) (hPmax_ge : 2 ≤ Pmax) (hQ_le : ∀ p ∈ Q, (p : ℝ) ≤ Pmax)
    (hMP_le : (M : ℝ) * Pmax ^ (R + 1) ≤ (H : ℝ))
    (hcardQ_le : ((Q.powerset.filter (fun D => D.card ≤ R)).card : ℝ) ≤ Pmax ^ (R + 1))
    (isLiouville : Bool) :
    |∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q, ¬ p ∣ u),
      (if isLiouville then (ArithmeticFunction.liouville u : ℝ)
       else (ArithmeticFunction.moebius u : ℝ))| ≤
      (2 * (H : ℝ) / (M : ℝ)) *
        ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
      Pmax ^ (R + 1) *
        (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
          (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
          2 * (H : ℝ) / (Tc : ℝ)) := by
  set U := (Finset.Ioo 0 H).filter (fun u => u % M = H % M)
  set g : ℕ → ℝ := fun u =>
    if isLiouville then (ArithmeticFunction.liouville u : ℝ)
    else (ArithmeticFunction.moebius u : ℝ)
  have hg_le : ∀ u : ℕ, |g u| ≤ 1 := by
    intro u
    dsimp only [g]
    cases isLiouville
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsf : Squarefree u
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
    · simp only [↓reduceIte]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · simp [ArithmeticFunction.liouville_apply, hu0]
  have hrewrite :
      (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q, ¬ p ∣ u), g u) =
      ∑ u ∈ U, (if Q.filter (fun p => p ∣ u) = ∅ then (1 : ℝ) else 0) * g u := by
    have hfilt : (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q, ¬ p ∣ u) =
        U.filter (fun u => Q.filter (fun p => p ∣ u) = ∅) := by
      ext u
      simp only [U, Finset.mem_filter, Finset.filter_eq_empty_iff]
      tauto
    rw [hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> ring
  rw [hrewrite]
  set mainSum : ℝ := ∑ u ∈ U,
    (∑ D ∈ (Q.filter (fun p => p ∣ u)).powerset.filter (fun D => D.card ≤ R), (-1 : ℝ) ^ D.card) * g u
  set errSum : ℝ := ∑ u ∈ U,
    ((if Q.filter (fun p => p ∣ u) = ∅ then (1 : ℝ) else 0) -
      ∑ D ∈ (Q.filter (fun p => p ∣ u)).powerset.filter (fun D => D.card ≤ R), (-1 : ℝ) ^ D.card) * g u
  have hsplit : (∑ u ∈ U, (if Q.filter (fun p => p ∣ u) = ∅ then (1 : ℝ) else 0) * g u) =
      errSum + mainSum := by
    simp only [errSum, mainSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hsplit]
  have htri : |errSum + mainSum| ≤ |errSum| + |mainSum| := abs_add_le errSum mainSum
  -- Bound 1: |errSum|
  have herr_le : |errSum| ≤ (2 * (H : ℝ) / (M : ℝ)) *
      ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
    have h1 : |errSum| ≤ ∑ u ∈ U, (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ) := by
      calc
        |errSum| ≤ ∑ u ∈ U, |((if Q.filter (fun p => p ∣ u) = ∅ then (1 : ℝ) else 0) -
            ∑ D ∈ (Q.filter (fun p => p ∣ u)).powerset.filter (fun D => D.card ≤ R),
              (-1 : ℝ) ^ D.card) * g u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ U, (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ) := by
            apply Finset.sum_le_sum
            intro u _
            rw [abs_mul]
            have hbon := bonferroni_trunc_err (Q.filter (fun p => p ∣ u)) R
            have hgu := hg_le u
            have hnn : 0 ≤ (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ) :=
              Nat.cast_nonneg _
            nlinarith [abs_nonneg (g u)]
    have hswap_err :
        (∑ u ∈ U, (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ)) =
        ∑ D ∈ Q.powersetCard (R + 1),
          (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u)).card : ℝ) := by
      have hcard_eq : ∀ u ∈ U,
          (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ) =
          ∑ D ∈ Q.powersetCard (R + 1), if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0 := by
        intro u _
        have hsub_eq : (Q.filter (fun p => p ∣ u)).powersetCard (R + 1) =
            (Q.powersetCard (R + 1)).filter (fun D => (∏ p ∈ D, p) ∣ u) := by
          ext D
          simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
          constructor
          · rintro ⟨hsub, hcard⟩
            have hDQ : ∀ p ∈ D, p ∈ Q := fun p hp => (hsub hp).1
            have hDp : ∀ p ∈ D, p ∣ u := fun p hp => (hsub hp).2
            refine ⟨⟨hDQ, hcard⟩, prod_primes_dvd_of_forall_dvd D u
              (fun p hp => (hQ p (hDQ p hp)).1) hDp⟩
          · rintro ⟨⟨hDQ, hcard⟩, hdvd⟩
            refine ⟨fun p hp => ⟨hDQ hp, (Finset.dvd_prod_of_mem _ hp).trans hdvd⟩, hcard⟩
        rw [hsub_eq]
        symm
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        (∑ u ∈ U, (((Q.filter (fun p => p ∣ u)).powersetCard (R + 1)).card : ℝ))
            = ∑ u ∈ U, ∑ D ∈ Q.powersetCard (R + 1), if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl hcard_eq
        _ = ∑ D ∈ Q.powersetCard (R + 1), ∑ u ∈ U, if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ D ∈ Q.powersetCard (R + 1),
              (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u)).card : ℝ) := by
              apply Finset.sum_congr rfl
              intro D _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2
              ext u; simp only [U, Finset.mem_filter]; tauto
    have hterm_err : ∀ D ∈ Q.powersetCard (R + 1),
        (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u)).card : ℝ) ≤
          (2 * (H : ℝ) / (M : ℝ)) * (∏ p ∈ D, (1 : ℝ) / (p : ℝ)) := by
      intro D hD
      rcases Finset.mem_powersetCard.mp hD with ⟨hDQ, hDcard⟩
      set e := ∏ p ∈ D, p
      have he_pos : 1 ≤ e := Finset.prod_pos (fun p hp => (hQ p (hDQ hp)).1.pos)
      have he_le : (e : ℝ) ≤ Pmax ^ (R + 1) := by
        calc
          (e : ℝ) = ∏ p ∈ D, (p : ℝ) := by simp [e]
          _ ≤ ∏ _p ∈ D, Pmax := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                (fun p hp => hQ_le p (hDQ hp))
          _ = Pmax ^ (R + 1) := by rw [Finset.prod_const, hDcard]
      have hprod_inv : ∏ p ∈ D, (1 : ℝ) / (p : ℝ) = 1 / (e : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
      rw [hprod_inv]
      by_cases hcop : e.Coprime M
      · have hcnt := count_cong_mul_le H M e (by omega) hM he_pos hcop
        have hMe_le : (M : ℝ) * (e : ℝ) ≤ (H : ℝ) :=
          (mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg M)).trans hMP_le
        have hMe_pos : (0 : ℝ) < (M : ℝ) * (e : ℝ) := by positivity
        have hone_le : (1 : ℝ) ≤ (H : ℝ) / ((M : ℝ) * (e : ℝ)) := (one_le_div hMe_pos).mpr hMe_le
        have hEq : (2 * (H : ℝ) / (M : ℝ)) * (1 / (e : ℝ)) = 2 * ((H : ℝ) / ((M : ℝ) * (e : ℝ))) := by
          ring
        linarith
      · have hemp := empty_of_not_coprime_prime_not_dvd H M D (fun p hp => hQ p (hDQ hp)) hcop
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    calc
      |errSum| ≤ ∑ D ∈ Q.powersetCard (R + 1),
          (((Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u)).card : ℝ) := by
            rw [← hswap_err]; exact h1
      _ ≤ ∑ D ∈ Q.powersetCard (R + 1),
            (2 * (H : ℝ) / (M : ℝ)) * (∏ p ∈ D, (1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm_err
      _ = (2 * (H : ℝ) / (M : ℝ)) * ∑ D ∈ Q.powersetCard (R + 1), ∏ p ∈ D, (1 : ℝ) / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (H : ℝ) / (M : ℝ)) *
            ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (elem_symm_le_pow_div_fact Q (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (R + 1))
              (by positivity)
  -- Bound 2: |mainSum|
  have hmain_swap :
      mainSum = ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
        (-1 : ℝ) ^ D.card *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u), g u := by
    have hinner : ∀ u ∈ U,
        (∑ D ∈ (Q.filter (fun p => p ∣ u)).powerset.filter (fun D => D.card ≤ R),
          (-1 : ℝ) ^ D.card) * g u =
        ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
          if (∏ p ∈ D, p) ∣ u then (-1 : ℝ) ^ D.card * g u else 0 := by
      intro u _
      have hsub_eq : (Q.filter (fun p => p ∣ u)).powerset.filter (fun D => D.card ≤ R) =
          (Q.powerset.filter (fun D => D.card ≤ R)).filter (fun D => (∏ p ∈ D, p) ∣ u) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
        constructor
        · rintro ⟨hsub, hcard⟩
          have hDQ : ∀ p ∈ D, p ∈ Q := fun p hp => (hsub hp).1
          have hDp : ∀ p ∈ D, p ∣ u := fun p hp => (hsub hp).2
          refine ⟨⟨hDQ, hcard⟩, prod_primes_dvd_of_forall_dvd D u
            (fun p hp => (hQ p (hDQ p hp)).1) hDp⟩
        · rintro ⟨⟨hDQ, hcard⟩, hdvd⟩
          refine ⟨fun p hp => ⟨hDQ hp, (Finset.dvd_prod_of_mem _ hp).trans hdvd⟩, hcard⟩
      rw [hsub_eq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro D _
      split_ifs <;> ring
    calc
      mainSum = ∑ u ∈ U, ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
          if (∏ p ∈ D, p) ∣ u then (-1 : ℝ) ^ D.card * g u else 0 := Finset.sum_congr rfl hinner
      _ = ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R), ∑ u ∈ U,
          if (∏ p ∈ D, p) ∣ u then (-1 : ℝ) ^ D.card * g u else 0 := Finset.sum_comm
      _ = ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R), (-1 : ℝ) ^ D.card *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u), g u := by
          apply Finset.sum_congr rfl
          intro D _
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : U.filter (fun u => (∏ p ∈ D, p) ∣ u) =
              (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u) := by
            ext u; simp only [U, Finset.mem_filter]; tauto
          rw [hfilt]
  have hmain_term : ∀ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
      |∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u), g u| ≤
        3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
          (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
          2 * (H : ℝ) / (Tc : ℝ) := by
    intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDP, hDcard⟩
    have hDQ : D ⊆ Q := Finset.mem_powerset.mp hDP
    set e := ∏ p ∈ D, p
    have he_pos : 1 ≤ e := Finset.prod_pos (fun p hp => (hQ p (hDQ hp)).1.pos)
    have he_sf : Squarefree e := prod_primes_squarefree D (fun p hp => (hQ p (hDQ hp)).1)
    have he_le : (e : ℝ) ≤ Pmax ^ (R + 1) := by
      calc
        (e : ℝ) = ∏ p ∈ D, (p : ℝ) := by simp [e]
        _ ≤ ∏ _p ∈ D, Pmax := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
              (fun p hp => hQ_le p (hDQ hp))
        _ = Pmax ^ D.card := Finset.prod_const Pmax
        _ ≤ Pmax ^ (R + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    by_cases hcop : e.Coprime M
    · have hbase_mono : (2 * (M : ℝ) * (e : ℝ)) ^ ((1 : ℝ) / 1000) ≤
          (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) := by
        apply Real.rpow_le_rpow (by positivity)
        · exact mul_le_mul_of_nonneg_left he_le (by positivity)
        · positivity
      cases isLiouville
      · -- Moebius branch: apply fixed_M_e_c_bound with c = 1
        have hfilt1 : (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u) =
            (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ 1 ^ 2 ∣ u) := by
          ext u; simp
        have hsum1 :
            (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u), g u) =
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ 1 ^ 2 ∣ u),
              (ArithmeticFunction.moebius (u / 1 ^ 2) : ℝ) := by
          rw [hfilt1]; apply Finset.sum_congr rfl; intro u _; simp [g]
        rw [hsum1]
        have hb := fixed_M_e_c_bound C₀ hC₀_nn hap H M e 1 (by omega) hM he_pos le_rfl he_sf hcop
        have hH1_le : ((H : ℝ) / (1 : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤
            (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
          apply Real.rpow_le_rpow (by positivity)
          · have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
            linarith
          · positivity
        have h1 : C₀ * (2 * (M : ℝ) * (e : ℝ)) ^ ((1 : ℝ) / 1000) *
            ((H : ℝ) / (1 : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤
            C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
          have hstep1 := mul_le_mul_of_nonneg_left hbase_mono hC₀_nn
          exact mul_le_mul hstep1 hH1_le (by positivity) (by positivity)
        have hnn1 : 0 ≤ C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
            (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by positivity
        have hnn2 : 0 ≤ 2 * (H : ℝ) / (Tc : ℝ) := by positivity
        linarith
      · -- Liouville branch: expand via liouville_eq_sum_sq_moebius, split at Tc
        set S_u := (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u)
        have hexpand : (∑ u ∈ S_u, g u) =
            ∑ c ∈ Finset.Icc 1 H,
              ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ) := by
          have h1 : (∑ u ∈ S_u, g u) =
              ∑ u ∈ S_u, ∑ c ∈ Finset.Icc 1 H,
                if c ^ 2 ∣ u then (ArithmeticFunction.moebius (u / c ^ 2) : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u hu
            have hu_pos : 1 ≤ u := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).1
            have hu_lt : u < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
            simp only [g, ↓reduceIte]
            rw [liouville_eq_sum_sq_moebius u hu_pos, Finset.sum_filter]
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right hu_lt.le) ?_
            intro c hc hnot
            have hc_gt : u < c := by
              have hc1 := (Finset.mem_Icc.mp hc).1
              by_contra hle
              exact hnot (Finset.mem_Icc.mpr ⟨hc1, by omega⟩)
            have hndvd : ¬ c ^ 2 ∣ u := by
              intro hdvd
              have hle := Nat.le_of_dvd (by omega) hdvd
              nlinarith
            simp [hndvd]
          rw [h1, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _; rw [← Finset.sum_filter]
        rw [hexpand]
        have hTc_le_H : Tc ≤ H := by nlinarith
        have hsplit_c : Finset.Icc 1 H = Finset.Icc 1 Tc ∪ Finset.Ioc Tc H := by
          ext c; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj_c : Disjoint (Finset.Icc 1 Tc) (Finset.Ioc Tc H) := by
          rw [Finset.disjoint_left]; intro c h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit_c, Finset.sum_union hdisj_c]
        have htri_c := abs_add_le
          (∑ c ∈ Finset.Icc 1 Tc,
            ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ))
          (∑ c ∈ Finset.Ioc Tc H,
            ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ))
        -- Small c <= Tc
        have hsmall_c :
            |∑ c ∈ Finset.Icc 1 Tc,
              ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
            3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by
          have hterm_c : ∀ c ∈ Finset.Icc 1 Tc,
              |∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
                C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) *
                  ((1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2)) := by
            intro c hc
            have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
            have hcT : c ≤ Tc := (Finset.mem_Icc.mp hc).2
            have hfilt_c : S_u.filter (fun u => c ^ 2 ∣ u) =
                (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ e ∣ u ∧ c ^ 2 ∣ u) := by
              ext u; simp only [S_u, Finset.mem_filter]; tauto
            rw [hfilt_c]
            have hb := fixed_M_e_c_bound C₀ hC₀_nn hap H M e c (by omega) hM he_pos hc1 he_sf hcop
            have hc2_le_H : (c : ℝ) ^ 2 ≤ (H : ℝ) := by
              have : c ^ 2 ≤ H := (Nat.pow_le_pow_left hcT 2).trans hTc_sq
              exact_mod_cast this
            have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
            have hHc2 : (H : ℝ) / (c : ℝ) ^ 2 + 1 ≤ 2 * (H : ℝ) / (c : ℝ) ^ 2 := by
              have h1 : (1 : ℝ) ≤ (H : ℝ) / (c : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hc2_le_H
              have h2 : 2 * (H : ℝ) / (c : ℝ) ^ 2 = 2 * ((H : ℝ) / (c : ℝ) ^ 2) := by ring
              linarith
            have hrpow_c : ((H : ℝ) / (c : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤
                (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) *
                  ((1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2)) := by
              calc
                ((H : ℝ) / (c : ℝ) ^ 2 + 1) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)
                    ≤ (2 * (H : ℝ) / (c : ℝ) ^ 2) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) :=
                      Real.rpow_le_rpow (by positivity) hHc2 (by positivity)
                _ = (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) /
                      ((c : ℝ) ^ 2) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) :=
                      Real.div_rpow (by positivity) (by positivity) _
                _ ≤ (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) /
                      (c : ℝ) ^ ((3 : ℝ) / 2) := by
                      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                      have hsq : ((c : ℝ) ^ 2) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) =
                          (c : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) := by
                        rw [← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul hc_pos.le]; norm_num
                      rw [hsq]
                      have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
                      exact Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)
                _ = (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) *
                      ((1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2)) := by ring
            have hstep1 := mul_le_mul_of_nonneg_left hbase_mono hC₀_nn
            have hstep2 := mul_le_mul hstep1 hrpow_c (by positivity) (by positivity)
            linarith
          calc
            |∑ c ∈ Finset.Icc 1 Tc,
                ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)|
                ≤ ∑ c ∈ Finset.Icc 1 Tc,
                    |∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u),
                      (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c ∈ Finset.Icc 1 Tc,
                    C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                      (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) *
                      ((1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hterm_c
            _ = C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) *
                  ∑ c ∈ Finset.Icc 1 Tc, (1 : ℝ) / (c : ℝ) ^ ((3 : ℝ) / 2) :=
                  (Finset.mul_sum _ _ _).symm
            _ ≤ C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) * 3 :=
                  mul_le_mul_of_nonneg_left (sum_inv_rpow32_le Tc) (by positivity)
            _ = 3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) := by ring
        -- Large c > Tc
        have hlarge_c :
            |∑ c ∈ Finset.Ioc Tc H,
              ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
            2 * (H : ℝ) / (Tc : ℝ) := by
          have hterm_lg : ∀ c ∈ Finset.Ioc Tc H,
              |∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
                (H : ℝ) * ((1 : ℝ) / (c : ℝ) ^ 2) := by
            intro c hc
            have hc_pos : 0 < c := by
              have := (Finset.mem_Ioc.mp hc).1; omega
            have h1 : |∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u),
                (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| ≤
                ((S_u.filter (fun u => c ^ 2 ∣ u)).card : ℝ) := by
              calc
                _ ≤ ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u),
                      |(ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (1 : ℝ) := by
                      apply Finset.sum_le_sum; intro u _
                      by_cases hsf : Squarefree (u / c ^ 2)
                      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
                      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
                _ = ((S_u.filter (fun u => c ^ 2 ∣ u)).card : ℝ) := by simp
            have hcard : (S_u.filter (fun u => c ^ 2 ∣ u)).card ≤ H / c ^ 2 := by
              have hEqIcc : (Finset.Icc 1 (H / c ^ 2)).card = H / c ^ 2 := by simp
              rw [← hEqIcc]
              refine Finset.card_le_card_of_injOn (fun u => u / c ^ 2) ?_ ?_
              · intro u hu
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hc2u⟩
                rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp huS).1 with ⟨hu0, huH⟩
                exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
                  ⟨Nat.div_pos (Nat.le_of_dvd hu0 hc2u) (pow_pos hc_pos 2),
                    Nat.div_le_div_right huH.le⟩)
              · intro u₁ hu₁ u₂ hu₂ heq
                have hc1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
                have hc2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
                dsimp only at heq
                calc
                  u₁ = c ^ 2 * (u₁ / c ^ 2) := (Nat.mul_div_cancel' hc1).symm
                  _ = c ^ 2 * (u₂ / c ^ 2) := by rw [heq]
                  _ = u₂ := Nat.mul_div_cancel' hc2
            have hdiv : ((H / c ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) * ((1 : ℝ) / (c : ℝ) ^ 2) := by
              rw [mul_one_div, le_div_iff₀ (by positivity)]
              have hmul : (H / c ^ 2) * c ^ 2 ≤ H := Nat.div_mul_le_self H (c ^ 2)
              exact_mod_cast hmul
            have hcardR : ((S_u.filter (fun u => c ^ 2 ∣ u)).card : ℝ) ≤ ((H / c ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hcard
            linarith
          calc
            |∑ c ∈ Finset.Ioc Tc H,
                ∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u), (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)|
                ≤ ∑ c ∈ Finset.Ioc Tc H,
                    |∑ u ∈ S_u.filter (fun u => c ^ 2 ∣ u),
                      (ArithmeticFunction.moebius (u / c ^ 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c ∈ Finset.Ioc Tc H, (H : ℝ) * ((1 : ℝ) / (c : ℝ) ^ 2) := Finset.sum_le_sum hterm_lg
            _ = (H : ℝ) * ∑ c ∈ Finset.Ioc Tc H, (1 : ℝ) / (c : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ (H : ℝ) * (2 / (Tc : ℝ)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le Tc H hTc) (Nat.cast_nonneg H)
            _ = 2 * (H : ℝ) / (Tc : ℝ) := by ring
        linarith
    · have hemp := empty_of_not_coprime_prime_not_dvd H M D (fun p hp => hQ p (hDQ hp)) hcop
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  have hmain_le : |mainSum| ≤ Pmax ^ (R + 1) *
      (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
        (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
        2 * (H : ℝ) / (Tc : ℝ)) := by
    rw [hmain_swap]
    calc
      |∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
          (-1 : ℝ) ^ D.card *
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u), g u|
          ≤ ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ R),
              |(-1 : ℝ) ^ D.card *
                ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ (∏ p ∈ D, p) ∣ u), g u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _D ∈ Q.powerset.filter (fun D => D.card ≤ R),
              (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
                (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
                2 * (H : ℝ) / (Tc : ℝ)) := by
            apply Finset.sum_le_sum
            intro D hD
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hmain_term D hD
      _ = ((Q.powerset.filter (fun D => D.card ≤ R)).card : ℝ) *
            (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
              2 * (H : ℝ) / (Tc : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Pmax ^ (R + 1) *
            (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
              2 * (H : ℝ) / (Tc : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardQ_le (by positivity)
  linarith

private lemma pmax_r1_bounds (ε A L : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA0 : 0 < A)
    (hL_ge : 10000 ≤ L) (hL_ge_eps : (200 * (A + 25) / (ε / 16)) ^ (16 : ℕ) ≤ L) :
    let R := Nat.ceil ((A + 20) * Real.log L)
    let Pmax := Real.exp (2 * L ^ ((1 : ℝ) / 2 - ε / 8))
    Pmax ^ (R + 1) ≤ Real.exp (L / 100) ∧ ((R + 1 : ℕ) : ℝ) ≤ Pmax := by
  intro R Pmax
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hR1_le : ((R + 1 : ℕ) : ℝ) ≤ (A + 20) * Real.log L + 2 := by
    have hceil : (R : ℝ) < (A + 20) * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; linarith
  have hlogL_rpow : Real.log L ≤ L ^ (ε / 16) / (ε / 16) :=
    log_le_inv_rpow hL_pos (by linarith)
  have hL_eps_ge1 : (1 : ℝ) ≤ L ^ (ε / 16) := Real.one_le_rpow (by linarith) (by linarith)
  have hinv_ge1 : (1 : ℝ) ≤ 1 / (ε / 16) := (one_le_div (by linarith)).mpr (by linarith)
  have h1 : (A + 20) * Real.log L + 2 ≤ ((A + 25) / (ε / 16)) * L ^ (ε / 16) := by
    have h1a : (A + 20) * Real.log L ≤ ((A + 20) / (ε / 16)) * L ^ (ε / 16) := by
      calc
        (A + 20) * Real.log L ≤ (A + 20) * (L ^ (ε / 16) / (ε / 16)) :=
          mul_le_mul_of_nonneg_left hlogL_rpow (by linarith)
        _ = ((A + 20) / (ε / 16)) * L ^ (ε / 16) := by ring
    have h1b : (2 : ℝ) ≤ (5 / (ε / 16)) * L ^ (ε / 16) := by
      have h5 : (5 : ℝ) ≤ 5 / (ε / 16) := by
        calc
          (5 : ℝ) = 5 * 1 := by ring
          _ ≤ 5 * (1 / (ε / 16)) := mul_le_mul_of_nonneg_left hinv_ge1 (by norm_num)
          _ = 5 / (ε / 16) := by ring
      have h5b : (5 : ℝ) ≤ (5 / (ε / 16)) * L ^ (ε / 16) := by
        calc
          (5 : ℝ) ≤ 5 / (ε / 16) := h5
          _ = (5 / (ε / 16)) * 1 := by ring
          _ ≤ (5 / (ε / 16)) * L ^ (ε / 16) := mul_le_mul_of_nonneg_left hL_eps_ge1 (by positivity)
      linarith
    have hEq : ((A + 20) / (ε / 16)) * L ^ (ε / 16) + (5 / (ε / 16)) * L ^ (ε / 16) =
        ((A + 25) / (ε / 16)) * L ^ (ε / 16) := by ring
    linarith
  have hR1_bound : ((R + 1 : ℕ) : ℝ) ≤ ((A + 25) / (ε / 16)) * L ^ (ε / 16) := hR1_le.trans h1
  have h16 : 200 * ((A + 25) / (ε / 16)) ≤ L ^ ((1 : ℝ) / 16) := by
    have hbase_nn : 0 ≤ 200 * (A + 25) / (ε / 16) := by positivity
    have hpow16 : (200 * (A + 25) / (ε / 16)) ^ (16 : ℝ) ≤ L := by
      simpa [Real.rpow_natCast] using hL_ge_eps
    have hEq : 200 * ((A + 25) / (ε / 16)) = 200 * (A + 25) / (ε / 16) := by ring
    rw [hEq]
    calc
      200 * (A + 25) / (ε / 16) = ((200 * (A + 25) / (ε / 16)) ^ (16 : ℝ)) ^ ((1 : ℝ) / 16) := by
        rw [← Real.rpow_mul hbase_nn]; norm_num
      _ ≤ L ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow (by positivity) hpow16 (by norm_num)
  constructor
  · have hPpow : Pmax ^ (R + 1) = Real.exp (((R + 1 : ℕ) : ℝ) * (2 * L ^ ((1 : ℝ) / 2 - ε / 8))) := by
      simp only [Pmax, ← Real.exp_nat_mul]
    rw [hPpow]
    apply Real.exp_le_exp.mpr
    have h2 : ((R + 1 : ℕ) : ℝ) * (2 * L ^ ((1 : ℝ) / 2 - ε / 8)) ≤
        2 * ((A + 25) / (ε / 16)) * L ^ ((1 : ℝ) / 2 - ε / 16) := by
      calc
        ((R + 1 : ℕ) : ℝ) * (2 * L ^ ((1 : ℝ) / 2 - ε / 8))
            ≤ (((A + 25) / (ε / 16)) * L ^ (ε / 16)) * (2 * L ^ ((1 : ℝ) / 2 - ε / 8)) :=
              mul_le_mul_of_nonneg_right hR1_bound (by positivity)
        _ = 2 * ((A + 25) / (ε / 16)) * (L ^ (ε / 16) * L ^ ((1 : ℝ) / 2 - ε / 8)) := by ring
        _ = 2 * ((A + 25) / (ε / 16)) * L ^ ((1 : ℝ) / 2 - ε / 16) := by
              rw [← Real.rpow_add hL_pos]; congr 2; ring
    have h3 : 2 * ((A + 25) / (ε / 16)) ≤ L ^ ((1 : ℝ) / 2) / 100 := by
      have hmono : L ^ ((1 : ℝ) / 16) ≤ L ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have h4 : L ^ ((1 : ℝ) / 2 - ε / 16) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc
      ((R + 1 : ℕ) : ℝ) * (2 * L ^ ((1 : ℝ) / 2 - ε / 8))
          ≤ 2 * ((A + 25) / (ε / 16)) * L ^ ((1 : ℝ) / 2 - ε / 16) := h2
      _ ≤ (L ^ ((1 : ℝ) / 2) / 100) * L ^ ((1 : ℝ) / 2) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = (L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2)) / 100 := by ring
      _ = L / 100 := by rw [← Real.rpow_add hL_pos]; norm_num
  · have hA_nn : 0 ≤ (A + 25) / (ε / 16) := by positivity
    have hA_le : (A + 25) / (ε / 16) ≤ L ^ ((1 : ℝ) / 16) := by linarith
    have hexp_le : (1 : ℝ) / 16 + ε / 16 ≤ (1 : ℝ) / 2 - ε / 8 := by linarith
    have hR1_le_exp : ((R + 1 : ℕ) : ℝ) ≤ 2 * L ^ ((1 : ℝ) / 2 - ε / 8) := by
      calc
        ((R + 1 : ℕ) : ℝ) ≤ ((A + 25) / (ε / 16)) * L ^ (ε / 16) := hR1_bound
        _ ≤ L ^ ((1 : ℝ) / 16) * L ^ (ε / 16) := mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ = L ^ ((1 : ℝ) / 16 + ε / 16) := (Real.rpow_add hL_pos _ _).symm
        _ ≤ L ^ ((1 : ℝ) / 2 - ε / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ ≤ 2 * L ^ ((1 : ℝ) / 2 - ε / 8) := by linarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2 - ε / 8)]
    linarith [Real.add_one_le_exp (2 * L ^ ((1 : ℝ) / 2 - ε / 8))]

open scoped Classical in
private lemma smooth_split_inner (H D₀ q : ℕ) (z : ℝ) (P : ℕ → Prop) (g : ℕ → ℝ)
    (hq_pos : 0 < q) (hD₀_le_H : D₀ ≤ H) :
    (∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
        q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)), g (H - q * h)) =
    (∑ d ∈ (Finset.Icc 1 D₀).filter (isSmooth z),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ P u), g u) +
    (∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
            g (H - q * h)) := by
  have hstep1 :
      (∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
          q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)), g (H - q * h)) =
      ∑ d ∈ (Finset.Icc 1 H).filter (isSmooth z),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
            g (H - q * h) := by
    have h1 :
        (∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
            q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)), g (H - q * h)) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ P (H - q * h)),
          (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) * g (H - q * h) := by
      have hfilt : (Finset.Ioo 0 H).filter (fun h =>
          q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ P (H - q * h)) =
          ((Finset.Ioo 0 H).filter (fun h => q * h < H ∧ P (H - q * h))).filter
            (fun h => h = 1 ∨ z < (h.minFac : ℝ)) := by
        ext h; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro h _; split_ifs <;> ring
    rw [h1]
    have h2 :
        (∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ P (H - q * h)),
          (if h = 1 ∨ z < (h.minFac : ℝ) then (1 : ℝ) else 0) * g (H - q * h)) =
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ P (H - q * h)),
          ∑ d ∈ (Finset.Icc 1 H).filter (isSmooth z),
            if d ∣ h then (ArithmeticFunction.moebius d : ℝ) * g (H - q * h) else 0 := by
      apply Finset.sum_congr rfl
      intro h hh
      have hh_pos : 1 ≤ h := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).1
      have hh_lt : h < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hh).1).2
      rw [smooth_moebius_indicator z h hh_pos, Finset.sum_mul, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdh, _⟩, hsm⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdh (by omega), (Nat.le_of_dvd (by omega) hdh).trans hh_lt.le⟩,
          hsm⟩, hdh⟩
      · rintro ⟨⟨_, hsm⟩, hdh⟩
        exact ⟨⟨hdh, by omega⟩, hsm⟩
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.mul_sum]
    congr 1
    ext h; simp only [Finset.mem_filter]; tauto
  rw [hstep1]
  have hIcc_split : Finset.Icc 1 H = Finset.Icc 1 D₀ ∪ Finset.Ioc D₀ H := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit_d : (Finset.Icc 1 H).filter (isSmooth z) =
      (Finset.Icc 1 D₀).filter (isSmooth z) ∪ (Finset.Ioc D₀ H).filter (isSmooth z) := by
    rw [hIcc_split, Finset.filter_union]
  have hdisj_d : Disjoint ((Finset.Icc 1 D₀).filter (isSmooth z))
      ((Finset.Ioc D₀ H).filter (isSmooth z)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have a1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have a2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    omega
  rw [hsplit_d, Finset.sum_union hdisj_d]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  congr 1
  refine Finset.sum_bij (fun h _ => H - q * h) ?_ ?_ ?_ ?_
  · intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hIoo, hqh, hdh, hpat⟩
    have hh0 : 0 < h := (Finset.mem_Ioo.mp hIoo).1
    have hqh_pos : 0 < q * h := Nat.mul_pos hq_pos hh0
    have hmod : (H - q * h) % (q * d) = H % (q * d) := by
      obtain ⟨k, rfl⟩ := hdh
      have hEq : H = (H - q * (d * k)) + (q * d) * k := by
        have : q * (d * k) = (q * d) * k := by ring
        omega
      conv_rhs => rw [hEq, Nat.add_mul_mod_self_left]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hmod, hpat⟩
  · intro h₁ hh₁ h₂ hh₂ heq
    have h1 := (Finset.mem_filter.mp hh₁).2.1
    have h2 := (Finset.mem_filter.mp hh₂).2.1
    have hmul_eq : q * h₁ = q * h₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq_pos hmul_eq
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hIoo, hmod, hpat⟩
    rcases Finset.mem_Ioo.mp hIoo with ⟨hu0, huH⟩
    have hdvd_qd : q * d ∣ H - u := by
      rw [← Nat.ModEq] at hmod
      exact (Nat.modEq_iff_dvd' huH.le).mp hmod
    obtain ⟨k, hk⟩ := hdvd_qd
    have hqdk : q * (d * k) = H - u := by linarith
    have hdk_le : d * k ≤ q * (d * k) := Nat.le_mul_of_pos_left (d * k) hq_pos
    refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, by omega⟩, by omega, ⟨k, rfl⟩, ?_⟩, by omega⟩
    · have hk_pos : 0 < k := by
        by_contra hk0; have : k = 0 := by omega
        subst this; simp at hk; omega
      exact Nat.mul_pos hd_pos hk_pos
    · have hEq : H - q * (d * k) = u := by omega
      rwa [hEq]
  · intro h _; rfl

open scoped Classical in
private lemma rankin_tail_q_bound (H D₀ q : ℕ) (z C_R : ℝ) (P : ℕ → Prop) (g : ℕ → ℝ)
    (hq_pos : 0 < q) (hD₀_ge1 : 1 ≤ D₀) (hz_ge8 : 8 ≤ z) (hC_R_nn : 0 ≤ C_R)
    (hg_le : ∀ u, |g u| ≤ 1)
    (hRankin : (∑ d ∈ (Finset.Ioc D₀ H).filter (fun d => Squarefree d ∧ isSmooth z d), (1 : ℝ) / (d : ℝ)) ≤
      C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) :
    |∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
          g (H - q * h)| ≤
    ((H : ℝ) / (q : ℝ)) *
      (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) := by
  have h1 :
      |∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
            g (H - q * h)| ≤
      ∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
        if Squarefree d then (H : ℝ) / ((q : ℝ) * (d : ℝ)) else 0 := by
    calc
      _ ≤ ∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
            |(ArithmeticFunction.moebius d : ℝ) *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
                g (H - q * h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
            if Squarefree d then (H : ℝ) / ((q : ℝ) * (d : ℝ)) else 0 := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
          rw [abs_mul]
          by_cases hsf : Squarefree d
          · rw [ite_eq_left_iff.mpr (fun h => absurd hsf h)]
            have hmob1 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
            rw [hmob1, one_mul]
            have hsum_h : |∑ h ∈ (Finset.Ioo 0 H).filter
                (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)), g (H - q * h)| ≤
                (((Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h))).card : ℝ) := by
              calc
                _ ≤ ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
                      |g (H - q * h)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h)),
                      (1 : ℝ) := Finset.sum_le_sum (fun h _ => hg_le _)
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard_h : ((Finset.Ioo 0 H).filter
                (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h))).card ≤ H / (q * d) := by
              have hEqIcc : (Finset.Icc 1 (H / (q * d))).card = H / (q * d) := by simp
              rw [← hEqIcc]
              refine Finset.card_le_card_of_injOn (fun h => h / d) ?_ ?_
              · intro h hh
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hh) with ⟨hIoo, hqh, hdh, _⟩
                have hh0 := (Finset.mem_Ioo.mp hIoo).1
                have h1 : 1 ≤ h / d := Nat.div_pos (Nat.le_of_dvd hh0 hdh) hd_pos
                have h2 : h / d ≤ H / (q * d) := by
                  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq_pos hd_pos)]
                  have hEq : h / d * (q * d) = q * (d * (h / d)) := by ring
                  rw [hEq, Nat.mul_div_cancel' hdh]; omega
                exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
              · intro h₁ hh₁ h₂ hh₂ heq
                have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2.2.1
                have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2.2.1
                dsimp only at heq
                calc
                  h₁ = d * (h₁ / d) := (Nat.mul_div_cancel' hd1).symm
                  _ = d * (h₂ / d) := by rw [heq]
                  _ = h₂ := Nat.mul_div_cancel' hd2
            have hdiv_qd : ((H / (q * d) : ℕ) : ℝ) ≤ (H : ℝ) / ((q : ℝ) * (d : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]
              have hmul : (H / (q * d)) * (q * d) ≤ H := Nat.div_mul_le_self H (q * d)
              exact_mod_cast hmul
            have hcardR : (((Finset.Ioo 0 H).filter
                (fun h => q * h < H ∧ d ∣ h ∧ P (H - q * h))).card : ℝ) ≤
                ((H / (q * d) : ℕ) : ℝ) := by exact_mod_cast hcard_h
            linarith
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hsf),
              ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf,
              Int.cast_zero, abs_zero, zero_mul]
  have h2 :
      (∑ d ∈ (Finset.Ioc D₀ H).filter (isSmooth z),
        if Squarefree d then (H : ℝ) / ((q : ℝ) * (d : ℝ)) else 0) =
      ((H : ℝ) / (q : ℝ)) *
        ∑ d ∈ (Finset.Ioc D₀ H).filter (fun d => Squarefree d ∧ isSmooth z d),
          (1 : ℝ) / (d : ℝ) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : ((Finset.Ioc D₀ H).filter (isSmooth z)).filter Squarefree =
        (Finset.Ioc D₀ H).filter (fun d => Squarefree d ∧ isSmooth z d) := by
      ext d; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    apply Finset.sum_congr rfl; intro d _; ring
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hRankin (by positivity))

private lemma rankin_decay_bound (A H_R D_R L : ℝ) (hA0 : 0 < A) (hH_pos : 0 < H_R)
    (hL_eq : L = Real.log H_R) (hL_ge : 10000 ≤ L) (hL_ge8 : (200 * (A + 20)) ^ (8 : ℕ) ≤ L)
    (hD_nn : 0 ≤ D_R) (hD_half : H_R ^ ((1 : ℝ) / 20) / 2 ≤ D_R) :
    (L + 1) ^ 2 * (D_R ^ (-(1 / L ^ ((3 : ℝ) / 4))) * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ)) ≤ 2 / L ^ A := by
  have hL_pos : 0 < L := by linarith
  have hD_pow : D_R ^ (-(1 / L ^ ((3 : ℝ) / 4))) ≤ 2 * Real.exp (-(L ^ ((1 : ℝ) / 4) / 20)) := by
    have hσ_pos : 0 < 1 / L ^ ((3 : ℝ) / 4) := by positivity
    have hσ_le1 : 1 / L ^ ((3 : ℝ) / 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have h1 : D_R ^ (-(1 / L ^ ((3 : ℝ) / 4))) ≤
        (H_R ^ ((1 : ℝ) / 20) / 2) ^ (-(1 / L ^ ((3 : ℝ) / 4))) := by
      rw [Real.rpow_neg hD_nn, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hD_half hσ_pos.le)
    have h2 : (H_R ^ ((1 : ℝ) / 20) / 2) ^ (-(1 / L ^ ((3 : ℝ) / 4))) =
        (2 : ℝ) ^ (1 / L ^ ((3 : ℝ) / 4)) * (H_R ^ ((1 : ℝ) / 20)) ^ (-(1 / L ^ ((3 : ℝ) / 4))) := by
      rw [Real.div_rpow (Real.rpow_nonneg hH_pos.le _) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have h2_le : (2 : ℝ) ^ (1 / L ^ ((3 : ℝ) / 4)) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 / L ^ ((3 : ℝ) / 4)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le1
        _ = 2 := Real.rpow_one 2
    have hH_exp : (H_R ^ ((1 : ℝ) / 20)) ^ (-(1 / L ^ ((3 : ℝ) / 4))) =
        Real.exp (-(L ^ ((1 : ℝ) / 4) / 20)) := by
      rw [← Real.rpow_mul hH_pos.le, Real.rpow_def_of_pos hH_pos, ← hL_eq]
      congr 1
      have hLsplit : L = L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hL34_ne : L ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
      calc
        L * ((1 : ℝ) / 20 * -(1 / L ^ ((3 : ℝ) / 4)))
            = (L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4)) * ((1 : ℝ) / 20 * -(1 / L ^ ((3 : ℝ) / 4))) := by
              rw [← hLsplit]
        _ = -(L ^ ((1 : ℝ) / 4) / 20) := by field_simp [hL34_ne]
    rw [h2, hH_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le)
  have hpoly_le : (L + 1) ^ 2 * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ) * L ^ A ≤
      Real.exp (L ^ ((1 : ℝ) / 4) / 20) := by
    have hL1 : L + 1 ≤ 2 * L := by linarith
    have hL2 : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by
      calc
        (L + 1) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hL1 2
        _ = 4 * L ^ 2 := by ring
    have hL94 : (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ) = L ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_mul hL_pos.le]; norm_num
    have hprod_le : (L + 1) ^ 2 * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ) * L ^ A ≤ L ^ (A + 6) := by
      rw [hL94]
      have h4_le : (4 : ℝ) ≤ L ^ ((7 : ℝ) / 4) := by
        have : (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hL2_rp : L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
      calc
        (L + 1) ^ 2 * L ^ ((9 : ℝ) / 4) * L ^ A
            ≤ (4 * L ^ 2) * L ^ ((9 : ℝ) / 4) * L ^ A :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL2 (by positivity)) (by positivity)
        _ ≤ (L ^ ((7 : ℝ) / 4) * L ^ (2 : ℝ)) * L ^ ((9 : ℝ) / 4) * L ^ A := by
              rw [hL2_rp]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)) (by positivity)
        _ = L ^ (A + 6) := by
              rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
              congr 1; ring
    have hexp_ge : L ^ (A + 6) ≤ Real.exp (L ^ ((1 : ℝ) / 4) / 20) := by
      rw [Real.rpow_def_of_pos hL_pos]
      apply Real.exp_le_exp.mpr
      have hlogL_8 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
        have h := log_le_inv_rpow hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
        linarith [show L ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * L ^ ((1 : ℝ) / 8) by ring]
      have hL18 : 200 * (A + 20) ≤ L ^ ((1 : ℝ) / 8) := by
        have hbase_nn : 0 ≤ 200 * (A + 20) := by positivity
        have hpow8 : (200 * (A + 20)) ^ (8 : ℝ) ≤ L := by simpa [Real.rpow_natCast] using hL_ge8
        calc
          200 * (A + 20) = ((200 * (A + 20)) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul hbase_nn]; norm_num
          _ ≤ L ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num)
      have h8A : 8 * (A + 6) ≤ L ^ ((1 : ℝ) / 8) / 20 := by linarith
      calc
        Real.log L * (A + 6) ≤ (8 * L ^ ((1 : ℝ) / 8)) * (A + 6) :=
          mul_le_mul_of_nonneg_right hlogL_8 (by linarith)
        _ = (8 * (A + 6)) * L ^ ((1 : ℝ) / 8) := by ring
        _ ≤ (L ^ ((1 : ℝ) / 8) / 20) * L ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right h8A (by positivity)
        _ = (L ^ ((1 : ℝ) / 8) * L ^ ((1 : ℝ) / 8)) / 20 := by ring
        _ = L ^ ((1 : ℝ) / 4) / 20 := by rw [← Real.rpow_add hL_pos]; norm_num
    exact hprod_le.trans hexp_ge
  rw [le_div_iff₀ (by positivity)]
  calc
    (L + 1) ^ 2 * (D_R ^ (-(1 / L ^ ((3 : ℝ) / 4))) * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ)) * L ^ A
        ≤ (L + 1) ^ 2 * (2 * Real.exp (-(L ^ ((1 : ℝ) / 4) / 20)) * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ)) * L ^ A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hD_pow (by positivity)) (by positivity)) (by positivity)
    _ = 2 * Real.exp (-(L ^ ((1 : ℝ) / 4) / 20)) *
          ((L + 1) ^ 2 * (L ^ ((3 : ℝ) / 4)) ^ (3 : ℝ) * L ^ A) := by ring
    _ ≤ 2 * Real.exp (-(L ^ ((1 : ℝ) / 4) / 20)) * Real.exp (L ^ ((1 : ℝ) / 4) / 20) :=
          mul_le_mul_of_nonneg_left hpoly_le (by positivity)
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma power_saving_bound (A H_R L : ℝ) (hA0 : 0 < A) (hH_pos : 0 < H_R)
    (hL_eq : L = Real.log H_R) (hL_ge : 10000 ≤ L) (hL_ge8 : (200 * (A + 20)) ^ (8 : ℕ) ≤ L) :
    H_R ^ ((895 : ℝ) / 1000) ≤ H_R / L ^ A := by
  have hL_pos : 0 < L := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hLA_le : L ^ A ≤ H_R ^ ((105 : ℝ) / 1000) := by
    rw [Real.rpow_def_of_pos hL_pos, Real.rpow_def_of_pos hH_pos, ← hL_eq]
    apply Real.exp_le_exp.mpr
    have hlogL_2 : Real.log L ≤ 2 * Real.sqrt L := log_le_two_sqrt hL_pos
    have hsqL : 200 * (A + 20) ≤ Real.sqrt L := by
      have hge1 : (1 : ℝ) ≤ 200 * (A + 20) := by linarith
      have h2 : (200 * (A + 20)) ^ 2 ≤ L :=
        (pow_le_pow_right₀ hge1 (by norm_num : 2 ≤ 8)).trans hL_ge8
      exact Real.le_sqrt_of_sq_le h2
    have h2A : 2 * A ≤ (105 : ℝ) / 1000 * Real.sqrt L := by linarith
    calc
      Real.log L * A ≤ (2 * Real.sqrt L) * A := mul_le_mul_of_nonneg_right hlogL_2 hA0.le
      _ = (2 * A) * Real.sqrt L := by ring
      _ ≤ ((105 : ℝ) / 1000 * Real.sqrt L) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right h2A (Real.sqrt_nonneg L)
      _ = (105 : ℝ) / 1000 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = L * ((105 : ℝ) / 1000) := by rw [Real.mul_self_sqrt hL_pos.le]; ring
  calc
    H_R ^ ((895 : ℝ) / 1000) * L ^ A
        ≤ H_R ^ ((895 : ℝ) / 1000) * H_R ^ ((105 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_left hLA_le (by positivity)
    _ = H_R := by rw [← Real.rpow_add hH_pos]; norm_num

private lemma ite_iff_mul_ite (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (h : P ↔ Q ∧ R) :
    (if P then (1 : ℝ) else 0) = (if Q then (1 : ℝ) else 0) * (if R then (1 : ℝ) else 0) := by
  by_cases hQ : Q <;> by_cases hR : R
  · have hP : P := h.mpr ⟨hQ, hR⟩
    simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp => hR (h.mp hp).2
    simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp => hQ (h.mp hp).1
    simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp => hQ (h.mp hp).1
    simp [hP, hQ, hR]

end FinalAssembly

end ChowlaReflectedTypeIProof

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.ChowlaReflectedTypeICancellation :
by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A → ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      let hit := fun j n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
          p ∣ n
      let pat := fun (J : Finset ℕ) (n : ℕ) =>
        let S := (Finset.range B).filter (fun j => hit j n)
        S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
      ∀ J ∈ (Finset.range B).powersetCard (3 * k),
      ∀ a : ℕ → ℝ, (∀ q, |a q| ≤ (q.divisors.card : ℝ)) →
      ∀ isLiouville : Bool,
        |∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
            q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - q * h)),
            (if isLiouville then (ArithmeticFunction.liouville (H - q * h) : ℝ)
             else (ArithmeticFunction.moebius (H - q * h) : ℝ))| ≤
          C * (H : ℝ) / L ^ A
:= by
  classical
  obtain ⟨C₀, hC₀_pos, hap⟩ := ChowlaReflectedTypeIProof.ap_moebius_coprime_bound
  obtain ⟨C_R, hCR_pos, hRankin⟩ := ChowlaReflectedTypeIProof.rankin_smooth_tail
  obtain ⟨Cm, hCm_pos, hMert⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set Bm : ℝ := ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant + Cm / Real.log 2
  intro ε hε0 hε1 A hA0 k hk1
  set C : ℝ := 2 * C_R + (2 : ℝ) ^ (3 * k) * (4 + 24 * C₀ + 16) + 1
  have hC_pos : 0 < C := by positivity
  -- Choose explicit L₀ so all asymptotic inequalities hold for L = log H >= L₀
  set L₀ : ℝ := max (max 10000 ((200 * (A + 25) / (ε / 16)) ^ (16 : ℕ)))
    (max ((200 * (A + 20)) ^ (8 : ℕ)) (Real.exp (max 10 (|Bm| + 10))))
  have hL₀_ge : 10000 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  set H₀ : ℕ := max 4 (Nat.ceil (Real.exp L₀))
  refine ⟨C, hC_pos, H₀, le_max_left _ _, ?_⟩
  intro H hH _hEven
  dsimp only
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  set W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  set hit : ℕ → ℕ → Prop := fun j n : ℕ =>
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
      p ∣ n
  set pat : Finset ℕ → ℕ → Prop := fun J n =>
    let S := (Finset.range B).filter (fun j => hit j n)
    S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
  intro J hJ a ha isLiouville
  -- Basic lower bounds on L and H
  have hH_ge4 : 4 ≤ H := le_trans (le_max_left _ _) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_ge_exp : Real.exp L₀ ≤ (H : ℝ) := by
    have h1 : Nat.ceil (Real.exp L₀) ≤ H := le_trans (le_max_right _ _) hH
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL_ge_L₀ : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) hH_ge_exp
    rwa [Real.log_exp] at this
  have hL_ge : 10000 ≤ L := hL₀_ge.trans hL_ge_L₀
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_ge : max 10 (|Bm| + 10) ≤ Real.log L := by
    have h1 : Real.exp (max 10 (|Bm| + 10)) ≤ L :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL_ge_L₀
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  -- Truncation parameters
  set D₀ : ℕ := ⌊(H : ℝ) ^ ((1 : ℝ) / 20)⌋₊
  set Tc : ℕ := ⌊(H : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  set R : ℕ := Nat.ceil ((A + 20) * Real.log L)
  set Pmax : ℝ := Real.exp (2 * L ^ ((1 : ℝ) / 2 - ε / 8))
  -- Key parameter inequalities
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hW5_le : ((W ^ 5 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 20) := by
    calc
      ((W ^ 5 : ℕ) : ℝ) = (W : ℝ) ^ 5 := by push_cast; rfl
      _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_le 5
      _ = (H : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
  have hD₀_le : (D₀ : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 20) := Nat.floor_le (by positivity)
  have hH_pow20_ge : 2 ≤ (H : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : Real.exp (L / 20) = (H : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hH_pos]; congr 1; ring
    rw [← h1]
    have : (1 : ℝ) ≤ L / 20 := by linarith
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hexp1.trans (Real.exp_le_exp.mpr this)
  have hD₀_ge1 : 1 ≤ D₀ := by
    have : 2 ≤ D₀ := (Nat.le_floor_iff (by positivity)).mpr hH_pow20_ge
    omega
  have hD₀_half : (H : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ (D₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ ((1 : ℝ) / 20))
    linarith
  have hTc_le : (Tc : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hTc_sq : Tc ^ 2 ≤ H := by
    have h1 : ((Tc ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) := by
      calc
        ((Tc ^ 2 : ℕ) : ℝ) = (Tc : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Tc) hTc_le 2
        _ = (H : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]; norm_num
        _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hH_pow4_ge : 2 ≤ (H : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (H : ℝ) ^ ((1 : ℝ) / 20) ≤ (H : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
    linarith
  have hTc_ge1 : 1 ≤ Tc := by
    have : 2 ≤ Tc := (Nat.le_floor_iff (by positivity)).mpr hH_pow4_ge
    omega
  have hTc_half : (H : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (Tc : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((H : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have hz_ge8 : 8 ≤ z := by
    have hL34 : 3 ≤ L ^ ((3 : ℝ) / 4) := by
      have h1 : (81 : ℝ) ≤ L := by linarith
      have h2 : (81 : ℝ) ^ ((3 : ℝ) / 4) ≤ L ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      have h3 : (81 : ℝ) ^ ((3 : ℝ) / 4) = 27 := by
        rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc
        (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    exact he3.trans (Real.exp_le_exp.mpr hL34)
  have hPmax_ge2 : 2 ≤ Pmax := by
    have h1 : (1 : ℝ) ≤ 2 * L ^ ((1 : ℝ) / 2 - ε / 8) := by
      have hge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 2 - ε / 8) :=
        Real.one_le_rpow (by linarith) (by linarith)
      linarith
    have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hexp1.trans (Real.exp_le_exp.mpr h1)
  -- Key bounds: Pmax ^ (R + 1) <= H ^ (1/100) and R + 1 <= Pmax
  have hL_ge_eps : (200 * (A + 25) / (ε / 16)) ^ (16 : ℕ) ≤ L :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge_L₀
  have hPmax_pair := ChowlaReflectedTypeIProof.pmax_r1_bounds ε A L hε0 hε1 hA0 hL_ge hL_ge_eps
  have hPmax_R1_le : Pmax ^ (R + 1) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have hH100 : (H : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
      rw [Real.rpow_def_of_pos hH_pos]; congr 1; ring
    rw [hH100]; exact hPmax_pair.1
  have hR1_le_Pmax : ((R + 1 : ℕ) : ℝ) ≤ Pmax := hPmax_pair.2
  -- Step 1: Smooth Moebius inversion on h, splitting d <= D₀ and d > D₀
  set g : ℕ → ℝ := fun u =>
    if isLiouville then (ArithmeticFunction.liouville u : ℝ)
    else (ArithmeticFunction.moebius u : ℝ)
  have hg_le : ∀ u : ℕ, |g u| ≤ 1 := by
    intro u
    dsimp only [g]
    cases isLiouville
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsf : Squarefree u
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
    · simp only [↓reduceIte]
      by_cases hu0 : u = 0
      · subst hu0; simp
      · simp [ArithmeticFunction.liouville_apply, hu0]
  have hD₀_le_H : D₀ ≤ H := by
    have h1 : (D₀ : ℝ) ≤ (H : ℝ) := hD₀_le.trans (by
      calc
        (H : ℝ) ^ ((1 : ℝ) / 20) ≤ (H : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hinner_rewrite : ∀ q ∈ Finset.Icc 1 (W ^ 5),
      (∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
          q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - q * h)), g (H - q * h)) =
      (∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u) +
      (∑ d ∈ (Finset.Ioc D₀ H).filter (ChowlaReflectedTypeIProof.isSmooth z),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ pat J (H - q * h)),
              g (H - q * h)) := by
    intro q hq
    convert ChowlaReflectedTypeIProof.smooth_split_inner H D₀ q z (pat J) g (Finset.mem_Icc.mp hq).1 hD₀_le_H
  -- Split total sum into S_main (d <= D₀) + S_smooth_tail (d > D₀)
  set S_main : ℝ := ∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
    ∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u
  set S_tail : ℝ := ∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
    ∑ d ∈ (Finset.Ioc D₀ H).filter (ChowlaReflectedTypeIProof.isSmooth z),
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ pat J (H - q * h)),
          g (H - q * h)
  have htot_eq :
      (∑ q ∈ Finset.Icc 1 (W ^ 5), a q *
        ∑ h ∈ (Finset.Ioo 0 H).filter (fun h =>
          q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - q * h)), g (H - q * h)) =
      S_main + S_tail := by
    simp only [S_main, S_tail, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hinner_rewrite q hq, mul_add]
  rw [htot_eq]
  have htri_tot := abs_add_le S_main S_tail
  -- Bound S_tail using Rankin's trick
  have hS_tail_le : |S_tail| ≤ 2 * C_R * (H : ℝ) / L ^ A := by
    have hq_tail : ∀ q ∈ Finset.Icc 1 (W ^ 5),
        |a q * ∑ d ∈ (Finset.Ioc D₀ H).filter (ChowlaReflectedTypeIProof.isSmooth z),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ pat J (H - q * h)),
              g (H - q * h)| ≤
          ((q.divisors.card : ℝ) / (q : ℝ)) * (H : ℝ) *
            (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) := by
      intro q hq
      rw [abs_mul]
      have h3_raw := ChowlaReflectedTypeIProof.rankin_tail_q_bound H D₀ q z C_R (pat J) g
        (Finset.mem_Icc.mp hq).1 hD₀_ge1 hz_ge8 hCR_pos.le hg_le (hRankin H D₀ z hD₀_ge1 hz_ge8)
      have h3 : |∑ d ∈ (Finset.Ioc D₀ H).filter (ChowlaReflectedTypeIProof.isSmooth z),
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ pat J (H - q * h)),
              g (H - q * h)| ≤
          ((H : ℝ) / (q : ℝ)) *
            (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) := by
        convert h3_raw
      have h4 := mul_le_mul (ha q) h3 (abs_nonneg _) (Nat.cast_nonneg _)
      linarith [show (q.divisors.card : ℝ) * ((H : ℝ) / (q : ℝ) *
        (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ))) =
        ((q.divisors.card : ℝ) / (q : ℝ)) * (H : ℝ) *
        (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) by ring]
    have hsum_q : (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) ≤ (L + 1) ^ 2 := by
      by_cases hW5 : W ^ 5 = 0
      · rw [hW5]; simp; positivity
      · have hW5_pos : 1 ≤ W ^ 5 := by omega
        have h1 := ChowlaReflectedTypeIProof.sum_tau_div_le (W ^ 5) hW5_pos
        have hlogW : Real.log ((W ^ 5 : ℕ) : ℝ) ≤ L := by
          have hW_le_H : ((W ^ 5 : ℕ) : ℝ) ≤ (H : ℝ) := hW5_le.trans (by
            calc
              (H : ℝ) ^ ((1 : ℝ) / 20) ≤ (H : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
              _ = (H : ℝ) := Real.rpow_one _)
          exact Real.log_le_log (by exact_mod_cast hW5_pos) hW_le_H
        have hnn : 0 ≤ Real.log ((W ^ 5 : ℕ) : ℝ) + 1 := by
          have : 0 ≤ Real.log ((W ^ 5 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hW5_pos)
          linarith
        nlinarith
    -- Show (L+1)^2 * D₀^(-1/log z) * (log z)^3 <= 2 / L^A
    have hRank_decay :
        (L + 1) ^ 2 * ((D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) ≤ 2 / L ^ A := by
      have hlogz : Real.log z = L ^ ((3 : ℝ) / 4) := Real.log_exp _
      rw [hlogz]
      have hL_ge8 : (200 * (A + 20)) ^ (8 : ℕ) ≤ L :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge_L₀
      exact ChowlaReflectedTypeIProof.rankin_decay_bound A (H : ℝ) (D₀ : ℝ) L hA0 hH_pos rfl
        hL_ge hL_ge8 (Nat.cast_nonneg D₀) hD₀_half
    calc
      |S_tail| ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5),
          |a q * ∑ d ∈ (Finset.Ioc D₀ H).filter (ChowlaReflectedTypeIProof.isSmooth z),
            (ArithmeticFunction.moebius d : ℝ) *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ d ∣ h ∧ pat J (H - q * h)),
                g (H - q * h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5),
            ((q.divisors.card : ℝ) / (q : ℝ)) * (H : ℝ) *
              (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ)) :=
            Finset.sum_le_sum hq_tail
      _ = (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
            ((H : ℝ) * (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ))) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ (L + 1) ^ 2 * ((H : ℝ) * (C_R * (D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ))) := by
            have hlogz_nn : 0 ≤ Real.log z := by rw [Real.log_exp]; positivity
            exact mul_le_mul_of_nonneg_right hsum_q
              (mul_nonneg (Nat.cast_nonneg H)
                (mul_nonneg (mul_nonneg hCR_pos.le (Real.rpow_nonneg (Nat.cast_nonneg D₀) _))
                  (Real.rpow_nonneg hlogz_nn _)))
      _ = C_R * (H : ℝ) * ((L + 1) ^ 2 * ((D₀ : ℝ) ^ (-(1 / Real.log z)) * (Real.log z) ^ (3 : ℝ))) := by
            ring
      _ ≤ C_R * (H : ℝ) * (2 / L ^ A) := mul_le_mul_of_nonneg_left hRank_decay (by positivity)
      _ = 2 * C_R * (H : ℝ) / L ^ A := by ring
  -- Step 2: Bound S_main using pat_iff_hit_not_hit + incl_excl_all_hit + fixed_M_avoid_bound
  have hJne : J.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hJ).2]; omega)
  set jmax := J.max' hJne
  have hjmax_lt : jmax < B := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hJ).1 (Finset.max'_mem J hJne))
  -- Define band prime finset for each j < B
  set Pband : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 ⌊Pmax⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))))
  have hhit_iff : ∀ j < B, ∀ u : ℕ, hit j u ↔ ∃ p ∈ Pband j, p ∣ u := by
    intro j hj u
    have h2j_le : (2 : ℝ) ^ j ≤ L ^ ((1 : ℝ) / 2 - ε / 4) := by
      have hj_le : (j : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := by
        have h1 : j ≤ B := by omega
        have h2 : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
          Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hlogL_pos.le) (Real.log_nonneg (by norm_num)))
        exact le_trans (by exact_mod_cast h1) h2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc
        (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
        _ ≤ Real.exp (((1 / 2 - ε / 4) * Real.log L / Real.log 2) * Real.log 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj_le hlog2_pos.le)
        _ = Real.exp ((1 / 2 - ε / 4) * Real.log L) := by
          congr 1; field_simp [hlog2_pos.ne']
        _ = L ^ ((1 : ℝ) / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    have hband_le : Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ≤ Pmax := by
      apply Real.exp_le_exp.mpr
      have h1 : (2 : ℝ) ^ j * L ^ (ε / 8) ≤ L ^ ((1 : ℝ) / 2 - ε / 8) := by
        calc
          (2 : ℝ) ^ j * L ^ (ε / 8) ≤ L ^ ((1 : ℝ) / 2 - ε / 4) * L ^ (ε / 8) :=
            mul_le_mul_of_nonneg_right h2j_le (by positivity)
          _ = L ^ ((1 : ℝ) / 2 - ε / 8) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
      linarith
    constructor
    · rintro ⟨p, hpP, hpH, hlo, hhi, hpu⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_lt.le,
        (Nat.le_floor_iff (by linarith)).mpr (hhi.trans hband_le)⟩, hpP, hpH, hlo, hhi⟩, hpu⟩
    · rintro ⟨p, hp, hpu⟩
      rcases Finset.mem_filter.mp hp with ⟨_, hpP, hpH, hlo, hhi⟩
      exact ⟨p, hpP, hpH, hlo, hhi, hpu⟩
  -- For any K <= J, let Q_K be union of Pband j over j in K union (range (jmax+1) \ J)
  set Q_K : Finset ℕ → Finset ℕ := fun K =>
    (K ∪ ((Finset.range (jmax + 1)) \ J)).biUnion Pband
  have hpat_expand : ∀ u : ℕ,
      (if pat J u then (1 : ℝ) else 0) =
        ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          (if ∀ p ∈ Q_K K, ¬ p ∣ u then (1 : ℝ) else 0) := by
    intro u
    have hpat_iff := ChowlaReflectedTypeIProof.pat_iff_hit_not_hit B (3 * k) (by omega)
      (fun j => hit j u) J hJ
    have h1 : (if pat J u then (1 : ℝ) else 0) =
        (if ∀ j ∈ J, hit j u then (1 : ℝ) else 0) *
          (if ∀ j ∈ (Finset.range (jmax + 1)) \ J, ¬ hit j u then (1 : ℝ) else 0) := by
      convert ChowlaReflectedTypeIProof.ite_iff_mul_ite _ _ _ hpat_iff
    rw [h1, ChowlaReflectedTypeIProof.incl_excl_all_hit J (fun j => hit j u), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro K hK
    rw [mul_assoc]
    congr 1
    have hcond : ((∀ j ∈ K, ¬ hit j u) ∧ (∀ j ∈ (Finset.range (jmax + 1)) \ J, ¬ hit j u)) ↔
        (∀ p ∈ Q_K K, ¬ p ∣ u) := by
      constructor
      · rintro ⟨h1, h2⟩ p hp hpu
        rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
        rcases Finset.mem_union.mp hj with hjK | hjD
        · have hjB : j < B := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hJ).1 (Finset.mem_powerset.mp hK hjK))
          exact h1 j hjK ((hhit_iff j hjB u).mpr ⟨p, hpj, hpu⟩)
        · have hjB : j < B := by
            have := Finset.mem_range.mp (Finset.mem_sdiff.mp hjD).1; omega
          exact h2 j hjD ((hhit_iff j hjB u).mpr ⟨p, hpj, hpu⟩)
      · intro hall
        refine ⟨fun j hjK hhit => ?_, fun j hjD hhit => ?_⟩
        · have hjB : j < B := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hJ).1 (Finset.mem_powerset.mp hK hjK))
          obtain ⟨p, hpj, hpu⟩ := (hhit_iff j hjB u).mp hhit
          exact hall p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ hjK, hpj⟩) hpu
        · have hjB : j < B := by
            have := Finset.mem_range.mp (Finset.mem_sdiff.mp hjD).1; omega
          obtain ⟨p, hpj, hpu⟩ := (hhit_iff j hjB u).mp hhit
          exact hall p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_right _ hjD, hpj⟩) hpu
    convert (ChowlaReflectedTypeIProof.ite_iff_mul_ite _ _ _ hcond.symm).symm
  -- Properties of Q_K K for any K <= J
  have hQ_props : ∀ K ∈ J.powerset,
      (∀ p ∈ Q_K K, p.Prime ∧ ¬ p ∣ H) ∧
      (∀ p ∈ Q_K K, (p : ℝ) ≤ Pmax) ∧
      ((∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ≤ 2 * Real.log L) ∧
      ((((Q_K K).powerset.filter (fun D => D.card ≤ R)).card : ℝ) ≤ Pmax ^ (R + 1)) := by
    intro K _
    have hQ1 : ∀ p ∈ Q_K K, p.Prime ∧ ¬ p ∣ H := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      rcases Finset.mem_filter.mp hpj with ⟨_, hpP, hpH, _, _⟩
      exact ⟨hpP, hpH⟩
    have hQ2 : ∀ p ∈ Q_K K, (p : ℝ) ≤ Pmax := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      have hfl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpj).1).2
      exact (Nat.le_floor_iff (by linarith)).mp hfl
    have hQ3 : (∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ≤ 2 * Real.log L := by
      have hsub : Q_K K ⊆ ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Pmax⌋₊ := by
        intro p hp
        rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
        exact ⟨(hQ1 p hp).1, (Nat.le_floor_iff (by linarith)).mpr (hQ2 p hp)⟩
      have h1 : (∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ≤
          ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊Pmax⌋₊ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hM' := (abs_le.mp (hMert Pmax hPmax_ge2)).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogP_ge : Real.log 2 ≤ Real.log Pmax := Real.log_le_log (by norm_num) hPmax_ge2
      have hCm_le : Cm / Real.log Pmax ≤ Cm / Real.log 2 :=
        div_le_div_of_nonneg_left hCm_pos.le hlog2 hlogP_ge
      have hlogP_eq : Real.log Pmax = 2 * L ^ ((1 : ℝ) / 2 - ε / 8) := Real.log_exp _
      have hloglogP : Real.log (Real.log Pmax) ≤ Real.log 2 + Real.log L := by
        rw [hlogP_eq]
        have hle : 2 * L ^ ((1 : ℝ) / 2 - ε / 8) ≤ 2 * L := by
          have : L ^ ((1 : ℝ) / 2 - ε / 8) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_one] at this; linarith
        have := Real.log_le_log (by positivity) hle
        rwa [Real.log_mul (by norm_num) hL_pos.ne'] at this
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hBm_le : Bm ≤ |Bm| := le_abs_self Bm
      have hlogL_big : |Bm| + 10 ≤ Real.log L := le_trans (le_max_right _ _) hlogL_ge
      linarith
    have hQ4 : (((Q_K K).powerset.filter (fun D => D.card ≤ R)).card : ℝ) ≤ Pmax ^ (R + 1) := by
      have hQ_card : ((Q_K K).card : ℝ) ≤ Pmax := by
        have hsub : Q_K K ⊆ Finset.Icc 1 ⌊Pmax⌋₊ := fun p hp =>
          Finset.mem_Icc.mpr ⟨(hQ1 p hp).1.one_lt.le, (Nat.le_floor_iff (by linarith)).mpr (hQ2 p hp)⟩
        have hle : (Q_K K).card ≤ ⌊Pmax⌋₊ := by
          simpa using Finset.card_le_card hsub
        exact (by exact_mod_cast hle : ((Q_K K).card : ℝ) ≤ (⌊Pmax⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hset : (Q_K K).powerset.filter (fun D => D.card ≤ R) =
          (Finset.range (R + 1)).biUnion (fun j => (Q_K K).powersetCard j) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨D.card, by omega, h1, rfl⟩, fun ⟨j, hj, h1, h2⟩ => ⟨h1, by omega⟩⟩
      have hcard_le : ((Q_K K).powerset.filter (fun D => D.card ≤ R)).card ≤
          ∑ j ∈ Finset.range (R + 1), ((Q_K K).powersetCard j).card := by
        rw [hset]; exact Finset.card_biUnion_le
      have hsum_le : (∑ j ∈ Finset.range (R + 1), (((Q_K K).powersetCard j).card : ℝ)) ≤
          ((R + 1 : ℕ) : ℝ) * Pmax ^ R := by
        calc
          (∑ j ∈ Finset.range (R + 1), (((Q_K K).powersetCard j).card : ℝ))
              ≤ ∑ _j ∈ Finset.range (R + 1), Pmax ^ R := by
                apply Finset.sum_le_sum
                intro j hj
                have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [Finset.card_powersetCard]
                have hch_nat : (Q_K K).card.choose j ≤ (Q_K K).card ^ j := by
                  calc
                    (Q_K K).card.choose j = (Q_K K).card.descFactorial j / j.factorial :=
                      Nat.choose_eq_descFactorial_div_factorial _ _
                    _ ≤ (Q_K K).card.descFactorial j := Nat.div_le_self _ _
                    _ ≤ (Q_K K).card ^ j := Nat.descFactorial_le_pow _ _
                have hch : ((Q_K K).card.choose j : ℝ) ≤ ((Q_K K).card : ℝ) ^ j := by
                  exact_mod_cast hch_nat
                calc
                  ((Q_K K).card.choose j : ℝ) ≤ ((Q_K K).card : ℝ) ^ j := hch
                  _ ≤ Pmax ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_card j
                  _ ≤ Pmax ^ R := pow_le_pow_right₀ (by linarith) hjR
          _ = ((R + 1 : ℕ) : ℝ) * Pmax ^ R := by simp
      have hcast : (((Q_K K).powerset.filter (fun D => D.card ≤ R)).card : ℝ) ≤
          ∑ j ∈ Finset.range (R + 1), (((Q_K K).powersetCard j).card : ℝ) := by exact_mod_cast hcard_le
      calc
        (((Q_K K).powerset.filter (fun D => D.card ≤ R)).card : ℝ)
            ≤ ((R + 1 : ℕ) : ℝ) * Pmax ^ R := hcast.trans hsum_le
        _ ≤ Pmax * Pmax ^ R := mul_le_mul_of_nonneg_right hR1_le_Pmax (by positivity)
        _ = Pmax ^ (R + 1) := by rw [pow_succ']
    exact ⟨hQ1, hQ2, hQ3, hQ4⟩
  -- Bound each (q, d) term in S_main
  have hqd_bound : ∀ q ∈ Finset.Icc 1 (W ^ 5), ∀ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
      |∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u| ≤
        (2 : ℝ) ^ (3 * k) *
          ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) +
            (H : ℝ) ^ ((1 : ℝ) / 100) *
              (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
                (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
                4 * (H : ℝ) ^ ((3 : ℝ) / 4))) := by
    intro q hq d hd
    have hq_pos : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_le : q ≤ W ^ 5 := (Finset.mem_Icc.mp hq).2
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le : d ≤ D₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    set M := q * d
    have hM_pos : 1 ≤ M := Nat.mul_pos hq_pos hd_pos
    have hM_le : (M : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 10) := by
      have hqR : (q : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 20) := (by exact_mod_cast hq_le : (q : ℝ) ≤ ((W ^ 5 : ℕ) : ℝ)).trans hW5_le
      have hdR : (d : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 20) := (by exact_mod_cast hd_le : (d : ℝ) ≤ (D₀ : ℝ)).trans hD₀_le
      calc
        (M : ℝ) = (q : ℝ) * (d : ℝ) := Nat.cast_mul q d
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 20) * (H : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul hqR hdR (Nat.cast_nonneg d) (by positivity)
        _ = (H : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hH_pos]; norm_num
    have hMP_le : (M : ℝ) * Pmax ^ (R + 1) ≤ (H : ℝ) := by
      calc
        (M : ℝ) * Pmax ^ (R + 1) ≤ (H : ℝ) ^ ((1 : ℝ) / 10) * (H : ℝ) ^ ((1 : ℝ) / 100) :=
          mul_le_mul hM_le hPmax_R1_le (by positivity) (by positivity)
        _ = (H : ℝ) ^ ((11 : ℝ) / 100) := by rw [← Real.rpow_add hH_pos]; norm_num
        _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
    have hMP_11 : (M : ℝ) * Pmax ^ (R + 1) ≤ (H : ℝ) ^ ((11 : ℝ) / 100) := by
      calc
        (M : ℝ) * Pmax ^ (R + 1) ≤ (H : ℝ) ^ ((1 : ℝ) / 10) * (H : ℝ) ^ ((1 : ℝ) / 100) :=
          mul_le_mul hM_le hPmax_R1_le (by positivity) (by positivity)
        _ = (H : ℝ) ^ ((11 : ℝ) / 100) := by rw [← Real.rpow_add hH_pos]; norm_num
    -- Expand pat J u via hpat_expand
    have hexp_u :
        (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ pat J u), g u) =
        ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u), g u := by
      have h1 : (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ pat J u), g u) =
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M),
            (if pat J u then (1 : ℝ) else 0) * g u := by
        have hfilt : (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ pat J u) =
            ((Finset.Ioo 0 H).filter (fun u => u % M = H % M)).filter (pat J) := by
          ext u; simp only [Finset.mem_filter]; tauto
        rw [hfilt, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      rw [h1]
      have h2 :
          (∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M),
            (if pat J u then (1 : ℝ) else 0) * g u) =
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M),
            ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
              ((if ∀ p ∈ Q_K K, ¬ p ∣ u then (1 : ℝ) else 0) * g u) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [hpat_expand u, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro K _; ring
      rw [h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [← Finset.mul_sum]
      congr 1
      have hfilt : (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u) =
          ((Finset.Ioo 0 H).filter (fun u => u % M = H % M)).filter (fun u => ∀ p ∈ Q_K K, ¬ p ∣ u) := by
        ext u; simp only [Finset.mem_filter]; tauto
      conv_rhs => rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : ∀ p ∈ Q_K K, ¬ p ∣ u
      · rw [ite_eq_left_iff.mpr (fun h => absurd hu h), ite_eq_left_iff.mpr (fun h => absurd hu h), one_mul]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hu), ite_eq_right_iff.mpr (fun h => absurd h hu), zero_mul]
    rw [hexp_u]
    have hK_term : ∀ K ∈ J.powerset,
        |(-1 : ℝ) ^ K.card *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u), g u| ≤
        (2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) +
          (H : ℝ) ^ ((1 : ℝ) / 100) *
            (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
              4 * (H : ℝ) ^ ((3 : ℝ) / 4)) := by
      intro K hK
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hQ_props K hK
      have hb_raw := ChowlaReflectedTypeIProof.fixed_M_avoid_bound C₀ (by linarith) hap
        H M R Tc hH_ge4 hM_pos hTc_ge1 hTc_sq (Q_K K) hQ1 Pmax hPmax_ge2 hQ2 hMP_le hQ4 isLiouville
      have hb : |∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u), g u| ≤
          (2 * (H : ℝ) / (M : ℝ)) *
            ((∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
          Pmax ^ (R + 1) *
            (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
              2 * (H : ℝ) / (Tc : ℝ)) := by
        convert hb_raw
      -- Bound (sum 1/p)^(R+1) / (R+1)! <= 1 / L^(A+10)
      have hbon_decay :
          (∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ 1 / L ^ (A + 10) := by
        have hsum_nn : 0 ≤ ∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h1 := ChowlaReflectedTypeIProof.pow_div_fact_le_exp_four _ hsum_nn (R + 1)
        have hexp4 : Real.exp (4 * ∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ≤ L ^ (8 : ℝ) := by
          calc
            Real.exp (4 * ∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ))
                ≤ Real.exp (8 * Real.log L) := Real.exp_le_exp.mpr (by linarith)
            _ = L ^ (8 : ℝ) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
        have h4pow : (1 / 4 : ℝ) ^ (R + 1) ≤ L ^ (-(A + 20)) := by
          have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
            have h2 : (4 : ℝ) ≥ Real.exp 1 := by linarith [Real.exp_one_lt_d9]
            have := Real.log_le_log (Real.exp_pos 1) h2
            rwa [Real.log_exp] at this
          have hR_ge : (A + 20) * Real.log L ≤ ((R + 1 : ℕ) : ℝ) := by
            have hceil := Nat.le_ceil ((A + 20) * Real.log L)
            push_cast; linarith
          calc
            (1 / 4 : ℝ) ^ (R + 1) = Real.exp (-(((R + 1 : ℕ) : ℝ) * Real.log 4)) := by
              rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (-((A + 20) * Real.log L)) := by
              apply Real.exp_le_exp.mpr
              have hmul : (A + 20) * Real.log L * 1 ≤ ((R + 1 : ℕ) : ℝ) * Real.log 4 :=
                mul_le_mul hR_ge hlog4 (by norm_num) (by positivity)
              linarith
            _ = L ^ (-(A + 20)) := by rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
        have hprod : (1 / 4 : ℝ) ^ (R + 1) * Real.exp (4 * ∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ≤
            L ^ (-(A + 12)) := by
          calc
            _ ≤ L ^ (-(A + 20)) * L ^ (8 : ℝ) := mul_le_mul h4pow hexp4 (by positivity) (by positivity)
            _ = L ^ (-(A + 12)) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
        have hmono : L ^ (-(A + 12)) ≤ 1 / L ^ (A + 10) := by
          rw [Real.rpow_neg hL_pos.le, one_div]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        exact h1.trans (hprod.trans hmono)
      have hTc_term : 2 * (H : ℝ) / (Tc : ℝ) ≤ 4 * (H : ℝ) ^ ((3 : ℝ) / 4) := by
        calc
          2 * (H : ℝ) / (Tc : ℝ) ≤ 2 * (H : ℝ) / ((H : ℝ) ^ ((1 : ℝ) / 4) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hTc_half
          _ = 4 * ((H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = 4 * (H : ℝ) ^ ((3 : ℝ) / 4) := by
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos hH_pos _).ne', ← Real.rpow_add hH_pos]
            norm_num
      have hMP_rp : (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) ≤
          (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        linarith
      have hM_cast : (M : ℝ) = (q : ℝ) * (d : ℝ) := Nat.cast_mul q d
      have hterm1 : (2 * (H : ℝ) / (M : ℝ)) *
          ((∑ p ∈ Q_K K, (1 : ℝ) / (p : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)) ≤
          (2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) := by
        rw [hM_cast]
        exact mul_le_mul_of_nonneg_left hbon_decay (by positivity)
      have hterm2 : Pmax ^ (R + 1) *
          (3 * C₀ * (2 * (M : ℝ) * Pmax ^ (R + 1)) ^ ((1 : ℝ) / 1000) *
            (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
            2 * (H : ℝ) / (Tc : ℝ)) ≤
          (H : ℝ) ^ ((1 : ℝ) / 100) *
            (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
              (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
              4 * (H : ℝ) ^ ((3 : ℝ) / 4)) := by
        apply mul_le_mul hPmax_R1_le _ (by positivity) (by positivity)
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMP_rp (by positivity : 0 ≤ 3 * C₀))
          (by positivity : 0 ≤ (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000))
        linarith
      linarith
    calc
      |∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u), g u|
          ≤ ∑ K ∈ J.powerset,
              |(-1 : ℝ) ^ K.card *
                ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % M = H % M ∧ ∀ p ∈ Q_K K, ¬ p ∣ u), g u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _K ∈ J.powerset,
            ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) +
              (H : ℝ) ^ ((1 : ℝ) / 100) *
                (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
                  4 * (H : ℝ) ^ ((3 : ℝ) / 4))) := Finset.sum_le_sum hK_term
      _ = (2 : ℝ) ^ (3 * k) *
            ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) +
              (H : ℝ) ^ ((1 : ℝ) / 100) *
                (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
                  (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
                  4 * (H : ℝ) ^ ((3 : ℝ) / 4))) := by
            rw [Finset.sum_const, Finset.card_powerset, (Finset.mem_powersetCard.mp hJ).2, nsmul_eq_mul]
            push_cast; rfl
  -- Sum hqd_bound over q <= W^5 and d <= D₀
  have hS_main_le : |S_main| ≤ (2 : ℝ) ^ (3 * k) * (4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A := by
    set E_grh : ℝ := (H : ℝ) ^ ((1 : ℝ) / 100) *
      (3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
        (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) +
        4 * (H : ℝ) ^ ((3 : ℝ) / 4))
    have hsum_main :
        |S_main| ≤ (2 : ℝ) ^ (3 * k) *
          ((2 * (H : ℝ) / L ^ (A + 10)) *
            (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
            (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) +
          E_grh *
            (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) * (D₀ : ℝ)) := by
      have h1 : |S_main| ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5),
          (q.divisors.card : ℝ) *
            ∑ d ∈ Finset.Icc 1 D₀,
              (2 : ℝ) ^ (3 * k) *
                ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh) := by
        calc
          |S_main| ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5),
              |a q * ∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
                (ArithmeticFunction.moebius d : ℝ) *
                  ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5),
              (q.divisors.card : ℝ) *
                ∑ d ∈ Finset.Icc 1 D₀,
                  (2 : ℝ) ^ (3 * k) *
                    ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh) := by
                apply Finset.sum_le_sum
                intro q hq
                rw [abs_mul]
                apply mul_le_mul (ha q) _ (abs_nonneg _) (Nat.cast_nonneg _)
                calc
                  |∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
                      (ArithmeticFunction.moebius d : ℝ) *
                        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u|
                      ≤ ∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
                          |(ArithmeticFunction.moebius d : ℝ) *
                            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => u % (q * d) = H % (q * d) ∧ pat J u), g u| :=
                        Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ d ∈ (Finset.Icc 1 D₀).filter (ChowlaReflectedTypeIProof.isSmooth z),
                          (2 : ℝ) ^ (3 * k) *
                            ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh) := by
                        apply Finset.sum_le_sum
                        intro d hd
                        rw [abs_mul]
                        have hmob1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
                          by_cases hsf : Squarefree d
                          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
                          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
                        have hqd := hqd_bound q hq d hd
                        have hnn : 0 ≤ (2 : ℝ) ^ (3 * k) *
                            ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh) := by positivity
                        nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ)]
                  _ ≤ ∑ d ∈ Finset.Icc 1 D₀,
                          (2 : ℝ) ^ (3 * k) *
                            ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh) :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have h2 :
          (∑ q ∈ Finset.Icc 1 (W ^ 5),
            (q.divisors.card : ℝ) *
              ∑ d ∈ Finset.Icc 1 D₀,
                (2 : ℝ) ^ (3 * k) *
                  ((2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10)) + E_grh)) =
          (2 : ℝ) ^ (3 * k) *
            ((2 * (H : ℝ) / L ^ (A + 10)) *
              (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
              (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) +
            E_grh *
              (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) * (D₀ : ℝ)) := by
        have hDcard : ∑ _d ∈ Finset.Icc 1 D₀, E_grh = (D₀ : ℝ) * E_grh := by simp
        calc
          _ = (2 : ℝ) ^ (3 * k) * ∑ q ∈ Finset.Icc 1 (W ^ 5),
                ((2 * (H : ℝ) / L ^ (A + 10)) * ((q.divisors.card : ℝ) / (q : ℝ)) *
                  (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) +
                (q.divisors.card : ℝ) * ((D₀ : ℝ) * E_grh)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro q _
                rw [← Finset.mul_sum, Finset.sum_add_distrib, hDcard]
                have hpart1 : (∑ d ∈ Finset.Icc 1 D₀,
                    (2 * (H : ℝ) / ((q : ℝ) * (d : ℝ))) * (1 / L ^ (A + 10))) =
                    (2 * (H : ℝ) / L ^ (A + 10)) * (1 / (q : ℝ)) *
                      (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
                rw [hpart1]; ring
          _ = _ := by
                congr 1
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                ring
      linarith
    -- Bound the two pieces
    have hsum_q_inv : (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) ≤ (L + 1) ^ 2 := by
      by_cases hW5 : W ^ 5 = 0
      · rw [hW5]; simp; positivity
      · have hW5_pos : 1 ≤ W ^ 5 := by omega
        have h1 := ChowlaReflectedTypeIProof.sum_tau_div_le (W ^ 5) hW5_pos
        have hW_le_H : ((W ^ 5 : ℕ) : ℝ) ≤ (H : ℝ) := hW5_le.trans (by
          calc
            (H : ℝ) ^ ((1 : ℝ) / 20) ≤ (H : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
            _ = (H : ℝ) := Real.rpow_one _)
        have hlogW : Real.log ((W ^ 5 : ℕ) : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hW5_pos) hW_le_H
        have hnn : 0 ≤ Real.log ((W ^ 5 : ℕ) : ℝ) + 1 := by
          have : 0 ≤ Real.log ((W ^ 5 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hW5_pos)
          linarith
        nlinarith
    have hsum_d_inv : (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) ≤ L + 1 := by
      have h1 := ChowlaReflectedTypeIProof.sum_inv_Icc_le D₀ hD₀_ge1
      have hD_le_H : (D₀ : ℝ) ≤ (H : ℝ) := hD₀_le.trans (by
        calc
          (H : ℝ) ^ ((1 : ℝ) / 20) ≤ (H : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
          _ = (H : ℝ) := Real.rpow_one _)
      have hlogD : Real.log (D₀ : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hD₀_ge1) hD_le_H
      linarith
    have hpiece1 :
        (2 * (H : ℝ) / L ^ (A + 10)) *
          (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
          (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) ≤ 4 * (H : ℝ) / L ^ A := by
      have hL3 : (L + 1) ^ 2 * (L + 1) ≤ 2 * L ^ (10 : ℝ) := by
        have h1 : L + 1 ≤ 2 * L := by linarith
        have h8 : (8 : ℝ) * L ^ 3 ≤ 2 * L ^ (10 : ℝ) := by
          have hL3_rp : L ^ 3 = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
          have h4 : (4 : ℝ) ≤ L ^ (7 : ℝ) := by
            have : (4 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            exact this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          calc
            8 * L ^ 3 = 2 * (4 * L ^ (3 : ℝ)) := by rw [hL3_rp]; ring
            _ ≤ 2 * (L ^ (7 : ℝ) * L ^ (3 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by norm_num)
            _ = 2 * L ^ (10 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        calc
          (L + 1) ^ 2 * (L + 1) = (L + 1) ^ 3 := by ring
          _ ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
          _ = 8 * L ^ 3 := by ring
          _ ≤ 2 * L ^ (10 : ℝ) := h8
      calc
        (2 * (H : ℝ) / L ^ (A + 10)) *
            (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
            (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ))
            ≤ (2 * (H : ℝ) / L ^ (A + 10)) * ((L + 1) ^ 2 * (L + 1)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hsum_q_inv hsum_d_inv (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
                (by positivity)
        _ ≤ (2 * (H : ℝ) / L ^ (A + 10)) * (2 * L ^ (10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL3 (by positivity)
        _ = 4 * (H : ℝ) / L ^ A := by
              rw [Real.rpow_add hL_pos]
              have hne1 : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hL_pos A).ne'
              have hne2 : L ^ (10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL_pos 10).ne'
              field_simp [hne1, hne2]; ring
    have hsum_q_tau : (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) ≤
        2 * (H : ℝ) ^ ((3 : ℝ) / 40) := by
      calc
        (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ))
            ≤ ∑ q ∈ Finset.Icc 1 (W ^ 5), 2 * Real.sqrt (q : ℝ) :=
              Finset.sum_le_sum (fun q hq =>
                ChowlaReflectedTypeIProof.divisors_card_le_two_sqrt q (Finset.mem_Icc.mp hq).1)
        _ ≤ ∑ _q ∈ Finset.Icc 1 (W ^ 5), 2 * (H : ℝ) ^ ((1 : ℝ) / 40) := by
              apply Finset.sum_le_sum
              intro q hq
              have hq_le : (q : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 20) :=
                (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ ((W ^ 5 : ℕ) : ℝ)).trans hW5_le
              have hsq : Real.sqrt (q : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 40) := by
                calc
                  Real.sqrt (q : ℝ) ≤ Real.sqrt ((H : ℝ) ^ ((1 : ℝ) / 20)) := Real.sqrt_le_sqrt hq_le
                  _ = (H : ℝ) ^ ((1 : ℝ) / 40) := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hH_pos.le]; norm_num
              linarith
        _ = ((W ^ 5 : ℕ) : ℝ) * (2 * (H : ℝ) ^ ((1 : ℝ) / 40)) := by simp
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 20) * (2 * (H : ℝ) ^ ((1 : ℝ) / 40)) :=
              mul_le_mul_of_nonneg_right hW5_le (by positivity)
        _ = 2 * (H : ℝ) ^ ((3 : ℝ) / 40) := by
              rw [show (H : ℝ) ^ ((1 : ℝ) / 20) * (2 * (H : ℝ) ^ ((1 : ℝ) / 40)) =
                2 * ((H : ℝ) ^ ((1 : ℝ) / 20) * (H : ℝ) ^ ((1 : ℝ) / 40)) by ring,
                ← Real.rpow_add hH_pos]; norm_num
    have hE_grh_le : E_grh ≤ (12 * C₀ + 4) * (H : ℝ) ^ ((77 : ℝ) / 100) := by
      have h2_1 : (2 : ℝ) ^ ((1 : ℝ) / 1000) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 1000) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h2_2 : (2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hterm1 : 3 * C₀ * (2 * (H : ℝ) ^ ((11 : ℝ) / 100)) ^ ((1 : ℝ) / 1000) *
          (2 * (H : ℝ)) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤ 12 * C₀ * (H : ℝ) ^ ((76 : ℝ) / 100) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) hH_pos.le,
          ← Real.rpow_mul hH_pos.le]
        have hHpow : (H : ℝ) ^ ((11 : ℝ) / 100 * ((1 : ℝ) / 1000)) *
            (H : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤ (H : ℝ) ^ ((76 : ℝ) / 100) := by
          rw [← Real.rpow_add hH_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        have hconst : (2 : ℝ) ^ ((1 : ℝ) / 1000) * (2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) ≤ 4 := by
          calc
            (2 : ℝ) ^ ((1 : ℝ) / 1000) * (2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)
                ≤ 2 * 2 := mul_le_mul h2_1 h2_2 (by positivity) (by norm_num)
            _ = 4 := by norm_num
        calc
          3 * C₀ * ((2 : ℝ) ^ ((1 : ℝ) / 1000) * (H : ℝ) ^ ((11 : ℝ) / 100 * ((1 : ℝ) / 1000))) *
              ((2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000) * (H : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000))
              = 3 * C₀ * ((2 : ℝ) ^ ((1 : ℝ) / 1000) * (2 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) *
                ((H : ℝ) ^ ((11 : ℝ) / 100 * ((1 : ℝ) / 1000)) * (H : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 1000)) := by ring
          _ ≤ (3 * C₀ * 4) * (H : ℝ) ^ ((76 : ℝ) / 100) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hconst (by positivity)) hHpow (by positivity) (by positivity)
          _ = 12 * C₀ * (H : ℝ) ^ ((76 : ℝ) / 100) := by ring
      have hterm2 : (H : ℝ) ^ ((3 : ℝ) / 4) ≤ (H : ℝ) ^ ((76 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
      calc
        E_grh ≤ (H : ℝ) ^ ((1 : ℝ) / 100) * ((12 * C₀ + 4) * (H : ℝ) ^ ((76 : ℝ) / 100)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = (12 * C₀ + 4) * ((H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((76 : ℝ) / 100)) := by ring
        _ = (12 * C₀ + 4) * (H : ℝ) ^ ((77 : ℝ) / 100) := by rw [← Real.rpow_add hH_pos]; norm_num
    -- Power saving: H^(77/100 + 3/40 + 1/20) = H^(895/1000) <= H / L^A
    have hpow_save : (H : ℝ) ^ ((895 : ℝ) / 1000) ≤ (H : ℝ) / L ^ A := by
      have hL_ge8 : (200 * (A + 20)) ^ (8 : ℕ) ≤ L :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge_L₀
      exact ChowlaReflectedTypeIProof.power_saving_bound A (H : ℝ) L hA0 hH_pos rfl hL_ge hL_ge8
    have hpiece2 :
        E_grh * (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) * (D₀ : ℝ) ≤
          (24 * C₀ + 8) * (H : ℝ) / L ^ A := by
      calc
        E_grh * (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) * (D₀ : ℝ)
            ≤ ((12 * C₀ + 4) * (H : ℝ) ^ ((77 : ℝ) / 100)) *
                (2 * (H : ℝ) ^ ((3 : ℝ) / 40)) * (H : ℝ) ^ ((1 : ℝ) / 20) := by
              exact mul_le_mul
                (mul_le_mul hE_grh_le hsum_q_tau (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity))
                hD₀_le (Nat.cast_nonneg D₀) (by positivity)
        _ = (24 * C₀ + 8) * ((H : ℝ) ^ ((77 : ℝ) / 100) * (H : ℝ) ^ ((3 : ℝ) / 40) * (H : ℝ) ^ ((1 : ℝ) / 20)) := by
              ring
        _ = (24 * C₀ + 8) * (H : ℝ) ^ ((895 : ℝ) / 1000) := by
              rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]; norm_num
        _ ≤ (24 * C₀ + 8) * ((H : ℝ) / L ^ A) := mul_le_mul_of_nonneg_left hpow_save (by positivity)
        _ = (24 * C₀ + 8) * (H : ℝ) / L ^ A := by ring
    have hcomb :
        (2 * (H : ℝ) / L ^ (A + 10)) *
            (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ) / (q : ℝ)) *
            (∑ d ∈ Finset.Icc 1 D₀, (1 : ℝ) / (d : ℝ)) +
          E_grh * (∑ q ∈ Finset.Icc 1 (W ^ 5), (q.divisors.card : ℝ)) * (D₀ : ℝ) ≤
        (4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A := by
      have hH_nn : 0 ≤ (H : ℝ) / L ^ A := by positivity
      linarith [show (4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A =
        4 * (H : ℝ) / L ^ A + (24 * C₀ + 8) * (H : ℝ) / L ^ A + 8 * ((H : ℝ) / L ^ A) by ring]
    calc
      |S_main| ≤ (2 : ℝ) ^ (3 * k) * ((4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A) :=
        hsum_main.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      _ = (2 : ℝ) ^ (3 * k) * (4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A := by ring
  -- Final assembly
  have hH_div_nn : 0 ≤ (H : ℝ) / L ^ A := by positivity
  have hC_eq : C * (H : ℝ) / L ^ A =
      2 * C_R * (H : ℝ) / L ^ A + (2 : ℝ) ^ (3 * k) * (4 + 24 * C₀ + 16) * (H : ℝ) / L ^ A +
        (H : ℝ) / L ^ A := by
    dsimp only [C]; ring
  linarith
