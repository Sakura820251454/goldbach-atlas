import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

theorem Conjectures.Goldbach.FixedApBmorClassical : (∃ (C c X : ℝ), 0 < C ∧ 0 < c ∧ 0 < X ∧ ∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → ⌈X⌉₊ ≤ n → |(∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (Nat.totient q : ℝ)| ≤ C * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log (n : ℝ))))) := by
  have hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    LFunction_eq_zero_re
  obtain ⟨C₀, hC₀, hbound⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C₀ * 22501 / Real.exp 66, 1 / 2, Real.exp 144, ?_, by norm_num, Real.exp_pos 144, ?_⟩
  · exact div_pos (mul_pos hC₀ (by norm_num)) (Real.exp_pos 66)
  · intro q a n hq3 hq105 ha hcop hn
    set C : ℝ := C₀ * 22501 / Real.exp 66
    set L : ℝ := Real.log (n : ℝ)
    have hXle : Real.exp 144 ≤ (n : ℝ) := Nat.ceil_le.mp hn
    have hexp144 : (145 : ℝ) ≤ Real.exp 144 := by
      have h := Real.add_one_le_exp (144 : ℝ)
      linarith
    have hn2 : 2 ≤ n := by
      have h : (2 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h
    have hmain := hbound q a n (by omega) hcop hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL144 : 144 ≤ L := by
      have h := Real.log_le_log (by positivity) hXle
      rwa [Real.log_exp] at h
    have hsqrt : Real.sqrt L ≤ L / 12 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    have hlog210 : Real.log 210 ≤ 6 := by
      have he : (210 : ℝ) ≤ Real.exp 6 := by
        have h1' : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have h2' : (210 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
        have h3' : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
          pow_le_pow_left₀ (by norm_num) h1'.le 6
        have h4' : Real.exp 6 = Real.exp 1 ^ 6 := by simpa using Real.exp_nat_mul 1 6
        linarith
      calc Real.log 210 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) he
        _ = 6 := Real.log_exp 6
    have hlogq : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ 6 + L := by
      have hqle : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
      have h1 : 2 * (q : ℝ) * (n : ℝ) ≤ 210 * (n : ℝ) := by nlinarith
      have h2 : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ Real.log (210 * (n : ℝ)) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (210 * (n : ℝ)) = Real.log 210 + L :=
        Real.log_mul (by norm_num) hnpos.ne'
      linarith
    have hlogq0 : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) := by
      apply Real.log_nonneg
      have hq3' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hsqrtn : Real.sqrt (n : ℝ) = Real.exp (L / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnpos]
      congr 1
      dsimp [L]
      ring
    set a : ℝ := (L - 144) * 11 / 24
    have ha0 : 0 ≤ a := by
      dsimp [a]
      nlinarith
    have hexpa : 1 + a + a ^ 2 / 2 + a ^ 3 / 6 ≤ Real.exp a := by
      have h := Real.sum_le_exp_of_nonneg ha0 4
      norm_num [Finset.sum_range_succ] at h
      linarith
    have hLhalf : 11 * L / 24 = 66 + a := by dsimp [a]; ring
    have hexp66 : Real.exp (11 * L / 24) = Real.exp 66 * Real.exp a := by
      rw [hLhalf, Real.exp_add]
    have hexple : Real.exp (11 * L / 24) ≤ Real.exp (L / 2 - Real.sqrt L / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpoly : (6 + L) ^ 2 ≤ 22501 * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
      have hLexpr : L = 144 + a * 24 / 11 := by dsimp [a]; ring
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have ha3 : 0 ≤ a ^ 3 := by positivity
      nlinarith
    have hCeq : C * Real.exp 66 = C₀ * 22501 := by
      dsimp [C]
      field_simp [Real.exp_ne_zero 66]
    have hkey : C₀ * (6 + L) ^ 2 ≤ C * Real.exp (L / 2 - Real.sqrt L / 2) := by
      have h1 : C₀ * (6 + L) ^ 2 ≤ C₀ * (22501 * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)) :=
        mul_le_mul_of_nonneg_left hpoly hC₀.le
      have h2 : C₀ * (22501 * (1 + a + a ^ 2 / 2 + a ^ 3 / 6)) ≤
          C₀ * (22501 * Real.exp a) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexpa (by norm_num)) hC₀.le
      have h3 : C₀ * (22501 * Real.exp a) = C * Real.exp (11 * L / 24) := by
        rw [hexp66]
        calc C₀ * (22501 * Real.exp a) = (C₀ * 22501) * Real.exp a := by ring
          _ = (C * Real.exp 66) * Real.exp a := by rw [hCeq]
          _ = C * (Real.exp 66 * Real.exp a) := by ring
      have hCpos : 0 < C := div_pos (mul_pos hC₀ (by norm_num)) (Real.exp_pos 66)
      have h4 : C₀ * (22501 * Real.exp a) ≤ C * Real.exp (L / 2 - Real.sqrt L / 2) := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left hexple hCpos.le
      linarith
    have hsq : (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 ≤ (6 + L) ^ 2 :=
      pow_le_pow_left₀ hlogq0 hlogq 2
    have hstep : C₀ * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 ≤
        C * Real.exp (L - Real.sqrt L / 2) := by
      calc C₀ * Real.sqrt (n : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2
          ≤ C₀ * Real.exp (L / 2) * (6 + L) ^ 2 := by
            rw [hsqrtn]
            have h4 : C₀ * Real.exp (L / 2) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 ≤
                C₀ * Real.exp (L / 2) * (6 + L) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq
                (mul_nonneg hC₀.le (le_of_lt (Real.exp_pos _)))
            linarith
        _ = Real.exp (L / 2) * (C₀ * (6 + L) ^ 2) := by ring
        _ ≤ Real.exp (L / 2) * (C * Real.exp (L / 2 - Real.sqrt L / 2)) :=
            mul_le_mul_of_nonneg_left hkey (le_of_lt (Real.exp_pos _))
        _ = C * (Real.exp (L / 2) * Real.exp (L / 2 - Real.sqrt L / 2)) := by ring
        _ = C * Real.exp (L - Real.sqrt L / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hfinal : C * Real.exp (L - Real.sqrt L / 2) =
        C * (n : ℝ) * Real.exp (-(1 / 2 * Real.sqrt L)) := by
      have hnL : (n : ℝ) = Real.exp L := (Real.exp_log hnpos).symm
      rw [hnL]
      calc C * Real.exp (L - Real.sqrt L / 2)
          = C * (Real.exp L * Real.exp (-(1 / 2 * Real.sqrt L))) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ = C * Real.exp L * Real.exp (-(1 / 2 * Real.sqrt L)) := by ring
    linarith [hmain, hstep, hfinal]
