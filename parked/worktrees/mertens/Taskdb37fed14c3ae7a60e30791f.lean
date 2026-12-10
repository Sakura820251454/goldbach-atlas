import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57

private theorem zeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1
  have h := LFunction_ne_zero_of_half_lt_re 1 1 s hre (.inr hs1)
  simpa using h

private theorem psi_err_exp100 (x : ℝ) (hx : Real.exp (100 : ℝ) < x) :
    |Chebyshev.psi x - x| ≤ 875e-9 * x / Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 100).trans hx
  have hx73 : (73.2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  let L := Real.log x
  have hL : 100 < L := by
    simpa [L] using Real.log_lt_log (Real.exp_pos 100) hx
  have hL0 : 0 < L := by linarith
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_of_half_lt_re x hx73
  have hrng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  have hpsi : |Chebyshev.psi x - x| ≤ Real.sqrt x * L ^ 2 / (8 * Real.pi) := by
    simpa only [Chebyshev.psi, hrng, L] using hsch
  have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hpsi24 : |Chebyshev.psi x - x| ≤ Real.sqrt x * L ^ 2 / 24 := by
    refine hpsi.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpi.le
  have hscale : 50000 * L ^ 3 ≤ Real.sqrt x := by
    have hk : (50000 : ℝ) ≤ 100 ^ 9 / (2 ^ 12 * ((12).factorial : ℝ)) := by
      norm_num [Nat.factorial]
    calc
      50000 * L ^ 3 ≤ (100 ^ 9 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 3 :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ (L ^ 9 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 3 := by gcongr
      _ = (L / 2) ^ 12 / ((12).factorial : ℝ) := by ring
      _ ≤ Real.exp (L / 2) := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 12
      _ = Real.sqrt x := by simp only [Real.exp_half, L, Real.exp_log hx0]
  apply (le_div_iff₀ hL0).2
  calc
    |Chebyshev.psi x - x| * L ≤ (Real.sqrt x * L ^ 2 / 24) * L :=
      mul_le_mul_of_nonneg_right hpsi24 hL0.le
    _ = (1 / 1200000 : ℝ) * (Real.sqrt x * (50000 * L ^ 3)) := by ring
    _ ≤ (1 / 1200000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by gcongr
    _ = (1 / 1200000 : ℝ) * x := by rw [Real.mul_self_sqrt hx0.le]
    _ ≤ 875e-9 * x := by nlinarith

private theorem theta_err_exp100 (x : ℝ) (hx : Real.exp (100 : ℝ) < x) :
    |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 100).trans hx
  have hx2 : (2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  let L := Real.log x
  have hL : 100 < L := by simpa [L] using Real.log_lt_log (Real.exp_pos 100) hx
  have hL0 : 0 < L := by linarith
  have hpsi := psi_err_exp100 x hx
  have hb := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx2
  have hcube : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog4 : Real.log 4 ≤ L := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hdiff_lo : (0 : ℝ) ≤ Chebyshev.psi x - Chebyshev.theta x := hb.1
  have hdiff_hi : Chebyshev.psi x - Chebyshev.theta x ≤ 3 * Real.sqrt x * L := by
    have h2 : Chebyshev.psi x - Chebyshev.theta x ≤ Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * L := hb.2
    nlinarith only [h2, mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_right hcube hL0.le]
  have hscale : 24000000 * L ^ 2 ≤ Real.sqrt x := by
    have hk : (24000000 : ℝ) ≤ 100 ^ 10 / (2 ^ 12 * ((12).factorial : ℝ)) := by
      norm_num [Nat.factorial]
    calc
      24000000 * L ^ 2 ≤ (100 ^ 10 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg L)
      _ ≤ (L ^ 10 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 2 := by gcongr
      _ = (L / 2) ^ 12 / ((12).factorial : ℝ) := by ring
      _ ≤ Real.exp (L / 2) := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 12
      _ = Real.sqrt x := by simp only [Real.exp_half, L, Real.exp_log hx0]
  have hdiff_bound : Chebyshev.psi x - Chebyshev.theta x ≤ (1 / 8000000 : ℝ) * x / L := by
    apply (le_div_iff₀ hL0).2
    calc
      (Chebyshev.psi x - Chebyshev.theta x) * L ≤ (3 * Real.sqrt x * L) * L :=
        mul_le_mul_of_nonneg_right hdiff_hi hL0.le
      _ = (1 / 8000000 : ℝ) * (Real.sqrt x * (24000000 * L ^ 2)) := by ring
      _ ≤ (1 / 8000000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by gcongr
      _ = (1 / 8000000 : ℝ) * x := by rw [Real.mul_self_sqrt hx0.le]
  have habs_diff : |Chebyshev.psi x - Chebyshev.theta x| ≤ (1 / 8000000 : ℝ) * x / L := by
    rw [abs_of_nonneg hdiff_lo]; exact hdiff_bound
  have htri : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    have heq : Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [heq]; exact abs_sub _ _
  have hsum : 875e-9 * x / L + (1 / 8000000 : ℝ) * x / L = (1 / 1000000 : ℝ) * x / L := by ring
  linarith

theorem Conjectures.Cuts.Taskdb37fed14c3ae7a60e30791f :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧
      ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1 := by
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos 100).trans hx
  have hx2 : (2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hL : (100 : ℝ) < Real.log x := by simpa using Real.log_lt_log (Real.exp_pos 100) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have htr := Conjectures.Cuts.Task6a8e353356cd9be8910d6a57 x (1 / 1000000 : ℝ) hx2 hL1 (by norm_num)
    (fun t ht => theta_err_exp100 t (hx.trans_le ht))
  have hinv : (1 : ℝ) / x ≤ (1 / 1000000 : ℝ) / Real.log x := by
    have h1 : (1000000 : ℝ) * Real.log x ≤ x := by
      have hk : (1000000 : ℝ) ≤ 100 ^ 9 / ((10).factorial : ℝ) := by norm_num [Nat.factorial]
      have hpow : (Real.log x) ^ 10 / ((10).factorial : ℝ) ≤ Real.exp (Real.log x) :=
        Real.pow_div_factorial_le_exp (Real.log x) hL0.le 10
      rw [Real.exp_log hx0] at hpow
      calc
        (1000000 : ℝ) * Real.log x ≤ (100 ^ 9 / ((10).factorial : ℝ)) * Real.log x :=
          mul_le_mul_of_nonneg_right hk hL0.le
        _ ≤ ((Real.log x) ^ 9 / ((10).factorial : ℝ)) * Real.log x := by gcongr
        _ = (Real.log x) ^ 10 / ((10).factorial : ℝ) := by ring
        _ ≤ x := hpow
    rw [div_le_div_iff₀ hx0 hL0]
    linarith
  have hbound : (1 / 1000000 : ℝ) / Real.log x + (3 : ℝ) * (1 / 1000000 : ℝ) / ((2 : ℝ) * Real.log x ^ (2 : ℕ)) + (1 : ℝ) / x ≤ 2964e-9 / Real.log x := by
    have hmid2 : (3 : ℝ) * (1 / 1000000 : ℝ) / ((2 : ℝ) * Real.log x ^ (2 : ℕ)) ≤ 1e-7 / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith
    have htot : (1 / 1000000 : ℝ) / Real.log x + 1e-7 / Real.log x + (1 / 1000000 : ℝ) / Real.log x ≤ 2964e-9 / Real.log x := by
      have : (1 / 1000000 : ℝ) + 1e-7 + (1 / 1000000 : ℝ) ≤ 2964e-9 := by norm_num
      have hdiv := div_le_div_of_nonneg_right this hL0.le
      simpa only [add_div] using hdiv
    linarith
  have hlo_hi := abs_le.mp (htr.trans hbound)
  have hpos_diff : 2964e-9 / Real.log x ≤ 6836e-9 / Real.log x :=
    div_le_div_of_nonneg_right (by norm_num) hL0.le
  constructor <;> linarith
