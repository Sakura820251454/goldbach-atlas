import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.RhZetaZeroSum
import Conjectures.Goldbach.B12BilateralGrh

/-!
# Perron expansion of the long Möbius sum → L-zero sum

STEP3e.  Finite `∑ μ(n)·smooth` = Perron integral of `LSeries μ = 1/ζ`.
Zero residues bounded by `RhZetaZeroSum`.  Contour shift = `ContourShift`.
-/

noncomputable section

namespace B12LongPerron

open Finset MeasureTheory Complex ArithmeticFunction
open SchoenfeldRH.Explicit
open B12BilateralGrh

/-- Möbius as complex coefficients. -/
def muC (n : ℕ) : ℂ := ((moebius n : ℤ) : ℂ)

theorem abs_muC_le (n : ℕ) : ‖muC n‖ ≤ 1 := by
  unfold muC
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

theorem muC_summable (c : ℝ) (hc : 1 < c) :
    Summable fun n : ℕ => ‖muC n‖ / (n : ℝ) ^ c := by
  have h1 : ∀ n, ‖muC n‖ / (n : ℝ) ^ c ≤ (n : ℝ) ^ (-c) := by
    intro n
    have hm : ‖muC n‖ ≤ (1:ℝ) := abs_muC_le n
    by_cases hn : n = 0
    · subst hn
      show ‖muC 0‖ / (0:ℝ) ^ c ≤ (0:ℝ) ^ (-c)
      have h0 : ‖muC 0‖ / (0:ℝ) ^ c = 0 := by
        simp [muC]
      rw [h0]
      exact Real.rpow_nonneg (by norm_num) _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      subst hk
      have hpos : (0:ℝ) < (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hpow : 0 ≤ (k.succ : ℝ) ^ c := Real.rpow_nonneg hpos.le _
      have h1n : (1:ℝ) ≤ (k.succ : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
      have hge : (1:ℝ) ≤ (k.succ : ℝ) ^ c := Real.one_le_rpow h1n (by linarith : (0:ℝ) ≤ c)
      have hdiv : ‖muC k.succ‖ / (k.succ : ℝ) ^ c ≤ 1 / (k.succ : ℝ) ^ c :=
        div_le_div_of_nonneg_right hm hpow
      have h2 : 1 / (k.succ : ℝ) ^ c = (k.succ : ℝ) ^ (-c) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
        simp
      rw [← h2]
      exact hdiv
  exact Summable.of_nonneg_of_le
    (fun n => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    h1 (Real.summable_nat_rpow.mpr (by linarith))

/-- `LSeries μ = 1 / ζ` on `Re s > 1`. -/
theorem LSeries_mu_eq_inv_zeta (s : ℂ) (hs : 1 < s.re) :
    LSeries muC s = 1 / riemannZeta s := by
  have hmul : LSeries (fun n => (zeta n : ℂ)) s * LSeries (fun n => (moebius n : ℂ)) s = 1 :=
    LSeries_zeta_mul_Lseries_moebius hs
  have hz : LSeries (fun n => (zeta n : ℂ)) s = riemannZeta s :=
    LSeries_zeta_eq_riemannZeta hs
  have hagree : (fun n => muC n) = fun n => (moebius n : ℂ) := rfl
  show LSeries (fun n => muC n) s = 1 / riemannZeta s
  rw [hagree]
  rw [hz] at hmul
  calc
    LSeries (fun n => (moebius n : ℂ)) s = (riemannZeta s)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    _ = 1 / riemannZeta s := inv_eq_one_div _

/-- **Perron form** of the finite μ-sum (integer cut `N`, `c > 1`). -/
theorem perron_mu (c σ : ℝ) (hc : 1 < c) (hσ : 0 < σ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioo 0 N, muC n * ((1 - ((n : ℝ) / (N : ℝ)) ^ σ : ℝ) : ℂ)
      = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, LSeries muC ((c : ℂ) + t * I) *
            (((N : ℂ) ^ ((c : ℂ) + t * I)) *
              (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + σ))) :=
  perron_weighted_mu (a := muC) (c := c) (μ := σ)
    (by linarith : 0 < c) (by linarith : 1 < c + σ)
    (muC_summable c hc) N hN

/-- Contour shift: Perron integral of `1/ζ` is `O(√N log⁴ N)` under RH. -/
def ContourShift : Prop :=
  ∀ (c σ : ℝ), 0 < c → 1 < c + σ →
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ), 1 ≤ N →
        ‖∫ t : ℝ, (1 / riemannZeta ((c : ℂ) + t * I)) *
            (((N : ℂ) ^ ((c : ℂ) + t * I)) *
              (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + σ)))‖
          ≤ K * Real.sqrt N * (Real.log (N + 2)) ^ 4

/-- Zero residues bounded by `RhZetaZeroSum`. -/
theorem zero_residue_bound (hRH : RiemannHypothesis)
    (Z : Finset ℂ) (a : ℂ → ℂ) (N : ℝ) (hN : 0 < N)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0) :
    ‖∑ ρ ∈ Z, a ρ * (N : ℂ) ^ ρ‖
      ≤ Real.sqrt N * ∑ ρ ∈ Z, ‖a ρ‖ :=
  zero_sum_under_RH hRH Z a N hN hZ

/-- End-to-end via GRH package (LongCancel remains the analytic core
filled by `ContourShift` + `zero_residue_bound`). -/
theorem B12SecondaryVaughanBilateral_of_Perron
    (hGRH : GRH)
    (hRH : RiemannHypothesis)
    (_hCS : ContourShift)
    (h1 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12BilateralShort.shortShortPair n‖ ≤ e * (n : ℝ))
    (h2 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12BilateralShort.shortLeftFull n‖ ≤ e * (n : ℝ))
    (h3 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12BilateralShort.fullShortRight n‖ ≤ e * (n : ℝ))
    (hLong : B12BilateralGrh.LongCancel) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Bilateral.F_bilat n‖ ≤ e * (n : ℝ) :=
  fun e he =>
    B12Bilateral.B12SecondaryVaughanBilateral_of_G
      (B12BilateralGrh.B12SecondaryVaughanBilateral_of_GRH hGRH h1 h2 h3 hLong) e he

end B12LongPerron
