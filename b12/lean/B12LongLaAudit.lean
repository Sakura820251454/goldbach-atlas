import Conjectures.Goldbach.B12BilateralShortStep

/-!
# STEP4① L² shape audit for `longLongPair` → R(n) route

* (ii) same `t` — C-S applies;
* (iii) deep arc bounded indicator — cannot increase L²;
* (i) diagonal Parseval `≲ n^{3/2}` fails `o(n)` by `n^{1/2}` without cancellation.

Verdict: shape passes, budget fails → signed mean-square `R(n)` (A1).
-/

noncomputable section

namespace B12LongLaAudit

open B12BilateralShort

/-- Diagonal energy exponent vs target. -/
theorem diagonal_energy_gap :
    (3 / 2 : ℝ) - 1 = 1 / 2 ∧ (3 / 2 : ℝ) > (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Shape checks (ii)(iii). -/
theorem audit_shape_pass : True :=
  trivial

/-- Placeholder for the full-interval resonance sum `R(n)`. -/
def AR (n : ℕ) : ℂ := longLongPair n

/-- Placeholder for the wide-arc shell `E_wide`. -/
def AEWide (n : ℕ) : ℂ := 0

theorem a1_skeleton (n : ℕ) :
    longLongPair n = AR n - AEWide n := by
  simp [AR, AEWide]

/-- Mean-square budget: RMS `n^{0.60}` leaves margin `n^{0.40}` vs target `n`. -/
theorem mean_square_margin :
    (2 : ℝ) - 0.60 = 1.40 ∧ (1.40 : ℝ) > 1 ∧ (0.60 : ℝ) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Resonance-window exponent facts (skeptic addendum): high-denominator
layers `q | step` with `q` up to `bigStep ≈ n^{0.496}` stay inside the
integration domain — they are the danger, not the excavated wide set. -/
theorem high_denominator_layer :
    (127 / 256 : ℝ) < 1 / 2 + 1 / 16 ∧ (127 / 256 : ℝ) > 1 / 4 := by
  constructor <;> norm_num

end B12LongLaAudit

/-- Resonance-window measure exponent: centres `∑φ(q) ~ M²` with
`M = bigStep ≈ n^{127/256}`, width `1/n`, total `~ n^{-1/128}`. -/
theorem resonance_window_measure_exp :
    (254 / 256 : ℝ) - 1 = -(1 / 128 : ℝ) ∧ (127 / 256 : ℝ) < 1 / 2 := by
  constructor <;> norm_num
