import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8

theorem Conjectures.Cuts.Task0591a6f08ab0a403450af054 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hlo hhi
  by_cases h8 : x ≤ (10 : ℝ)^8
  · exact Conjectures.Cuts.Task7297637066adea8289a754b2 x hlo h8
  · exact (Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 x (le_of_not_ge h8) hhi).1
