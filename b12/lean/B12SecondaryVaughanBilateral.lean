import Mathlib

theorem Conjectures.Goldbach.B12SecondaryVaughanBilateral :
    (by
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
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := ArithmeticFunction.zeta
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (R n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  sorry
