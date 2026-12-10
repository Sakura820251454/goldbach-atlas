import Mathlib
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/-!
Proof of `L-goldbach-cut-7aebf8488cf942446345e284`.

q ≡ 2 (mod 4) layer on 10^11 ≤ n ≤ 10^12 with bound 4 √n + log n.
Reduction matches the accepted module `Task6fbd0269e655c6778d9e1985` (`even_layer`):
write q = 2 m with m odd, transfer by `Task337d615f` (log n), totients agree,
and it remains to bound the odd modulus m by 4 √n on this window.

Odd-modulus row certificates currently stop near 10^10
(`Task905e59908c9f54d37df87e29`, `Taskbffb98889c11e8449d94730c`);
the high window still needs those rows (or an equivalent zero-table input).
-/

/-- Odd moduli `3 ≤ m ≤ 52` on `[10^11, 10^12]`: bound `4 √n`.
    TODO(high-window): replace with verified row certificates covering this range
    (premises `L-goldbach-cut-6f9c96a742cea02671ada649` / `L-goldbach-cut-2ad0eab4fc1ead57a1ac07f4`). -/
private theorem odd_high (m a n : ℕ) (h3 : 3 ≤ m) (h52 : m ≤ 52) (ho : Odd m) (ham : a < m)
    (hcop : a.Coprime m) (hlo : (10 : ℕ) ^ (11 : ℕ) ≤ n) (hhi : n ≤ (10 : ℕ) ^ (12 : ℕ)) :
    |∑ k ∈ Finset.range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (m.totient : ℝ)| ≤ (4 : ℝ) * √(n : ℝ) := by
  sorry

/-- Moduli `q = 2 m` with `m` odd on `[10^11, 10^12]`. -/
private theorem even_layer (q a n : ℕ) (h3 : 3 ≤ q) (h105 : q ≤ 105) (he : Even q)
    (h4 : ¬ (4 : ℕ) ∣ q) (haq : a < q) (hcop : a.Coprime q)
    (hlo : (10 : ℕ) ^ (11 : ℕ) ≤ n) (hhi : n ≤ (10 : ℕ) ^ (12 : ℕ)) :
    |∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (q.totient : ℝ)| ≤ (4 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by omega⟩
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exact absurd ⟨k, by omega⟩ h4
    · exact h
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hmodd
    omega
  have hm52 : m ≤ 52 := by omega
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have h2 : 2 ∣ Nat.gcd a (2 * m) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, rfl⟩
      rw [hcop] at h2
      omega
    · exact h
  have hcopm : (a % m).Coprime m := by
    have ham : a.Coprime m := Nat.Coprime.coprime_mul_left_right hcop
    unfold Nat.Coprime at ham ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ham
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have hB := odd_high m (a % m) n hm3 hm52 hmodd hlt hcopm hlo hhi
  rw [Nat.mod_mod] at hB
  have hA := Conjectures.Cuts.Task337d615f8aa953b0dd273b3b m a n hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le
    (∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k)
    (∑ k ∈ Finset.range (n + 1) with k % m = a % m, ArithmeticFunction.vonMangoldt k)
    ((n : ℝ) / (m.totient : ℝ))
  linarith

theorem Conjectures.Cuts.Task7aebf8488cf942446345e284 :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a n h3 h105 he h4 haq hcop hlo hhi
  exact even_layer q a n h3 h105 he h4 haq hcop hlo hhi
