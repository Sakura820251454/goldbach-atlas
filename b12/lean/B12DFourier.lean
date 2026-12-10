import Conjectures.Goldbach.B12StructureB

/-!
# STEP4⑦b `d(n)` Fourier building blocks

Two-mode heterodyne: `∫ a·mode j · b·mode k ·mode (−n) = [j+k=n]·a·b`.
Wave-as-mode-sum and full double-sum identity follow once these compile.
-/

set_option maxHeartbeats 400000 in

noncomputable section

namespace B12DFourier

open Finset MeasureTheory Complex B12BilateralShort B12TypeI B12StructureB
open DyadicMixedB3ShortStep DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4Fourier

/-- Modes multiply to the summed frequency. -/
theorem mode_mul (j k : ℤ) (t : ℝ) : mode j t * mode k t = mode (j + k) t := by
  unfold mode frequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Side-window: `upper n (1,u) = n / (1*u) = n/u`. -/
theorem window_edges_form (n u : ℕ) :
    B12TypeI.upper n (1, u) = n / u := by
  unfold B12TypeI.upper B12TypeI.step
  simp

/-- Wave = finite sum of integer modes (heterodyne Fourier form). -/
theorem wave_mode (u l r : ℕ) (t : ℝ) :
    wave u l r t = ∑ h ∈ Finset.Ioc l r, mode ((u * h : ℕ) : ℤ) t := by
  unfold wave
  apply Finset.sum_congr rfl
  intro h _
  unfold mode frequency phase
  congr 1
  push_cast
  ring

/-- **d(n) two-mode block.** -/
theorem dCoeff_two_modes (n j k : ℤ) (a b : ℂ) :
    (∫ t in (0:ℝ)..1, (a * mode j t) * (b * mode k t) * mode (-n) t)
      = if j + k = n then a * b else 0 := by
  have hmul : ∀ t : ℝ, (a * mode j t) * (b * mode k t) * mode (-n) t
      = (a * b) * mode (j + k - n) t := by
    intro t
    have h1 : mode j t * mode k t = mode (j + k) t := mode_mul j k t
    have hidx : (j + k) + (-n) = j + k - n := by ring
    have h2 : mode (j + k) t * mode (-n) t = mode (j + k - n) t := by
      rw [mode_mul (j + k) (-n)]
      congr 1
    calc
      (a * mode j t) * (b * mode k t) * mode (-n) t
          = a * b * (mode j t * mode k t) * mode (-n) t := by ring
      _ = a * b * (mode (j + k) t * mode (-n) t) := by
        rw [h1]
        ring
      _ = a * b * mode (j + k - n) t := by rw [h2]
  have hint : IntervalIntegrable (fun t => mode (j + k - n) t) volume 0 1 :=
    (continuous_mode _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t => (a * b) * mode (j + k - n) t) volume 0 1 :=
    hint.const_mul _
  rw [intervalIntegral.integral_congr (fun t _ => hmul t)]
  rw [intervalIntegral.integral_const_mul]
  rw [mode_orthogonal (j + k - n)]
  by_cases h : j + k = n
  · subst h
    simp
  · have hne : j + k - n ≠ 0 := fun h0 => h (by linarith)
    simp [h, hne]

/-- Negative-natural twist is the corresponding integer mode. -/
theorem phase_neg_mode (n : ℕ) (t : ℝ) :
    phase (-(n:ℝ) * t) = mode (-(n:ℤ)) t := by
  unfold phase mode frequency
  congr 1
  push_cast
  ring

/-- **d(n) two-wave block.** Product of two waves against the twist
integrates to the double mode sum on frequency pairs summing to `n`.

STEP5b open item: expand `wave = ∑ mode`, push the finite double sum
through the integral, apply `dCoeff_two_modes`. -/
theorem dCoeff_two_waves (n u₁ l₁ r₁ u₂ l₂ r₂ : ℕ) (a b : ℂ) :
    (∫ t in (0:ℝ)..1,
      (a * wave u₁ l₁ r₁ t) * (b * wave u₂ l₂ r₂ t) * phase (-(n:ℝ) * t))
    = ∑ h ∈ Finset.Ioc l₁ r₁, ∑ k ∈ Finset.Ioc l₂ r₂,
        if (u₁ * h + u₂ * k = n) then a * b else 0 := by
  have hpoint : ∀ t : ℝ,
      (a * wave u₁ l₁ r₁ t) * (b * wave u₂ l₂ r₂ t) * phase (-(n:ℝ) * t)
      = ∑ h ∈ Finset.Ioc l₁ r₁, ∑ k ∈ Finset.Ioc l₂ r₂,
          ((a * mode ((u₁ * h : ℕ) : ℤ) t) *
            (b * mode ((u₂ * k : ℕ) : ℤ) t) *
            mode (-(n:ℤ)) t) := by
    intro t
    rw [phase_neg_mode, wave_mode, wave_mode]
    have h1 :
        (a * ∑ h ∈ Finset.Ioc l₁ r₁, mode ((u₁ * h : ℕ) : ℤ) t) *
          (b * ∑ k ∈ Finset.Ioc l₂ r₂, mode ((u₂ * k : ℕ) : ℤ) t) *
          mode (-(n:ℤ)) t
        = a * b *
            (∑ h ∈ Finset.Ioc l₁ r₁, mode ((u₁ * h : ℕ) : ℤ) t) *
            (∑ k ∈ Finset.Ioc l₂ r₂, mode ((u₂ * k : ℕ) : ℤ) t) *
            mode (-(n:ℤ)) t := by
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [h1]
    have h2 :
        a * b *
            (∑ h ∈ Finset.Ioc l₁ r₁, mode ((u₁ * h : ℕ) : ℤ) t) *
            (∑ k ∈ Finset.Ioc l₂ r₂, mode ((u₂ * k : ℕ) : ℤ) t) *
            mode (-(n:ℤ)) t
        = a * b *
            ((∑ h ∈ Finset.Ioc l₁ r₁, mode ((u₁ * h : ℕ) : ℤ) t) *
             (∑ k ∈ Finset.Ioc l₂ r₂, mode ((u₂ * k : ℕ) : ℤ) t)) *
            mode (-(n:ℤ)) t := by
      simp [mul_assoc]
    rw [h2, Finset.sum_mul_sum]
    have h3 :
        a * b *
            (∑ h ∈ Finset.Ioc l₁ r₁, ∑ k ∈ Finset.Ioc l₂ r₂,
              mode ((u₁ * h : ℕ) : ℤ) t * mode ((u₂ * k : ℕ) : ℤ) t) *
            mode (-(n:ℤ)) t
        = ∑ h ∈ Finset.Ioc l₁ r₁, ∑ k ∈ Finset.Ioc l₂ r₂,
            a * b *
              (mode ((u₁ * h : ℕ) : ℤ) t * mode ((u₂ * k : ℕ) : ℤ) t) *
            mode (-(n:ℤ)) t := by
      simp only [Finset.mul_sum, mul_assoc, mul_comm]
    rw [h3]
    refine Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hpoint t)]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hterm := dCoeff_two_modes
        ((n : ℕ) : ℤ) ((u₁ * h : ℕ) : ℤ) ((u₂ * k : ℕ) : ℤ) a b
      rw [hterm]
      by_cases heq : u₁ * h + u₂ * k = n
      · subst heq
        simp
      · have hneL : ¬((u₁ * h : ℕ) : ℤ) + ((u₂ * k : ℕ) : ℤ) = (n : ℤ) := by
          intro hcon
          apply heq
          have hcast : ((u₁ * h + u₂ * k : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
            rw [Nat.cast_add]
            exact hcon
          exact_mod_cast hcast
        rw [if_neg hneL, if_neg heq]
    · intro k _
      exact (((continuous_const.mul (continuous_mode ((u₁ * h : ℕ) : ℤ))).mul
        (continuous_const.mul (continuous_mode ((u₂ * k : ℕ) : ℤ)))).mul
        (continuous_mode (-(n:ℤ)))).intervalIntegrable 0 1
  · intro h _
    have hsum : IntervalIntegrable
        (∑ k ∈ Finset.Ioc l₂ r₂, fun x : ℝ =>
          ((a * mode ((u₁ * h : ℕ) : ℤ) x) *
            (b * mode ((u₂ * k : ℕ) : ℤ) x) *
            mode (-(n:ℤ)) x)) volume 0 1 :=
      IntervalIntegrable.sum _ fun k _ =>
        (((continuous_const.mul (continuous_mode ((u₁ * h : ℕ) : ℤ))).mul
          (continuous_const.mul (continuous_mode ((u₂ * k : ℕ) : ℤ)))).mul
          (continuous_mode (-(n:ℤ)))).intervalIntegrable 0 1
    have heqf : (fun x : ℝ => ∑ k ∈ Finset.Ioc l₂ r₂,
          ((a * mode ((u₁ * h : ℕ) : ℤ) x) *
            (b * mode ((u₂ * k : ℕ) : ℤ) x) *
            mode (-(n:ℤ)) x))
        = (∑ k ∈ Finset.Ioc l₂ r₂, fun x : ℝ =>
          ((a * mode ((u₁ * h : ℕ) : ℤ) x) *
            (b * mode ((u₂ * k : ℕ) : ℤ) x) *
            mode (-(n:ℤ)) x)) := by
      funext x
      simp
    rw [heqf]
    exact hsum

end B12DFourier
