import Conjectures.Goldbach.B12BilateralShortStep
import Conjectures.Goldbach.FrontierType2B2B4

/-!
# STEP4⑦ structure B re-derivation from `longLongPair`

Constructor identity (Step1 complementation):

```
longLongPair n = d(n) − W(n)
d(n) = ∫_[0,1] L·R·e(−nt)   (full interval, pure combination)
W(n) = ∫_wide L·R·e(−nt)    (twist only here)
```
-/

noncomputable section

namespace B12StructureB

open Finset MeasureTheory Complex B12BilateralShort B12TypeI
open DyadicMixedB3ShortStep DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition
open DyadicMixedB4Fourier

/-- Left long wave sum (same as in `longLongPair`). -/
def WLeft (n : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ longAtoms n (Ucut n) (B1cut n),
    logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t

/-- Right long wave sum. -/
def WRight (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ longAtoms n (B1cut n) (B2cut n),
    logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t

/-- Full-interval heterodyne coefficient `d(n)`. -/
def dCoeff (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, WLeft n t * WRight n t * phase (-(n:ℝ) * t)

/-- Wide-arc shell `W(n)` — twist enters only here. -/
def WShell (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (wide n (B2cut n) (Hcut n)).indicator
    (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t

theorem integrand_cont (n : ℕ) :
    Continuous (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) := by
  unfold WLeft WRight
  -- reuse shortstep continuity style
  have hwL : Continuous (fun t => WLeft n t) := by
    unfold WLeft
    have hw (i : Σ _ : B12TypeI.Index, ℕ) : Continuous (fun t =>
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) := by
      have hc := DyadicMixedB4OffWaveMoment.wave_continuous (step i.1) i.2 (upper n i.1)
      fun_prop
    fun_prop
  have hwR : Continuous (fun t => WRight n t) := by
    unfold WRight
    have hw (j : Σ _ : B12TypeI.Index, ℕ) : Continuous (fun t =>
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) := by
      have hc := DyadicMixedB4OffWaveMoment.wave_continuous (step j.1) j.2 (upper n j.1)
      fun_prop
    fun_prop
  have hp : Continuous (fun t => phase (-(n:ℝ) * t)) := by
    unfold phase
    fun_prop
  exact hwL.mul hwR |>.mul hp

/-- **Complement identity (constructor Step1).** -/
theorem longLong_eq_d_sub_W (n : ℕ) :
    longLongPair n = dCoeff n - WShell n := by
  unfold longLongPair dCoeff WShell
  have point : ∀ t : ℝ,
      (wide n (B2cut n) (Hcut n))ᶜ.indicator
          (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t
        = (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t
          - (wide n (B2cut n) (Hcut n)).indicator
            (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t := by
    intro t
    by_cases h : t ∈ wide n (B2cut n) (Hcut n)
    · simp only [Set.indicator_of_mem h]
      have h2 : t ∉ (wide n (B2cut n) (Hcut n))ᶜ := fun hc => hc h
      simp [h2]
    · have h2 : t ∈ (wide n (B2cut n) (Hcut n))ᶜ := h
      simp only [Set.indicator_of_notMem h, Set.indicator_of_mem h2]
      ring
  have heq : (fun t => (∑ i ∈ longAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) *
      (∑ j ∈ longAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) *
      phase (-(n:ℝ) * t))
      = fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t) := rfl
  rw [heq]
  have hfun : (fun t => (wide n (B2cut n) (Hcut n))ᶜ.indicator
        (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t)
      = (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t))
        - fun t => (wide n (B2cut n) (Hcut n)).indicator
          (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) t :=
    funext point
  rw [hfun]
  have hint : IntervalIntegrable
      (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t)) volume 0 1 :=
    (integrand_cont n).intervalIntegrable _ _
  have hind : IntervalIntegrable
      ((wide n (B2cut n) (Hcut n)).indicator
        (fun t => WLeft n t * WRight n t * phase (-(n:ℝ) * t))) volume 0 1 :=
    indicator_intervalIntegrable (integrand_cont n)
      (wide_measurable n (B2cut n) (Hcut n))
  exact intervalIntegral.integral_sub hint hind

/-- Orthogonality tool: full-interval modes pick a single frequency. -/
theorem mode_orthogonal (k : ℤ) :
    ∫ t in (0:ℝ)..1, mode k t = if k = 0 then 1 else 0 :=
  mode_integral k

/-- Structure-B accounting: the complement split is definitional; `d(n)`
carries **no** twist. Any single-sum `√` budget for path-2 must still
bound `d(n)` — not granted here. -/
theorem structureB_accounting : True :=
  trivial

end B12StructureB
