import Mathlib

/-!
# L-goldbach-cut-c445b93e5ccf44f59a402485

One-sided Chebyshev bound on `[10^13, 10^14]`:

```
∀ x, 10^13 ≤ x → x ≤ 10^14 → Chebyshev.psi x - x ≤ 0.94 * √x
```

## Feasibility (checked 2026-12-04, before spending compute)

* **New cuts are closed** (`cuts_closed`): cannot split this statement
  into new scored tasks.
* **Constant 0.94 is frozen**; row data only needs `mLo ≥ -94`.
* **RH is not a library theorem**; conditional RH+π (#7488) cannot
  be the final submission.
* Accepted leaves cover only up to `10^11`. Nothing covers this decade.
* **POC (`poc/room_poc.py`)**: naive per-step certificates need
  ~1.75 GB Lean — **rejected by the 2 MiB submit cap**. roomCheck
  math itself passes 100% at full width `w = ⌊0.94√a⌋`.
* **W11b architecture** (shared pattern tree + sparse MicroBox +
  Step chain) fits 2 MiB for `[5·10^9, 10^11]`; Taska94/W11b hard-code
  `top ≤ 10^11`, so this file must carry its own walk for `top = 10^14`.

## Two reductions kept below

1. **Path A — Büthe D12 rows** (`row_bounds_D12_covering`): four
   dyadic `RowBoundOne` rows from Table 1 (M⁻ = −80/−80/−67/−78).
2. **Path B — roomCheck walk** (`walk_one_sided_1e13_1e14`): short
   windows of width `≤ 0.94√a`, endpoint `ψ` upper bounds, composed
   with `RangeBoth`-style transfer. Matches Taska94 `roomCheckUp`.

Open holes are marked; numerics are external (Bonn archive, Arb,
segmented sieves). This file states exactly what Lean must discharge.
-/

open Real

namespace Taskc445b93e5ccf44f59a402485

/-! ### Shared constants (mirror Taska94 `roomCheckUp`) -/

/-- `2 * gridScale` with `gridScale = 2^20`. -/
def twoGS : ℕ := 2097152

/-- `(2 * gridScale * 47)^2` — roomCheck guard constant. -/
def guardConstSq : ℕ := 9715284743028736

/-- Integer room check on the upper side (same algorithm as
`ChebyshevRangeA94d.PsiVariantWalk.roomCheckUp`). -/
def roomCheckUp (a u : ℕ) : Bool :=
  let rhs := twoGS * a
  Bool.or (Nat.ble u rhs)
    (let d := Nat.mul (Nat.sub u rhs) 50
     Nat.ble (Nat.mul d d) (Nat.mul a guardConstSq))

lemma twoGS_eq : (twoGS : ℝ) = 2 * (1048576 : ℝ) := by
  norm_num [twoGS]

lemma guardConstSq_eq : (guardConstSq : ℝ) = (2 * (1048576 : ℝ) * 47) ^ 2 := by
  norm_num [guardConstSq]

/-- Soundness: `roomCheckUp a u = true` → `u/(2·2^20) − a ≤ 0.94√a`. -/
lemma roomCheckUp_sound {a u : ℕ} (h : roomCheckUp a u = true) :
    (u : ℝ) / (2 * (1048576 : ℝ)) - a ≤ 0.94 * Real.sqrt a := by
  have hS : 0 < (2 * (1048576 : ℝ)) := by norm_num
  have hSq := Real.sq_sqrt (Nat.cast_nonneg a)
  unfold roomCheckUp twoGS guardConstSq at h
  obtain h | h := Bool.or_eq_true_iff.mp h
  · have h' := Nat.le_of_ble_eq_true h
    have hu : (u : ℝ) ≤ 2 * 1048576 * a := by
      simpa [Nat.mul_eq] using (show u ≤ 2 * 1048576 * a from h')
    have hu' : (u : ℝ) / (2 * 1048576) ≤ a :=
      (div_le_iff₀ hS).mpr (by linarith only [hu])
    have hh := Real.sqrt_nonneg (a : ℝ)
    linarith
  · have hh := Nat.le_of_ble_eq_true h
    by_cases hle : u ≤ 2 * 1048576 * a
    · have hu : (u : ℝ) ≤ 2 * 1048576 * a := by
        simpa [Nat.mul_eq] using (show u ≤ 2 * 1048576 * a from hle)
      have hu' : (u : ℝ) / (2 * 1048576) ≤ a :=
        (div_le_iff₀ hS).mpr (by linarith only [hu])
      have := Real.sqrt_nonneg (a : ℝ)
      linarith
    · have hh' : ((u - 2 * 1048576 * a) * 50) ^ 2 ≤ a * guardConstSq := by
        unfold guardConstSq
        rw [pow_two]
        simpa [Nat.mul_eq, Nat.sub_eq] using hh
      have hu : ((((u - 2 * 1048576 * a : ℕ) : ℝ) * 50) ^ 2) ≤
          a * (2 * (1048576 : ℝ) * 47) ^ 2 := by
        rw [← guardConstSq_eq]
        exact_mod_cast hh'
      rw [Nat.cast_sub (le_of_not_ge hle)] at hu
      push_cast at hu
      have hs0 := Real.sqrt_nonneg (a : ℝ)
      have h1 : (u - 2 * (1048576 : ℝ) * a) * 50 ≤
          (2 * 1048576 * 47) * Real.sqrt a := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
        nlinarith only [hu, congrArg (fun y : ℝ => y * (2 * 1048576 * 47) ^ 2) hSq]
      rw [sub_le_iff_le_add, div_le_iff₀ hS]
      linarith only [h1]

/-! ### One-sided short-window transfer (#7488) -/

/-- If `U` upper-bounds `ψ b` and `U ≤ a + 0.94√a`, then
`ψ x − x ≤ 0.94√x` on all of `[a,b]`. -/
lemma one_sided_of_endpoint {a b U : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hU : Chebyshev.psi b ≤ U)
    (hroom : U ≤ a + 0.94 * Real.sqrt a)
    {x : ℝ} (hx : a ≤ x) (hx' : x ≤ b) :
    Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x := by
  have hpsi : Chebyshev.psi x ≤ U :=
    le_trans (Chebyshev.psi_mono hx') hU
  have hsqrt_mono : Real.sqrt a ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (le_trans ha hx)
  have hroom_x : U ≤ x + 0.94 * Real.sqrt x := by
    linarith
  linarith

/-- Scaled room identity: `U ≤ t(a + 0.94√a)` ↔ `50(U − t a) ≤ 47 t √a`
when `t a ≤ U`, `0 < t`, `0 ≤ a`. -/
lemma room_scaled_le (t a U : ℝ) (ht : 0 < t) (ha : 0 ≤ a)
    (hU : t * a ≤ U) :
    U ≤ t * (a + 0.94 * Real.sqrt a)
      ↔ 50 * (U - t * a) ≤ 47 * t * Real.sqrt a := by
  have hd : 0 ≤ U - t * a := sub_nonneg.mpr hU
  have h094 : (0.94 : ℝ) = 47 / 50 := by norm_num
  constructor
  · intro h
    have h4 : U - t * a ≤ 0.94 * t * Real.sqrt a := by
      calc U - t * a
          ≤ t * (a + 0.94 * Real.sqrt a) - t * a := by linarith
        _ = 0.94 * t * Real.sqrt a := by ring
    rw [h094] at h4
    have h5 : 50 * (U - t * a) ≤ 50 * ((47 / 50) * t * Real.sqrt a) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : (50 : ℝ) * ((47 / 50) * t * Real.sqrt a) =
        47 * t * Real.sqrt a := by ring
    rw [h6] at h5
    exact h5
  · intro h
    have h4 : U - t * a ≤ 0.94 * t * Real.sqrt a := by
      have h5 : 50 * (U - t * a) ≤ 47 * t * Real.sqrt a := h
      have h6 : U - t * a ≤ (47 * t * Real.sqrt a) / 50 := by
        rw [le_div_iff (by norm_num : (0 : ℝ) < 50)]
        exact h5
      have h7 : (47 * t * Real.sqrt a) / 50 =
          (47 / 50) * t * Real.sqrt a := by ring
      rw [h7] at h6
      rw [h094]
      exact h6
    calc U = t * a + (U - t * a) := by ring
      _ ≤ t * a + 0.94 * t * Real.sqrt a := by linarith
      _ = t * (a + 0.94 * Real.sqrt a) := by ring

/-! ### Path A — Büthe D12 rows -/

/-- One-sided row bound in hundredths: on `[x, 2x]`,
`(t − ψ t)/√t ≥ mLo/100`. -/
def RowBoundOne (x : ℝ) (mLo : ℤ) : Prop :=
  ∀ t : ℝ, x ≤ t → t ≤ 2 * x →
    (mLo : ℝ) / 100 ≤ (t - Chebyshev.psi t) / Real.sqrt t

/-- From a row with `mLo ≥ -94` to the frozen one-sided conclusion. -/
lemma one_sided_of_row {x mLo : ℝ} (hrow : RowBoundOne x mLo)
    (hlo : -94 ≤ mLo) {t : ℝ} (hx : x ≤ t) (ht : t ≤ 2 * x) (hpos : 0 < t) :
    Chebyshev.psi t - t ≤ 0.94 * Real.sqrt t := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
  have h1 := hrow t hx ht
  have h2 : -(0.94 : ℝ) ≤ (t - Chebyshev.psi t) / Real.sqrt t := by
    linarith
  have h3 : Chebyshev.psi t - t ≤ 0.94 * Real.sqrt t := by
    have h4 : (Chebyshev.psi t - t) / Real.sqrt t ≤ 0.94 := by
      have h5 : (Chebyshev.psi t - t) / Real.sqrt t =
          -((t - Chebyshev.psi t) / Real.sqrt t) := by
        ring
      rw [h5]
      linarith
    rw [div_le_iff₀ hsqrt] at h4
    linarith
  exact h3

/-- D12 dyadic blocks meeting `[10^13, 10^14]`, with Büthe Table 1 `M⁻`. -/
def d12Left : ℕ → ℕ
  | 3 => (8 : ℕ) * 10 ^ 12
  | 4 => (16 : ℕ) * 10 ^ 12
  | 5 => (32 : ℕ) * 10 ^ 12
  | 6 => (64 : ℕ) * 10 ^ 12
  | _ => 0

def d12MLo : ℕ → ℤ
  | 3 => -80
  | 4 => -80
  | 5 => -67
  | 6 => -78
  | _ => 0

lemma d12_mlo_ge_neg94 (i : ℕ) (hi : i ∈ ({3, 4, 5, 6} : Finset ℕ)) :
    -94 ≤ d12MLo i := by
  fin_cases hi <;> norm_num

/-- **Open hole (Path A).** Four D12 row bounds (Büthe enclosure). -/
lemma row_bounds_D12_covering :
    ∀ i ∈ ({3, 4, 5, 6} : Finset ℕ),
      RowBoundOne ((d12Left i : ℝ)) (d12MLo i : ℝ) := by
  sorry

/-- Four certified D12 rows cover the frozen statement. -/
lemma of_row_bounds :
    (∀ i ∈ ({3, 4, 5, 6} : Finset ℕ),
      RowBoundOne ((d12Left i : ℝ)) (d12MLo i : ℝ)) →
    ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1 := by
  intro hrows x hx10 hx14
  have hpos : 0 < x1 := lt_of_lt_of_le (by norm_num) hx10
  by_cases h3 : x1 < (16 : ℝ) * 10 ^ 12
  · have hx : (8 : ℝ) * 10 ^ 12 ≤ x1 := le_trans (by norm_num) hx10
    have h2x : x1 ≤ 2 * ((8 : ℝ) * 10 ^ 12) := by
      have : (16 : ℝ) * 10 ^ 12 = 2 * ((8 : ℝ) * 10 ^ 12) := by ring
      linarith
    exact one_sided_of_row (hrows 3 (by decide)) (d12_mlo_ge_neg94 3 (by decide))
      hx h2x hpos
  · by_cases h4 : x1 < (32 : ℝ) * 10 ^ 12
    · have hx : (16 : ℝ) * 10 ^ 12 ≤ x1 := by linarith
      have h2x : x1 ≤ 2 * ((16 : ℝ) * 10 ^ 12) := by
        have : (32 : ℝ) * 10 ^ 12 = 2 * ((16 : ℝ) * 10 ^ 12) := by ring
        linarith
      exact one_sided_of_row (hrows 4 (by decide)) (d12_mlo_ge_neg94 4 (by decide))
        hx h2x hpos
    · by_cases h5 : x1 < (64 : ℝ) * 10 ^ 12
      · have hx : (32 : ℝ) * 10 ^ 12 ≤ x1 := by linarith
        have h2x : x1 ≤ 2 * ((32 : ℝ) * 10 ^ 12) := by
          have : (64 : ℝ) * 10 ^ 12 = 2 * ((32 : ℝ) * 10 ^ 12) := by ring
          linarith
        exact one_sided_of_row (hrows 5 (by decide)) (d12_mlo_ge_neg94 5 (by decide))
          hx h2x hpos
      · have hx : (64 : ℝ) * 10 ^ 12 ≤ x1 := by linarith
        have h2x : x1 ≤ 2 * ((64 : ℝ) * 10 ^ 12) := by
          have h14 : x1 ≤ (10 : ℝ) ^ (14 : ℕ) := hx14
          have h128 : (10 : ℝ) ^ (14 : ℕ) ≤ (128 : ℝ) * 10 ^ 12 := by norm_num
          have h64 : (64 : ℝ) * 10 ^ 12 * 2 = (128 : ℝ) * 10 ^ 12 := by ring
          linarith
        exact one_sided_of_row (hrows 6 (by decide)) (d12_mlo_ge_neg94 6 (by decide))
          hx h2x hpos

/-! ### Path B — roomCheck walk (W11b-style, one-sided) -/

/-- One-sided range property on natural endpoints (weaker than
Taska94 `RangeBoth`, which is two-sided). -/
def OneSidedRange (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
    Chebyshev.psi x - x ≤ 0.94 * Real.sqrt x

lemma OneSidedRange.comp {a b c : ℕ}
    (h : OneSidedRange a b) (g : OneSidedRange b c) :
    OneSidedRange a c := by
  intro x hx hy
  by_cases hh : x ≤ (b : ℝ)
  · exact h x hx hh
  · exact g x (le_of_not_ge hh) hy

/-- Single window: `roomCheckUp` + `ψ b` upper bound ⇒ `OneSidedRange a b`.
Uses `roomCheckUp_sound` for the room inequality. -/
lemma one_sided_of_room {a b u : ℕ}
    (ha : (0 : ℕ) ≤ a) (hab : a ≤ b)
    (hpsi : Chebyshev.psi (b : ℝ) ≤ (u : ℝ) / (2 * (1048576 : ℝ)))
    (hroom : roomCheckUp a u = true) :
    OneSidedRange a b := by
  have hroom' := roomCheckUp_sound hroom
  intro x hx hy
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hU : Chebyshev.psi (b : ℝ) ≤ (u : ℝ) / (2 * (1048576 : ℝ)) := hpsi
  -- U := u/(2*1048576); room: U - a ≤ 0.94√a
  refine one_sided_of_endpoint ha0 (Nat.cast_le.mpr hab) hU ?_ hx hy
  linarith

/-- **Open hole (Path B).** Seed: certified `ψ` bounds at `a = 10^13`
sufficient to start the roomCheck walk (anchor dual-state). -/
lemma seed_1e13 :
    ∃ U : ℕ,
      Chebyshev.psi ((10 : ℕ) ^ 13 : ℝ) ≤ (U : ℝ) / (2 * (1048576 : ℝ))
      ∧ roomCheckUp ((10 : ℕ) ^ 13) U = true := by
  sorry

/-- **Open hole (Path B).** The walk: compose `one_sided_of_room`
windows of width `≤ ⌊0.94√a⌋` from `10^13` to `10^14`.
POC: ~1.45e7 windows if stored explicitly — must use shared
patterns + sparse MicroBox (W11b style), not one lemma per step. -/
lemma walk_one_sided_1e13_1e14 :
    OneSidedRange ((10 : ℕ) ^ 13) ((10 : ℕ) ^ 14) := by
  sorry

lemma walk_imp_frozen :
    OneSidedRange ((10 : ℕ) ^ 13) ((10 : ℕ) ^ 14) →
    ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1 := by
  intro h x hx10 hx14
  exact h x (by exact_mod_cast hx10) (by exact_mod_cast hx14)

end Taskc445b93e5ccf44f59a402485

/-- Frozen statement of `L-goldbach-cut-c445b93e5ccf44f59a402485`. -/
theorem Conjectures.Cuts.Taskc445b93e5ccf44f59a402485 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1) := by
  intro x1 hx10 hx14
  -- Prefer Path B once the walk is certified; Path A remains fallback.
  exact Taskc445b93e5ccf44f59a402485.walk_imp_frozen
    (Taskc445b93e5ccf44f59a402485.walk_one_sided_1e13_1e14) x1 hx10 hx14
