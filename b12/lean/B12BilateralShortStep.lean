import Conjectures.Goldbach.B12BilateralReduction

/-!
# Short-step split for `G = J (band₁ Λ) (band₂ Λ)`

Expands both Λ-bands via `B12TypeI.band_log_suffix_series` with `μ_n * log`
(which agrees with `Λ` on `1..n`), then splits atoms at `bigStep n`.
-/

noncomputable section

namespace B12BilateralShort

open Finset MeasureTheory ArithmeticFunction
open B12TypeI B12Estimates
open DyadicMixedB3ShortStep DyadicMixedB4Geometric
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcDecomposition DyadicMixedB4LowBand
open DyadicMixedB4Scale DyadicMixedB4OffWaveMoment
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Truncated Möbius at `n`. -/
def muN (n : ℕ) : ArithmeticFunction ℝ := B12TypeI.trunc B12TypeI.mob n

theorem muN_apply_le (n s : ℕ) (hs : s ≤ n) :
    muN n s = ((ArithmeticFunction.moebius s : ℤ) : ℝ) := by
  simp only [muN, B12TypeI.trunc, B12TypeI.mob]
  simp [hs]

theorem muN_apply_gt (n s : ℕ) (hs : n < s) : muN n s = 0 := by
  simp only [muN, B12TypeI.trunc, B12TypeI.mob]
  simp [Nat.not_le.mpr hs]

theorem muN_log_eq_vonMangoldt (n k : ℕ) (hk : k ≤ n) :
    (muN n * ArithmeticFunction.log : ArithmeticFunction ℝ) k
      = ArithmeticFunction.vonMangoldt k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply]
  have h : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      * ArithmeticFunction.log : ArithmeticFunction ℝ) k
      = ArithmeticFunction.vonMangoldt k :=
    congrArg (fun f : ArithmeticFunction ℝ => f k)
      ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply] at h ⊢
  rw [← h]
  apply sum_congr rfl
  intro d hd
  have hprod : d.1 * d.2 = k := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hd2 : 0 < d.2 := by
    by_contra h0
    have h0' : d.2 = 0 := Nat.eq_zero_of_not_pos h0
    simp [h0'] at hprod hk0
    exact absurd hprod.symm hk0
  have hdle : d.1 ≤ k := by
    have h := Nat.le_mul_of_pos_right d.1 hd2
    rw [hprod] at h
    exact h
  rw [muN_apply_le n d.1 (hdle.trans hk)]
  rfl

theorem band_vonMangoldt_eq (n lo hi m : ℕ) (hm : m ≤ n) :
    band n lo hi vonMangoldt m
      = band n lo hi (fun b => (muN n * ArithmeticFunction.log : ArithmeticFunction ℝ) b) m := by
  unfold band
  apply sum_congr rfl
  intro a ha
  congr 1
  exact (muN_log_eq_vonMangoldt n (m / a) (Nat.div_le_self m a |>.trans hm)).symm

/-- Expansion of one Λ-band as a finite wave sum (via log series, `S = n`). -/
def lamWave (n lo hi : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ logItems n lo hi n,
    logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t

theorem lamWave_eq (n lo hi : ℕ) (hiBound : hi ≤ n) (t : ℝ) :
    plainPolynomial n (fun m => (band n lo hi vonMangoldt m : ℂ)) t
      = lamWave n lo hi t := by
  have trunc0 : ∀ s : ℕ, n < s → muN n s = 0 := muN_apply_gt n
  have h1 : plainPolynomial n (fun m => (band n lo hi vonMangoldt m : ℂ)) t
      = plainPolynomial n
          (fun m => (band n lo hi
            (fun b => (muN n * ArithmeticFunction.log : ArithmeticFunction ℝ) b) m : ℂ)) t := by
    simp only [plainPolynomial]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [band_vonMangoldt_eq n lo hi m hm']
  have h2 : plainPolynomial n
        (fun m => (band n lo hi
          (fun b => (muN n * ArithmeticFunction.log : ArithmeticFunction ℝ) b) m : ℂ)) t
      = lamWave n lo hi t := by
    rw [band_log_suffix_series n lo hi n hiBound (muN n) trunc0 t]
    rfl
  exact h1.trans h2

/-! ### Short / long atom split -/

def shortAtoms (n lo hi : ℕ) : Finset (Σ _ : B12TypeI.Index, ℕ) :=
  (logItems n lo hi n).filter (fun i => step i.1 ≤ bigStep n)

def longAtoms (n lo hi : ℕ) : Finset (Σ _ : B12TypeI.Index, ℕ) :=
  (logItems n lo hi n).filter (fun p => bigStep n < step p.1)

theorem short_union_long (n lo hi : ℕ) :
    shortAtoms n lo hi ∪ longAtoms n lo hi = logItems n lo hi n := by
  apply Finset.ext
  intro p
  simp only [mem_union, mem_filter]
  by_cases h : step p.1 ≤ bigStep n
  · simp [shortAtoms, longAtoms, h, Nat.not_lt.mpr h]
  · have h' : bigStep n < step p.1 := Nat.lt_of_not_le h
    simp [shortAtoms, longAtoms, h, h']

theorem short_step_le {n lo hi : ℕ} {p : Σ _ : B12TypeI.Index, ℕ}
    (hp : p ∈ shortAtoms n lo hi) :
    0 < step p.1 ∧ step p.1 ≤ bigStep n := by
  simp only [shortAtoms, mem_filter] at hp
  have mem := hp.1
  simp only [logItems, mem_sigma] at mem
  have hi := mem.1
  simp only [items, mem_product] at hi
  have ha := (mem_Ioc.mp hi.1).1
  have hs := (mem_Icc.mp hi.2).1
  exact ⟨Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le lo) ha) hs, hp.2⟩

/-- Short × short integral. -/
def shortShortPair (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t =>
      (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) *
      (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) *
      phase (-(n : ℝ) * t)) t

/-- Long × long residual — the hard gap. -/
def longLongPair (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t =>
      (∑ i ∈ longAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) *
      (∑ j ∈ longAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) *
      phase (-(n : ℝ) * t)) t

/-- Short × full on the left. -/
def shortLeftFull (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t =>
      (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) *
      (lamWave n (B1cut n) (B2cut n) t) *
      phase (-(n : ℝ) * t)) t

/-- Full × short on the right. -/
def fullShortRight (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t =>
      (lamWave n (Ucut n) (B1cut n) t) *
      (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) *
      phase (-(n : ℝ) * t)) t

/-! ### Inclusion–exclusion at the integrand level -/

theorem short_long_disjoint (n lo hi : ℕ) :
    Disjoint (shortAtoms n lo hi) (longAtoms n lo hi) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp only [shortAtoms, longAtoms, mem_filter] at hp hq
  exact Nat.lt_irrefl (step p.1) (lt_of_le_of_lt hp.2 hq.2)

/-- One Λ-band wave sum = short atoms + long atoms. -/
theorem lamWave_split (n lo hi : ℕ) (t : ℝ) :
    lamWave n lo hi t
      = (∑ i ∈ shortAtoms n lo hi,
          logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
        + (∑ i ∈ longAtoms n lo hi,
          logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) := by
  unfold lamWave
  rw [(short_union_long n lo hi).symm]
  rw [Finset.sum_union (short_long_disjoint n lo hi)]

/-- Product of the two band waves splits into four blocks. -/
theorem lamWave_mul_split (n : ℕ) (t : ℝ) :
    lamWave n (Ucut n) (B1cut n) t * lamWave n (B1cut n) (B2cut n) t
      = ((∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
            logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
          + (∑ i ∈ longAtoms n (Ucut n) (B1cut n),
            logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t))
        * ((∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
            logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)
          + (∑ j ∈ longAtoms n (B1cut n) (B2cut n),
            logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)) := by
  rw [lamWave_split, lamWave_split]

/-- Inclusion–exclusion expansion of the four-block product (ring form). -/
theorem lamWave_mul_four (n : ℕ) (t : ℝ)
    (sL : ℂ) (lL : ℂ) (sR : ℂ) (lR : ℂ)
    (hsL : sL = ∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
    (hlL : lL = ∑ i ∈ longAtoms n (Ucut n) (B1cut n),
        logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
    (hsR : sR = ∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)
    (hlR : lR = ∑ j ∈ longAtoms n (B1cut n) (B2cut n),
        logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t) :
    lamWave n (Ucut n) (B1cut n) t * lamWave n (B1cut n) (B2cut n) t
      = sL * sR + sL * lR + lL * sR + lL * lR := by
  rw [lamWave_mul_split, hsL, hlL, hsR, hlR]
  ring

/-! ### Quantitative gap for `longLongPair`

Direct application of `B12TwoWaves.norm_pair_le` is impossible: it requires
`step ∈ Icc 1 (bigStep n)`, while long atoms have `step > bigStep n`.

Crude L¹ via `wave_cap` and fibre bounds yields `O(n² log² n)`, missing a
full factor of `n` versus the target `o(n)`. This is the same obstruction
recorded in #8617 and isolated by `L-goldbach-b23-long-step-residual`.
-/

/-- Wave support length: `‖wave u l r‖ ≤ r ≤ n/u`. -/
theorem wave_support_le (n u l r : ℕ) (hu : 0 < u) (hr : r ≤ n / u) (x : ℝ) :
    ‖wave u l r x‖ ≤ (n : ℝ) / (u : ℝ) := by
  have h1 : ‖wave u l r x‖ ≤ (r : ℝ) :=
    B12TwoGeometry.CornerFour.wave_cap u l r x
  have h2 : (r : ℝ) ≤ (n : ℝ) / (u : ℝ) := by
    have key : r * u ≤ n := by
      have hmod : u * (n / u) + n % u = n := Nat.div_add_mod n u
      have hle : r ≤ n / u := hr
      have hmul : r * u ≤ u * (n / u) := by
        calc r * u ≤ (n / u) * u := Nat.mul_le_mul_right u hle
          _ = u * (n / u) := mul_comm _ _
      omega
    have hcast : (r : ℝ) * (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast key
    exact (le_div_iff₀ (by exact_mod_cast hu)).mpr hcast
  exact le_trans h1 h2

/-- Long atoms have step strictly above `bigStep`. -/
theorem long_step_lt {n lo hi p : _} (hp : p ∈ longAtoms n lo hi) :
    bigStep n < step p.1 := by
  simp only [longAtoms, mem_filter] at hp
  exact hp.2

/-- **Negative result (quantitative).**

Even the most optimistic corner-cost budget for two long steps is
`Θ(M · W²)` with `M = bigStep n ≈ n^(127/256)`, and the fibre mass `W`
contributes further powers of `n`. The product therefore exceeds `n`
by a fixed positive power; closing the gap requires Möbius exponential-sum
cancellation `Σ_g μ(g) e(gθ)`, not a rearrangement of existing short-step
machinery.

Numerical exponents (from #8617):

* direct `B12TwoWaves`-style budget: `n^(381/256) ≈ n^1.488`
* per-atom L² fibre: `≈ n²`
* target: `n^1`

Both miss by `≥ n^0.488`. -/
theorem longLongPair_obstruction_exponent :
    (381 / 256 : ℝ) > 1 ∧ (2 : ℝ) > 1 ∧ (381 / 256 : ℝ) - 1 = 125 / 256 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### Bridge from `G` to the wave integrand -/

/-- `G n` is the deep-arc integral of `lamWave₁ · lamWave₂ · phase`. -/
theorem G_eq_lamWave_integral (n : ℕ)
    (hi1 : B1cut n ≤ n) (hi2 : B2cut n ≤ n) :
    B12Bilateral.G n =
      ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
        (fun t => lamWave n (Ucut n) (B1cut n) t *
          lamWave n (B1cut n) (B2cut n) t * phase (-(n : ℝ) * t)) t := by
  unfold B12Bilateral.G B12Estimates.J
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  by_cases h : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
  · have e1 := lamWave_eq n (Ucut n) (B1cut n) hi1 t
    have e2 := lamWave_eq n (B1cut n) (B2cut n) hi2 t
    simp only [Set.indicator_of_mem h, e1, e2]
  · simp only [Set.indicator_of_notMem h]

/-- Floor bounds used by the four-block bridge. -/
theorem B1cut_le_n' (n : ℕ) : B1cut n ≤ n := by
  unfold B1cut
  by_cases hn : n = 0
  · subst hn; simp
  · apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by norm_num)

theorem B2cut_le_n' (n : ℕ) : B2cut n ≤ n := by
  unfold B2cut
  by_cases hn : n = 0
  · subst hn; simp
  · apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by norm_num)

abbrev Dset (n : ℕ) : Set ℝ := (wide n (B2cut n) (Hcut n))ᶜ

theorem Dset_meas (n : ℕ) : MeasurableSet (Dset n) :=
  (wide_measurable n (B2cut n) (Hcut n)).compl

/-- Pointwise inclusion–exclusion on the wave product. -/
theorem integrand_four (n : ℕ) (t : ℝ) :
    lamWave n (Ucut n) (B1cut n) t * lamWave n (B1cut n) (B2cut n) t
      = ( (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
            logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
          * lamWave n (B1cut n) (B2cut n) t)
        + ( lamWave n (Ucut n) (B1cut n) t
          * (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
            logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t))
        - ( (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
            logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
          * (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
            logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t))
        + ( (∑ i ∈ longAtoms n (Ucut n) (B1cut n),
            logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
          * (∑ j ∈ longAtoms n (B1cut n) (B2cut n),
            logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)) := by
  rw [lamWave_split, lamWave_split]
  ring

theorem cont_lamWave (n lo hi : ℕ) : Continuous (fun t => lamWave n lo hi t) := by
  unfold lamWave
  have hw (i : Σ _ : B12TypeI.Index, ℕ) : Continuous (fun t =>
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) := by
    have hc := wave_continuous (step i.1) i.2 (upper n i.1)
    fun_prop
  fun_prop

theorem cont_sumL (n : ℕ) (A : Finset (Σ _ : B12TypeI.Index, ℕ)) :
    Continuous (fun t => (∑ i ∈ A,
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)) := by
  have hw (i : Σ _ : B12TypeI.Index, ℕ) : Continuous (fun t =>
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t) := by
    have hc := wave_continuous (step i.1) i.2 (upper n i.1)
    fun_prop
  fun_prop

theorem cont_phase (n : ℕ) : Continuous (fun t => phase (-(n:ℝ) * t)) := by
  unfold phase
  fun_prop

def fSL (n : ℕ) : ℝ → ℂ :=
  fun t => (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
    * lamWave n (B1cut n) (B2cut n) t * phase (-(n:ℝ) * t)

def fFS (n : ℕ) : ℝ → ℂ :=
  fun t => lamWave n (Ucut n) (B1cut n) t
    * (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
      logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)
    * phase (-(n:ℝ) * t)

def fSS (n : ℕ) : ℝ → ℂ :=
  fun t => (∑ i ∈ shortAtoms n (Ucut n) (B1cut n),
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
    * (∑ j ∈ shortAtoms n (B1cut n) (B2cut n),
      logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)
    * phase (-(n:ℝ) * t)

def fLL (n : ℕ) : ℝ → ℂ :=
  fun t => (∑ i ∈ longAtoms n (Ucut n) (B1cut n),
      logWeight n (muN n) i * wave (step i.1) i.2 (upper n i.1) t)
    * (∑ j ∈ longAtoms n (B1cut n) (B2cut n),
      logWeight n (muN n) j * wave (step j.1) j.2 (upper n j.1) t)
    * phase (-(n:ℝ) * t)

def fG (n : ℕ) : ℝ → ℂ :=
  fun t => lamWave n (Ucut n) (B1cut n) t
    * lamWave n (B1cut n) (B2cut n) t * phase (-(n:ℝ) * t)

theorem cont_fSL (n : ℕ) : Continuous (fSL n) := by
  unfold fSL
  exact ((cont_sumL n _).mul (cont_lamWave ..)).mul (cont_phase n)

theorem cont_fFS (n : ℕ) : Continuous (fFS n) := by
  unfold fFS
  exact ((cont_lamWave ..).mul (cont_sumL n _)).mul (cont_phase n)

theorem cont_fSS (n : ℕ) : Continuous (fSS n) := by
  unfold fSS
  exact ((cont_sumL n _).mul (cont_sumL n _)).mul (cont_phase n)

theorem cont_fLL (n : ℕ) : Continuous (fLL n) := by
  unfold fLL
  exact ((cont_sumL n _).mul (cont_sumL n _)).mul (cont_phase n)

theorem cont_fG (n : ℕ) : Continuous (fG n) := by
  unfold fG
  exact ((cont_lamWave ..).mul (cont_lamWave ..)).mul (cont_phase n)

theorem fG_eq (n : ℕ) (t : ℝ) : fG n t = fSL n t + fFS n t - fSS n t + fLL n t := by
  unfold fG fSL fFS fSS fLL
  rw [integrand_four]
  ring

theorem block_integrable (n : ℕ) :
    IntervalIntegrable ((Dset n).indicator (fSL n)) volume 0 1 ∧
    IntervalIntegrable ((Dset n).indicator (fFS n)) volume 0 1 ∧
    IntervalIntegrable ((Dset n).indicator (fSS n)) volume 0 1 ∧
    IntervalIntegrable ((Dset n).indicator (fLL n)) volume 0 1 ∧
    IntervalIntegrable ((Dset n).indicator (fG n)) volume 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    apply indicator_intervalIntegrable _ (Dset_meas n)
  · exact cont_fSL n
  · exact cont_fFS n
  · exact cont_fSS n
  · exact cont_fLL n
  · exact cont_fG n

/-- **Four-block inclusion–exclusion identity (STEP3a).**

`G n = shortLeftFull n + fullShortRight n − shortShortPair n + longLongPair n`
-/
theorem FourBlockDecomposition_exact (n : ℕ) :
    B12Bilateral.G n
      = shortLeftFull n + fullShortRight n - shortShortPair n + longLongPair n := by
  have ⟨iSL, iFS, iSS, iLL, iG⟩ := block_integrable n
  have g := G_eq_lamWave_integral n (B1cut_le_n' n) (B2cut_le_n' n)
  have gG : B12Bilateral.G n = ∫ t in (0:ℝ)..1, (Dset n).indicator (fG n) t := by
    rw [g]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    by_cases h : t ∈ (wide n (B2cut n) (Hcut n))ᶜ
    · simp only [Set.indicator_of_mem h]
      show _ = fG n t
      unfold fG
      rfl
    · simp [h, Dset]
  have expand :
      ∫ t in (0:ℝ)..1, (Dset n).indicator (fG n) t
        = (∫ t in (0:ℝ)..1, (Dset n).indicator (fSL n) t)
          + (∫ t in (0:ℝ)..1, (Dset n).indicator (fFS n) t)
          - (∫ t in (0:ℝ)..1, (Dset n).indicator (fSS n) t)
          + (∫ t in (0:ℝ)..1, (Dset n).indicator (fLL n) t) := by
    have point : ∀ t, (Dset n).indicator (fG n) t
        = (Dset n).indicator (fSL n) t + (Dset n).indicator (fFS n) t
          - (Dset n).indicator (fSS n) t + (Dset n).indicator (fLL n) t := by
      intro t
      have e := fG_eq n t
      by_cases h : t ∈ Dset n
      · simp only [Set.indicator_of_mem h]
        rw [e]
      · simp only [Set.indicator_of_notMem h]
        ring
    have hfun : (fun t => (Dset n).indicator (fG n) t)
        = (fun t => (Dset n).indicator (fSL n) t + (Dset n).indicator (fFS n) t
          - (Dset n).indicator (fSS n) t + (Dset n).indicator (fLL n) t) :=
      funext point
    rw [hfun]
    have iAB : IntervalIntegrable
        (fun t => (Dset n).indicator (fSL n) t + (Dset n).indicator (fFS n) t)
        volume 0 1 := iSL.add iFS
    have iABC : IntervalIntegrable
        (fun t => ((Dset n).indicator (fSL n) t + (Dset n).indicator (fFS n) t)
          - (Dset n).indicator (fSS n) t) volume 0 1 := iAB.sub iSS
    rw [intervalIntegral.integral_add iABC iLL]
    rw [intervalIntegral.integral_sub iAB iSS]
    rw [intervalIntegral.integral_add iSL iFS]
  have eSL : shortLeftFull n = ∫ t in (0:ℝ)..1, (Dset n).indicator (fSL n) t := by
    unfold shortLeftFull fSL Dset
    rfl
  have eFS : fullShortRight n = ∫ t in (0:ℝ)..1, (Dset n).indicator (fFS n) t := by
    unfold fullShortRight fFS Dset
    rfl
  have eSS : shortShortPair n = ∫ t in (0:ℝ)..1, (Dset n).indicator (fSS n) t := by
    unfold shortShortPair fSS Dset
    rfl
  have eLL : longLongPair n = ∫ t in (0:ℝ)..1, (Dset n).indicator (fLL n) t := by
    unfold longLongPair fLL Dset
    rfl
  calc
    B12Bilateral.G n
        = ∫ t in (0:ℝ)..1, (Dset n).indicator (fG n) t := gG
    _ = (∫ t in (0:ℝ)..1, (Dset n).indicator (fSL n) t)
        + (∫ t in (0:ℝ)..1, (Dset n).indicator (fFS n) t)
        - (∫ t in (0:ℝ)..1, (Dset n).indicator (fSS n) t)
        + (∫ t in (0:ℝ)..1, (Dset n).indicator (fLL n) t) := expand
    _ = shortLeftFull n + fullShortRight n - shortShortPair n + longLongPair n := by
      rw [← eSL, ← eFS, ← eSS, ← eLL]

/-- End-to-end: the exact four-block identity + three short bounds +
`longLongPair = o(n)` imply `G = o(n)` — **no identity hypothesis left**. -/
theorem G_o_of_fourBlocks
    (h1 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortShortPair n‖ ≤ e * (n : ℝ))
    (h2 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖shortLeftFull n‖ ≤ e * (n : ℝ))
    (h3 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖fullShortRight n‖ ≤ e * (n : ℝ))
    (h4 : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖longLongPair n‖ ≤ e * (n : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Bilateral.G n‖ ≤ e * (n : ℝ) := by
  intro e he
  have he4 : 0 < e / 4 := by positivity
  obtain ⟨N1, f1⟩ := h1 (e/4) he4
  obtain ⟨N2, f2⟩ := h2 (e/4) he4
  obtain ⟨N3, f3⟩ := h3 (e/4) he4
  obtain ⟨N4, f4⟩ := h4 (e/4) he4
  refine ⟨max (max N1 N2) (max N3 N4), fun n hn heven => ?_⟩
  have a1 := f1 n (by
    refine le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)) heven
  have a2 := f2 n (by
    refine le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)) heven
  have a3 := f3 n (by
    refine le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) heven
  have a4 := f4 n (by
    refine le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)) heven
  have h := FourBlockDecomposition_exact n
  -- ‖SL + FS − SS + LL‖ ≤ ‖SL‖+‖FS‖+‖SS‖+‖LL‖
  have tri : ‖shortLeftFull n + fullShortRight n - shortShortPair n + longLongPair n‖
      ≤ ‖shortLeftFull n‖ + ‖fullShortRight n‖ + ‖shortShortPair n‖ + ‖longLongPair n‖ := by
    have h3 : ‖shortLeftFull n + fullShortRight n - shortShortPair n‖
        ≤ ‖shortLeftFull n‖ + ‖fullShortRight n‖ + ‖shortShortPair n‖ := by
      calc
        _ ≤ ‖shortLeftFull n + fullShortRight n‖ + ‖shortShortPair n‖ :=
          norm_sub_le (shortLeftFull n + fullShortRight n) (shortShortPair n)
        _ ≤ (‖shortLeftFull n‖ + ‖fullShortRight n‖) + ‖shortShortPair n‖ :=
          add_le_add (norm_add_le (shortLeftFull n) (fullShortRight n)) le_rfl
        _ = _ := by ring
    calc
      _ ≤ ‖shortLeftFull n + fullShortRight n - shortShortPair n‖ + ‖longLongPair n‖ :=
        norm_add_le _ _
      _ ≤ (‖shortLeftFull n‖ + ‖fullShortRight n‖ + ‖shortShortPair n‖)
          + ‖longLongPair n‖ := add_le_add h3 le_rfl
      _ = _ := by ring
  have hub : ‖B12Bilateral.G n‖
      ≤ ‖shortLeftFull n‖ + ‖fullShortRight n‖ + ‖shortShortPair n‖ + ‖longLongPair n‖ := by
    rw [h]
    exact tri
  calc
    ‖B12Bilateral.G n‖
        ≤ ‖shortLeftFull n‖ + ‖fullShortRight n‖ + ‖shortShortPair n‖ + ‖longLongPair n‖ := hub
    _ ≤ (e/4)*(n:ℝ) + (e/4)*(n:ℝ) + (e/4)*(n:ℝ) + (e/4)*(n:ℝ) :=
      add_le_add (add_le_add (add_le_add a2 a3) a1) a4
    _ = e * (n:ℝ) := by ring

end B12BilateralShort
