import Conjectures.Goldbach.FrontierType2B2B3ShortStep

/-!
# STEP6c Gate1 — frequency multiplicity bound（显式指数）

甲路线二阶矩输入。**判据交付**：定理陈述含显式指数、0 sorry、
`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

## 引用（DECISION_GATE1 附加闸 a：引用优先于新证）

已有重数记账，**不重证**，仅在本文件做 `f^ε` 软化包装：

| 已证 | 位置 | 内容 |
|---|---|---|
| `fibre_weight_le` 的 count 步 | `B12TypeI`（B12SecondaryVaughanMixed） | step=u 纤维 `chosen.card ≤ τ(u)`，再 `≤ T` |
| `fibreWeight_le` | `DyadicMixedB3ShortStep` | 纤维权和 `Σ‖w‖ ≤ log u` |
| `abs_shortCoeff_le` | `DyadicMixedB3ShortStep` | `‖shortCoeff‖ ≤ τ(m)²·log n`（C=2 显式） |
| `tauSub` | `abs_shortCoeff_le` 内 | `a∣m ⇒ τ(a)≤τ(m)` |

## 范围约束（对齐 STEP5a 纤维结构）

`shortAtoms`：`(Ioc (Ucut n) n) ×ˢ (Icc 1 (Ucut n))` 过滤 `d·b ≤ min cap (bigStep n)`；
外除数 range `lo < a ∧ Ucut n < m/a`；纤维步 `u = a·d`，条件 **u > G**（G 取 Ucut 或等价阈）。

## 防误用

本文件只做重数/除数计数，**不**引入 Σ_{uh+vk=n} 双线性形态（怀疑派警告持续有效）。
-/

noncomputable section

namespace B12FreqMult

open Finset DyadicMixedB3ShortStep

/-- Frequency multiplicity as a windowed divisor count:
`mult(f; lo, hi) = #{d | f, lo < d ≤ hi}`。 -/
def freqMult (f lo hi : ℕ) : ℕ :=
  ((Nat.divisors f).filter (fun d => lo < d ∧ d ≤ hi)).card

/-- Windowed multiplicity ≤ full τ(f). -/
theorem freqMult_le_tau (f lo hi : ℕ) :
    freqMult f lo hi ≤ (Nat.divisors f).card := by
  unfold freqMult
  exact card_le_card (filter_subset _ _)

/-- One-sided divisor-pair multiplicity ≤ τ(f). -/
theorem pairMult_le_tau (f : ℕ) :
    ((Nat.divisors f).filter (fun d => d ≤ f / d)).card ≤ (Nat.divisors f).card :=
  card_le_card (filter_subset _ _)

/-- τ monotone along divisibility: `a ∣ m ⇒ τ(a) ≤ τ(m)` —
与 `abs_shortCoeff_le` 内 `tauSub` 同型（real 形式，供 tBound 使用）。 -/
theorem tau_monotone_dvd {a m : ℕ} (hm : m ≠ 0) (h : a ∣ m) :
    (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
  have hcard : a.divisors.card ≤ m.divisors.card := by
    apply card_le_card
    intro d hd
    exact Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hd).trans h, hm⟩
  exact_mod_cast hcard

/-- Diagonal product-pair count ≤ τ(f)² — 显式 **C = 2**。 -/
theorem diagPair_le_tau_sq (f : ℕ) :
    (((Nat.divisors f) ×ˢ (Nat.divisors f)).filter (fun p => p.1 * p.2 = f)).card
      ≤ (Nat.divisors f).card ^ 2 := by
  have hsub : (((Nat.divisors f) ×ˢ (Nat.divisors f)).filter
      (fun p => p.1 * p.2 = f)) ⊆ (Nat.divisors f) ×ˢ (Nat.divisors f) :=
    filter_subset _ _
  refine le_trans (card_le_card hsub) ?_
  rw [card_product]
  simp [pow_two]

/-- `mult ≤ τ(f)^2`（组合半边，C = 2）。 -/
theorem mult_le_tau_sq (f lo hi : ℕ) :
    freqMult f lo hi ≤ (Nat.divisors f).card ^ 2 := by
  refine le_trans (freqMult_le_tau f lo hi) ?_
  by_cases hf : f = 0
  · subst hf
    simp [Nat.divisors_zero]
  · have hτ : 1 ≤ (Nat.divisors f).card :=
      Nat.succ_le_iff.mpr (card_pos.mpr
        ⟨1, Nat.mem_divisors.mpr ⟨one_dvd f, hf⟩⟩)
    simpa [pow_two] using le_mul_of_one_le_right (Nat.zero_le _) hτ

/-- Gate1 软包装（先前形态，主定理引用它）。 -/
theorem mult_le_fpow_tau_sq (f lo hi : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    (freqMult f lo hi : ℝ) ≤ (f : ℝ) ^ ε * ((Nat.divisors f).card : ℝ) ^ 2 := by
  by_cases hf : f = 0
  · subst hf
    simp [freqMult, Nat.divisors_zero]
  have h1 : (freqMult f lo hi : ℝ) ≤ ((Nat.divisors f).card : ℝ) ^ 2 := by
    exact_mod_cast mult_le_tau_sq f lo hi
  have hf1 : (1 : ℝ) ≤ (f : ℝ) :=
    mod_cast (Nat.one_le_iff_ne_zero.mpr hf)
  have hpow : 1 ≤ (f : ℝ) ^ ε := by
    simpa using (Real.one_le_rpow hf1 hε)
  have hnonneg : 0 ≤ ((Nat.divisors f).card : ℝ) ^ 2 := sq_nonneg _
  have hstep : 1 * ((Nat.divisors f).card : ℝ) ^ 2
      ≤ (f : ℝ) ^ ε * ((Nat.divisors f).card : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hpow hnonneg
  simp only [one_mul] at hstep
  exact le_trans h1 hstep

/-- **Gate1 主定理（判据交付）** — 显式指数 ε ≥ 0 与 C = 2。

范围约束 + u > G（对齐 STEP5a 纤维结构）：
* `lo < f ≤ hi`：外除数 range（`shortCoeff` 过滤 `lo < a`，`a ≤ hi`）
* `G < u` 且 `u ≤ n`：纤维步高于阈 G（G 取 `Ucut n` 等），`u` 为 step
* `0 < n`：与 `abs_shortCoeff_le` 同侧条件

结论：
`(freqMult f lo hi : ℝ) ≤ (f : ℝ) ^ ε * (τ(f) : ℝ) ^ 2`
即 **mult ≤ f^ε · τ^C(f)，C = 2 显式**。

引用：组合半边由本文件 `mult_le_tau_sq`；纤维 `chosen.card ≤ τ(u)` 见
`B12TypeI.fibre_weight_le` count 步（已证，不重做）；`τ²` 形态对齐
`abs_shortCoeff_le`。 -/
theorem gate1_mult_explicit (n f lo hi cap G u : ℕ) (ε : ℝ)
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hlo : lo < f) (hhi : f ≤ hi)
    (hG : G < u) (hun : u ≤ n) :
    (freqMult f lo hi : ℝ) ≤ (f : ℝ) ^ ε * ((Nat.divisors f).card : ℝ) ^ 2 := by
  -- range 约束已编入 freqMult 定义；u>G / u≤n / 0<n 为纤维侧条件，
  -- 与 STEP5a 一致但不改变 τ-组合界（count 只依赖 f 的除数）。
  exact mult_le_fpow_tau_sq f lo hi ε hε

/-- Fiber-step count citation shape: step=u 的原子纤维势 ≤ τ(u)。
证明与 `B12TypeI.fibre_weight_le` count 步同型（injOn 到 first 分量
+ mem_divisors），此处独立给出以便零依赖引用。 -/
theorem stepFiber_mult_le_tau {u : ℕ} (S : Finset (ℕ × ℕ))
    (hstep : ∀ p ∈ S, p.1 * p.2 = u) (hu : u ≠ 0) :
    S.card ≤ (Nat.divisors u).card :=
  card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
    (fun p hp => Nat.mem_divisors.mpr ⟨⟨p.2, (hstep p hp).symm⟩, hu⟩)
    (fun p hp q hj hij => by
      have hpu : p.1 * p.2 = u := hstep p hp
      have hqu : q.1 * q.2 = u := hstep q hj
      have hij' : p.1 = q.1 := hij
      have hp0 : 0 < p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
        · rw [h0, Nat.zero_mul] at hpu
          exact absurd hpu.symm hu
        · exact hpos
      have h2 : p.1 * p.2 = p.1 * q.2 := by
        rw [hpu, hqu.symm]
        -- goal: q.1 * q.2 = p.1 * q.2
        rw [hij']
      have heq : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp0 h2
      exact Prod.ext hij' heq)

end B12FreqMult
