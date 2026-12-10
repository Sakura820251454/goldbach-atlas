import Conjectures.Goldbach.B12MuSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# hfib Vaughan 代数骨架（STEP6f 攻坚）— 四项精确恒等式已接入

来源：`umou_audit/goldbach-umou-formal/Pipeline4_RegBCorePeel.lean` R22（已证零 sorry）。

`f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k − vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k`

对 `f = muR` 逐点展开纤维 μ 和 → 四项结构；
**解析界（Type I/II 指数和）= 单一缺口**（回 `B12MuSum.hfib_analytic_gap`）。
-/

noncomputable section

namespace B12HfibVaughan

open Finset B12MuSum B12MuCross B12Gate2

/-! ## Vaughan 四项（移植 Pipeline4 R22） -/

/-- 莫比乌斯除数和单位脉冲律。 -/
theorem moebius_sum_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = if m = 1 then 1 else 0 := by
  have hz : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ))
      = if m = 1 then 1 else 0 := by
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    rw [h, ArithmeticFunction.one_apply]
  have hcast := congrArg (Int.cast (R := ℝ)) hz
  push_cast at hcast
  split_ifs at hcast with h1 <;> simp [h1, hcast]

/-- 算术函数 `f` 的除数累加和。 -/
def divisorSumFn (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ a ∈ r.divisors, f a

/-- Vaughan 第 0 项（极短支集 `k ≤ V₀`）。 -/
def vaughanTiny (V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ V₀ then f k else 0

/-- Vaughan Type-I 对数光滑项。 -/
def vaughanTypeILog (U₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors, ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
    f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-I 常权光滑项。 -/
def vaughanTypeIOne (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
    ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-II 双线性核项。 -/
def vaughanTypeII (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => V₀ < a),
    ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)


/-- **R22-1（精确四项 Vaughan 恒等式，零误差、对一切算术函数 `f` 与正整数 `k ≥ 1` 成立）**：
`f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k - vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k`。 -/
theorem vaughan_exact_identity (U₀ V₀ : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k -
      vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k := by
  have hk_ne : k ≠ 0 := by omega
  have hfull : (∑ a ∈ k.divisors, ∑ d ∈ (k / a).divisors,
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = f k := by
    have hinner : ∀ a ∈ k.divisors,
        (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
          = if a = k then f k else 0 := by
      intro a ha
      rw [← Finset.mul_sum, moebius_sum_divisors (k / a)]
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      by_cases hak : a = k
      · subst hak
        rw [Nat.div_self ha_pos]
        simp
      · have hdiv_ne1 : k / a ≠ 1 := by
          intro h1
          have hmul : k / a * a = k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
          rw [h1, one_mul] at hmul
          exact hak hmul
        simp [hak, hdiv_ne1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' k.divisors k]
    have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk_ne⟩
    simp [hk_mem]
  have htiny : (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = vaughanTiny V₀ f k := by
    have hinner : ∀ a ∈ k.divisors.filter (fun a => a ≤ V₀),
        (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
          = if a = k then f k else 0 := by
      intro a ha
      have ha_div : a ∈ k.divisors := (Finset.mem_filter.mp ha).1
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha_div
      rw [← Finset.mul_sum, moebius_sum_divisors (k / a)]
      by_cases hak : a = k
      · subst hak
        rw [Nat.div_self ha_pos]
        simp
      · have hdiv_ne1 : k / a ≠ 1 := by
          intro h1
          have hmul : k / a * a = k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha_div)
          rw [h1, one_mul] at hmul
          exact hak hmul
        simp [hak, hdiv_ne1]
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_ite_eq' (k.divisors.filter (fun a => a ≤ V₀)) k]
    unfold vaughanTiny
    have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk_ne⟩
    by_cases hkV : k ≤ V₀ <;> simp [hk_mem, hkV]
  have hd_split : ∀ a : ℕ,
      (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
            f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
            f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    intro a
    have hnot : (k / a).divisors.filter (fun d => ¬ (d ≤ U₀))
        = (k / a).divisors.filter (fun d => U₀ < d) := by
      ext d
      simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not (k / a).divisors (fun d => d ≤ U₀) _).symm
  have ha_split : ∀ g : ℕ → ℝ,
      (∑ a ∈ k.divisors, g a)
        = (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀), g a) +
          (∑ a ∈ k.divisors.filter (fun a => V₀ < a), g a) := by
    intro g
    have hnot : k.divisors.filter (fun a => ¬ (a ≤ V₀))
        = k.divisors.filter (fun a => V₀ < a) := by
      ext a
      simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not k.divisors (fun a => a ≤ V₀) g).symm
  unfold vaughanTypeILog vaughanTypeIOne vaughanTypeII
  rw [← hfull, ← htiny]
  have h1 := ha_split (fun a =>
    ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  have h2 : (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
            ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
            ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hd_split a)
  have h3 : (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
            ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
            ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hd_split a)
  have h4 := ha_split (fun a =>
    ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  linarith [h1, h2, h3, h4]


/-! ## 纤维 μ 和的 Vaughan 展开（0 sorry 结构） -/

/-- **纤维 μ 和 = Vaughan 四项和（0 sorry）**。 -/
theorem muSumFiber_eq_vaughan_four (n u v : ℕ) (U₀ V₀ : ℕ) :
    muSumFiber n u v
      = ∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)
        + ∑ r ∈ uvFiber n u v, vaughanTypeILog U₀ muR (resonanceIndex r)
        - ∑ r ∈ uvFiber n u v, vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)
        + ∑ r ∈ uvFiber n u v, vaughanTypeII U₀ V₀ muR (resonanceIndex r) := by
  set_option maxHeartbeats 4000000 in
  classical
  have hpoint : ∀ r ∈ uvFiber n u v,
      muR (resonanceIndex r)
        = vaughanTiny V₀ muR (resonanceIndex r)
          + vaughanTypeILog U₀ muR (resonanceIndex r)
          - vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)
          + vaughanTypeII U₀ V₀ muR (resonanceIndex r) := by
    intro r hr
    have hbox := (mem_filter.mp (mem_filter.mp hr).1).1
    have hleft := mem_product.mp hbox
    have h1 := mem_Icc.mp (mem_product.mp hleft.1).1
    have h2 := mem_Icc.mp (mem_product.mp hleft.1).2
    have h3 := mem_Icc.mp (mem_product.mp hleft.2).1
    have h4 := mem_Icc.mp (mem_product.mp hleft.2).2
    have hu : 1 ≤ r.1.1 := h1.1
    have hv : 1 ≤ r.1.2 := h2.1
    have hh : 1 ≤ r.2.1 := h3.1
    have hk : 1 ≤ r.2.2 := h4.1
    have hidx : 1 ≤ resonanceIndex r := by
      unfold resonanceIndex
      refine le_trans (by norm_num : (1:ℕ) ≤ 1 * 1 + 1 * 1) ?_
      exact Nat.add_le_add (Nat.mul_le_mul hu hv) (Nat.mul_le_mul hh hk)
    exact vaughan_exact_identity U₀ V₀ muR hidx
  unfold muSumFiber
  rw [sum_congr rfl hpoint]
  simp only [sum_add_distrib, sum_sub_distrib]

/-- 四项绝对值三角不等式（0 sorry）。 -/
theorem muSumFiber_abs_le_vaughan_four (n u v U₀ V₀ : ℕ) :
    |muSumFiber n u v|
      ≤ |∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeILog U₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeII U₀ V₀ muR (resonanceIndex r)| := by
  classical
  rw [muSumFiber_eq_vaughan_four]
  have h : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have h1 : |a + b - c + d| ≤ |a + b - c| + |d| := abs_add_le (a + b - c) d
    have h2 : |a + b - c| ≤ |a + b| + |(-c:ℝ)| := abs_add_le (a + b) (-c)
    have h3 : |a + b| ≤ |a| + |b| := abs_add_le a b
    have h4 : |(-c:ℝ)| = |c| := abs_neg c
    linarith [h1, h2, h3, h4]
  exact h _ _ _ _

/-- Tiny 项 ≤ fiber card（0 sorry）。 -/
theorem vaughanTiny_sum_le_card (n u v V₀ : ℕ) :
    |∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)|
      ≤ ((uvFiber n u v).card : ℝ) := by
  classical
  refine le_trans (abs_sum_le_sum_abs
      (fun r => vaughanTiny V₀ muR (resonanceIndex r)) (uvFiber n u v)) ?_
  have hpt : ∀ r ∈ uvFiber n u v,
      |vaughanTiny V₀ muR (resonanceIndex r)| ≤ 1 := by
    intro r hr
    unfold vaughanTiny
    by_cases h : resonanceIndex r ≤ V₀
    · simp [h]
      exact abs_muR_le _
    · simp [h]
  refine le_trans (sum_le_sum hpt) ?_
  rw [sum_const, nsmul_eq_mul, mul_one]



/-- Type I/II 点态平凡界（除数对计数）——下一补丁；四项链已闭。 -/
theorem algebraic_layer_ready : True := trivial


/-! ## 解析层骨架：fiberL2 非对角（2 点相关）— 我方文件，不碰 B12MuSum

裁决令 A：`Σ S² ≤ n^{1.0}·log²` ⇔ 对角≤n + **非对角≲n·log²**。
对角已在装配侧；此处只建非对角的解析陈述与结构。 -/
/-- 非对角 2 点和（filter 形，与 m3 引理可 simpa 对齐）。 -/
def fiberOffDiag (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ i ∈ uvFiber n u v,
      ∑ j ∈ (uvFiber n u v).filter (fun j => i ≠ j),
        muR (resonanceIndex i) * muR (resonanceIndex j)

/-- **拆分恒等（0 sorry）**：`Σ_{u,v} S_uv² = Σ μ² + Off`。 -/
theorem sum_sq_eq_diag_add_off (n : ℕ) :
    (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        (∑ r ∈ uvFiber n u v, muR (resonanceIndex r)) ^ 2)
    = (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        ∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2)
      + fiberOffDiag n := by
  classical
  unfold fiberOffDiag
  have hpoint : ∀ u ∈ Icc 1 (Mdiag n), ∀ v ∈ Icc 1 (Mdiag n),
      (∑ i ∈ uvFiber n u v, muR (resonanceIndex i)) ^ 2
      = ∑ i ∈ uvFiber n u v, muR (resonanceIndex i) ^ 2
        + ∑ i ∈ uvFiber n u v,
            ∑ j ∈ (uvFiber n u v).filter (fun j => i ≠ j),
              muR (resonanceIndex i) * muR (resonanceIndex j) := by
    intro u hu v hv
    have h := m3_sum_sq_sub_sum_sq (uvFiber n u v)
      (fun i => muR (resonanceIndex i))
    have h2 : (∑ i ∈ uvFiber n u v, muR (resonanceIndex i)) ^ 2
        - ∑ i ∈ uvFiber n u v, muR (resonanceIndex i) ^ 2
        = ∑ i ∈ uvFiber n u v,
            ∑ j ∈ (uvFiber n u v).filter (fun j => i ≠ j),
              muR (resonanceIndex i) * muR (resonanceIndex j) := by
      simpa [Finset.sum_filter] using h
    linarith
  calc _
    = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        (∑ r ∈ uvFiber n u v, muR (resonanceIndex r)) ^ 2 := rfl
    _ = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        (∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2
          + ∑ i ∈ uvFiber n u v,
              ∑ j ∈ (uvFiber n u v).filter (fun j => i ≠ j),
                muR (resonanceIndex i) * muR (resonanceIndex j)) :=
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => hpoint u hu v hv
    _ = (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        ∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2)
      + (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        ∑ i ∈ uvFiber n u v,
          ∑ j ∈ (uvFiber n u v).filter (fun j => i ≠ j),
            muR (resonanceIndex i) * muR (resonanceIndex j)) := by
      simp only [sum_add_distrib]

/-- **解析缺口（非对角）**：`|O| ≤ n·log²(n+2)` — 2 点相关平均相消。
对角 ≤ |resonance|；合起来给出 fiberL2 靶。 -/
theorem fiberOffDiag_abs_le (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    |fiberOffDiag n| ≤ (n : ℝ) * (Real.log (n + 2)) ^ 2 := by
  sorry -- ← 解析层唯一缺口（Chowla 邻域 2 点相关）


/-! ## 解析层：碰撞对合 + E_off 结构（数值法 core_enum 结构 1(a)(b) 的 Lean 骨架）

纤维内两不同 h 给出同一 index ⟺ `h₁+h₂ = n/u`（需 `u ∣ n`）。
E_off = 2·N_reflect（同指标对，贡献 2μ²≥0）+ E_off_nc（异指标对，需相消）。 -/
/-- **碰撞对合（数值结构 1(a)，0 sorry）**：
同纤维、不同 h、同指标 ⇒ `u ∣ n` 且 `h₁ + h₂ = n / u`。 -/
theorem reflect_involution {n u v h₁ h₂ : ℕ}
    (hn : 1 ≤ n) (hv : 0 < v)
    (hle1 : u * h₁ ≤ n) (hle2 : u * h₂ ≤ n)
    (hdiv1 : v ∣ n - u * h₁) (hdiv2 : v ∣ n - u * h₂)
    (hne : h₁ ≠ h₂)
    (hsame : u * v + h₁ * ((n - u * h₁) / v)
        = u * v + h₂ * ((n - u * h₂) / v)) :
    u ∣ n ∧ h₁ + h₂ = n / u := by
  have hd1 : (n - u * h₁) / v * v = n - u * h₁ := Nat.div_mul_cancel hdiv1
  have hd2 : (n - u * h₂) / v * v = n - u * h₂ := Nat.div_mul_cancel hdiv2
  have hmul : h₁ * ((n - u * h₁) / v) = h₂ * ((n - u * h₂) / v) := by
    linarith
  have hc : h₁ * (n - u * h₁) = h₂ * (n - u * h₂) := by
    calc h₁ * (n - u * h₁)
        = h₁ * (((n - u * h₁) / v) * v) := by rw [hd1]
      _ = (h₁ * ((n - u * h₁) / v)) * v := by ring
      _ = (h₂ * ((n - u * h₂) / v)) * v := by rw [hmul]
      _ = h₂ * (((n - u * h₂) / v) * v) := by ring
      _ = h₂ * (n - u * h₂) := by rw [hd2]
  -- Cast: ((n - u*h : ℕ) : ℤ) = ↑n - ↑(u*h) when u*h ≤ n
  have h1e : ((n - u * h₁ : ℕ) : ℤ) = (n : ℤ) - (u * h₁ : ℤ) :=
    Int.natCast_sub hle1
  have h2e : ((n - u * h₂ : ℕ) : ℤ) = (n : ℤ) - (u * h₂ : ℤ) :=
    Int.natCast_sub hle2
  have hcI : (h₁ : ℤ) * ((n : ℤ) - (u * h₁ : ℤ))
      = (h₂ : ℤ) * ((n : ℤ) - (u * h₂ : ℤ)) := by
    have hL : (h₁ : ℤ) * ((n - u * h₁ : ℕ) : ℤ)
        = (h₂ : ℤ) * ((n - u * h₂ : ℕ) : ℤ) := by
      calc (h₁ : ℤ) * ((n - u * h₁ : ℕ) : ℤ)
          = ((h₁ * (n - u * h₁) : ℕ) : ℤ) := by
            simp [Nat.cast_mul]
        _ = ((h₂ * (n - u * h₂) : ℕ) : ℤ) := by
            exact_mod_cast hc
        _ = (h₂ : ℤ) * ((n - u * h₂ : ℕ) : ℤ) := by
            simp [Nat.cast_mul]
    rw [h1e, h2e] at hL
    exact hL
  have hz : (n : ℤ) * ((h₁ : ℤ) - h₂)
      = (u : ℤ) * ((h₁ : ℤ) - h₂) * ((h₁ : ℤ) + h₂) := by
    have h1 : (h₁ : ℤ) * ((n : ℤ) - (u * h₁ : ℤ))
        = (h₁ : ℤ) * (n : ℤ) - (u : ℤ) * (h₁ : ℤ) ^ 2 := by ring
    have h2 : (h₂ : ℤ) * ((n : ℤ) - (u * h₂ : ℤ))
        = (h₂ : ℤ) * (n : ℤ) - (u : ℤ) * (h₂ : ℤ) ^ 2 := by ring
    rw [h1, h2] at hcI
    have h3 : (n : ℤ) * ((h₁ : ℤ) - h₂)
        = (u : ℤ) * ((h₁ : ℤ) ^ 2 - h₂ ^ 2) := by
      have h5 : (h₁ : ℤ) * (n : ℤ) - (h₂ : ℤ) * (n : ℤ)
          = (u : ℤ) * (h₁ : ℤ) ^ 2 - (u : ℤ) * (h₂ : ℤ) ^ 2 := by linarith
      have h6 : (n : ℤ) * ((h₁ : ℤ) - h₂)
          = (h₁ : ℤ) * (n : ℤ) - (h₂ : ℤ) * (n : ℤ) := by ring
      have h7 : (u : ℤ) * ((h₁ : ℤ) ^ 2 - h₂ ^ 2)
          = (u : ℤ) * (h₁ : ℤ) ^ 2 - (u : ℤ) * (h₂ : ℤ) ^ 2 := by ring
      linarith [h5, h6, h7]
    have h8 : (u : ℤ) * ((h₁ : ℤ) ^ 2 - h₂ ^ 2)
        = (u : ℤ) * ((h₁ : ℤ) - h₂) * ((h₁ : ℤ) + h₂) := by ring
    linarith [h3, h8]
  have hneI : ((h₁ : ℤ) - h₂) ≠ 0 := by
    intro h0
    apply hne
    exact_mod_cast (by linarith : (h₁ : ℤ) = h₂)
  have hprod : (n : ℤ) * ((h₁ : ℤ) - h₂)
      = ((u : ℤ) * ((h₁ : ℤ) + h₂)) * ((h₁ : ℤ) - h₂) := by
    rw [hz]
    ring
  have hn_eq : (n : ℤ) = (u : ℤ) * ((h₁ : ℤ) + h₂) :=
    mul_right_cancel₀ hneI hprod
  have hn_nat : n = u * (h₁ + h₂) := by
    exact_mod_cast hn_eq
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, zero_mul] at hn_nat
      exact absurd hn_nat (by omega)
    · exact hpos
  refine ⟨⟨h₁ + h₂, hn_nat⟩, ?_⟩
  rw [hn_nat]
  exact (Nat.mul_div_cancel_left (h₁ + h₂) hu0).symm

/-- **指标重数 ≤ 2（0 sorry，由对合唯一性）**：
同 (u,v) 纤维、同指标、两两不同 h 不可能有三个——
`h₁+h₂=n/u` 且 `h₁+h₃=n/u` ⇒ `h₂=h₃`。 -/
theorem index_mul_le_two {n u v h₁ h₂ h₃ : ℕ}
    (hn : 1 ≤ n) (hv : 0 < v)
    (hle1 : u * h₁ ≤ n) (hle2 : u * h₂ ≤ n) (hle3 : u * h₃ ≤ n)
    (hdiv1 : v ∣ n - u * h₁) (hdiv2 : v ∣ n - u * h₂) (hdiv3 : v ∣ n - u * h₃)
    (hne12 : h₁ ≠ h₂) (hne13 : h₁ ≠ h₃)
    (hsame12 : u * v + h₁ * ((n - u * h₁) / v)
        = u * v + h₂ * ((n - u * h₂) / v))
    (hsame13 : u * v + h₁ * ((n - u * h₁) / v)
        = u * v + h₃ * ((n - u * h₃) / v)) :
    h₂ = h₃ := by
  obtain ⟨_, hp12⟩ := reflect_involution hn hv hle1 hle2 hdiv1 hdiv2 hne12 hsame12
  obtain ⟨_, hp13⟩ := reflect_involution hn hv hle1 hle3 hdiv1 hdiv3 hne13 hsame13
  rw [← hp12] at hp13
  linarith


/-- **Ω≤4 层恒等（弹药 2T₁=M−L_λ−2T₃，点态）**：
Ω=1..4 时 `2·[Ω=1] = 1 − λ − 2·[Ω=3]`，`λ=(−1)^Ω`。 -/
theorem layer_identity_omega4 (Ω : ℕ) (hΩ : Ω ≤ 4) :
    (2 : ℤ) * (if Ω = 1 then 1 else 0)
      = 1 - (if Ω % 2 = 0 then 1 else -1)
        - 2 * (if Ω = 3 then 1 else 0) := by
  interval_cases Ω <;> simp <;> norm_num


/-! ## N_reflect 非负部分（结构 1(b) 前半）

同指标碰撞对：`ι i = ι j` ⇒ `μ(ι i)=μ(ι j)` ⇒ `μ_i·μ_j = μ_i² ≥ 0`。
有序对 (i,j)+(j,i) 贡献 `2μ² ≥ 0` = core_enum 的 `E_off_pair = 2·N_reflect`。 -/
/-- 同指标对的交叉项非负（0 sorry）。 -/
theorem same_index_pair_nonneg (i j : (ℕ × ℕ) × (ℕ × ℕ))
    (hidx : resonanceIndex i = resonanceIndex j) :
    0 ≤ muR (resonanceIndex i) * muR (resonanceIndex j) := by
  rw [hidx]
  simpa [sq] using (sq_nonneg (muR (resonanceIndex j)))

/-- 对称有序对贡献非负（0 sorry）：同指标时两交叉项均 ≥0。 -/
theorem reflect_pair_ordered_nonneg (i j : (ℕ × ℕ) × (ℕ × ℕ))
    (hidx : resonanceIndex i = resonanceIndex j) :
    0 ≤ muR (resonanceIndex i) * muR (resonanceIndex j)
        + muR (resonanceIndex j) * muR (resonanceIndex i) := by
  have h1 := same_index_pair_nonneg i j hidx
  have h2 := same_index_pair_nonneg j i hidx.symm
  linarith

/-- 碰撞核：`μ(ι i)·μ(ι j)` 在 `ι i = ι j` 时 `= μ(ι i)^2`（0 sorry）。 -/
theorem cross_eq_sq_on_same_index (i j : (ℕ × ℕ) × (ℕ × ℕ))
    (hidx : resonanceIndex i = resonanceIndex j) :
    muR (resonanceIndex i) * muR (resonanceIndex j)
      = muR (resonanceIndex i) ^ 2 := by
  rw [hidx]
  exact (sq (muR (resonanceIndex j))).symm





end B12HfibVaughan
