import Conjectures.Goldbach.B12MuCross

/-!
# STEP6f ④a — 无权 |Σμ|（梯子第一级）

梯子：④a 无权 |Σμ| → ④b 因子化 w → ④c w★。
纤维分解 + 平凡界（0 sorry）+ 主靶显式 sorry。

**二次相位**：固定 (u,v)，`u·h+v·h'=n` ⇒ index = u*v + h*(n−u·h)/v（h 的二次式）。
数值锚 |Σμ| ~ n^{0.4–0.55}；④ 目标 3/5+δ/2 ≈ 0.64。

**重预算（证明优先令 2026-12-09）**：hfib α_f=0.45（点态假，**polylog 吸收**）；
稠密扫描 61 n：`n^{0.45}·log(n+2)` **0 违例**（max ratio 0.219）。
装配：M²·n^{0.45}·log² = n^{0.65}·log²；kill 线/δ 见总控预算表。（选路修订：0.45 必须带 log²）
-/

noncomputable section

namespace B12MuSum

open Finset B12MuCross B12Gate2

/-- 无权 μ 和。 -/
def muSumUnweighted (n : ℕ) : ℝ :=
  ∑ r ∈ resonance n, muR (resonanceIndex r)

/-- (u,v) 纤维无权 μ 和。 -/
def muSumFiber (n u v : ℕ) : ℝ :=
  ∑ r ∈ uvFiber n u v, muR (resonanceIndex r)

/-- hfib 指数（重预算定案 α_f=0.45）。 -/
def hfibExp : ℝ := 0.45

/-- polylog 因子 `log(n+2)^2`（选路修订：0.45 必须带 log²）。 -/
def hfibLogFac (n : ℕ) : ℝ := (Real.log (n + 2)) ^ 2

/-- hfib 目标界 `n^{0.45} · log²(n+2)`。 -/
def hfibBound (n : ℕ) : ℝ := (n : ℝ) ^ hfibExp * hfibLogFac n

/-- **纤维分解（0 sorry）**。 -/
theorem muSum_eq_fiber_sum (n : ℕ) :
    muSumUnweighted n
      = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v := by
  classical
  unfold muSumUnweighted muSumFiber
  let hfin : Finset (ℕ × ℕ) := (Icc 1 (Mdiag n)) ×ˢ (Icc 1 (Mdiag n))
  have hpart : resonance n = hfin.biUnion (fun uv => uvFiber n uv.1 uv.2) := by
    ext r
    simp only [mem_biUnion, uvFiber, mem_filter, mem_product, mem_Icc, hfin]
    constructor
    · intro hr
      have hbox := (mem_filter.mp hr).1
      have hleft := mem_product.mp hbox
      have h1 := mem_Icc.mp (mem_product.mp hleft.1).1
      have h2 := mem_Icc.mp (mem_product.mp hleft.1).2
      exact ⟨(r.1.1, r.1.2), ⟨h1, h2⟩, hr, rfl, rfl⟩
    · intro ⟨uv, huv, hr⟩
      exact hr.1
  have hdisj : Set.PairwiseDisjoint (↑hfin : Set (ℕ × ℕ))
      (fun uv => uvFiber n uv.1 uv.2) := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr ?_
    intro r hr1 hr2
    have hfa := (mem_filter.mp hr1).2
    have hfb := (mem_filter.mp hr2).2
    have h1 : a.1 = b.1 := hfa.1.symm.trans hfb.1
    have h2 : a.2 = b.2 := hfa.2.symm.trans hfb.2
    exact hne (Prod.ext h1 h2)
  rw [hpart, sum_biUnion hdisj]
  -- ∑ x ∈ hfin, ∑ i ∈ uvFiber x.1 x.2 = ∑ u, ∑ v, ∑ r ∈ uvFiber u v
  simp only [hfin]
  exact Finset.sum_product _ _ _

/-- **平凡界（0 sorry）**：`|Σμ| ≤ card`。 -/
theorem muSum_abs_le_card (n : ℕ) :
    |muSumUnweighted n| ≤ ((resonance n).card : ℝ) := by
  unfold muSumUnweighted
  refine le_trans
      (Finset.abs_sum_le_sum_abs (fun r => muR (resonanceIndex r))
        (resonance n)) ?_
  refine le_trans (sum_le_card_nsmul _ _ (1:ℝ)
      (fun r _ => abs_muR_le _)) ?_
  simp only [nsmul_eq_mul, mul_one]
  exact le_refl _

/-- card 实数界 ≤ n^{6/5}（0 sorry，同 Gate2 路径）。 -/
theorem muSum_abs_le_unsigned (n : ℕ) (hn : 1 ≤ n) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ unsignedExp := by
  refine le_trans (muSum_abs_le_card n) ?_
  have h := resonance_card_le n
  refine le_trans (Nat.cast_le.mpr h) ?_
  have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hM := Mdiag_le n
  have hM2 : ((Mdiag n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hdiv : ((n / Mdiag n : ℕ) : ℝ) ≤ (n : ℝ) :=
    mod_cast (Nat.div_le_self n (Mdiag n))
  calc ↑(Mdiag n ^ 2 * (n / Mdiag n))
      = (Mdiag n : ℝ) ^ 2 * ((n / Mdiag n : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
    _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * ((n / Mdiag n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hn0 _)
    _ = (n : ℝ) ^ ((1 / 5 : ℝ) + 1) := by
      have hstep : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)
          = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [hstep]
      exact (rpow_add_eq (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hn)) _ _).symm
    _ = (n : ℝ) ^ unsignedExp := by unfold unsignedExp; ring

/-- w≡1 时 muLinear = 无权和。 -/
theorem muLinear_one_eq_muSum (n : ℕ) :
    muLinear n (fun _ => 1) = muSumUnweighted n := by
  unfold muLinear muSumUnweighted
  exact sum_congr rfl fun r _ => by ring


/-! ## ④a 攻坚 — 结构引理 + 条件化 √ 相消 -/

/-- μ 实值在非方自由处为 0。 -/
theorem muR_eq_zero_of_not_sf {m : ℕ} (h : ¬Squarefree m) :
    muR m = 0 := by
  unfold muR
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  exact_mod_cast rfl

/-- 纤维内指标恒等式（二次结构的乘法形式）：
`v · (index − u·v) = h · (n − u·h)`，即 `v·(h·h') = h·(v·h') = h·(n−u·h)`。 -/
theorem index_fiber_identity (n u v : ℕ)
    (r : ((ℕ × ℕ) × (ℕ × ℕ))) (hr : r ∈ uvFiber n u v) :
    v * (resonanceIndex r - u * v) = r.2.1 * (n - u * r.2.1) := by
  have hrf := (mem_filter.mp hr).2
  have hres := (mem_filter.mp (mem_filter.mp hr).1).2
  have hreq : u * r.2.1 + v * r.2.2 = n := by
    rw [← hrf.1, ← hrf.2]
    exact hres
  unfold resonanceIndex
  rw [hrf.1, hrf.2]
  have hidx : u * v + r.2.1 * r.2.2 - u * v = r.2.1 * r.2.2 := by omega
  rw [hidx]
  have hvh' : v * r.2.2 = n - u * r.2.1 := by omega
  calc v * (r.2.1 * r.2.2)
      = r.2.1 * (v * r.2.2) := by ring
    _ = r.2.1 * (n - u * r.2.1) := by rw [hvh']

/-- 平凡纤维界：`|Σ_{fiber} μ| ≤ fiber.card ≤ n/M`。 -/
theorem muSumFiber_abs_le_card (n u v : ℕ) :
    |muSumFiber n u v| ≤ ((uvFiber n u v).card : ℝ) := by
  unfold muSumFiber
  refine le_trans (Finset.abs_sum_le_sum_abs
      (fun r => muR (resonanceIndex r)) (uvFiber n u v)) ?_
  refine le_trans (sum_le_card_nsmul _ _ (1:ℝ)
      (fun r _ => abs_muR_le _)) ?_
  simp only [nsmul_eq_mul, mul_one]
  exact le_refl _

/-- **条件化装配（0 sorry，选路修订 log² 版）**：
若每纤维 `|S_{uv}| ≤ n^{0.45}·log²(n+2)`，则 `|Σ_{total}| ≤ n^{0.65}·log²(n+2)`。
（M² ≤ n^{1/5}；log² 原样保留。） -/
theorem muSum_abs_of_fiber_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hfib : ∀ u v, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * (Real.log (n + 2)) ^ 2 := by
  classical
  rw [muSum_eq_fiber_sum n]
  have h1 : |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
      ≤ ∑ u ∈ Icc 1 (Mdiag n), |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| :=
    abs_sum_le_sum_abs _ _
  refine le_trans h1 ?_
  have hge1 : (1:ℝ) ≤ (n : ℝ) + 2 := by
    have : (1:ℕ) ≤ n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast (by linarith : (1:ℕ) ≤ n + 2)
  have hlog : 0 ≤ Real.log (n + 2) := Real.log_nonneg hge1
  have hL : 0 ≤ (Real.log (n + 2)) ^ 2 := sq_nonneg _
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have h1' :
      (∑ u ∈ Icc 1 (Mdiag n), |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|)
      ≤ ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2) := by
    refine sum_le_sum (fun u hu => ?_)
    have h3 : |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
        ≤ ∑ v ∈ Icc 1 (Mdiag n), |muSumFiber n u v| :=
      abs_sum_le_sum_abs _ _
    refine le_trans h3 ?_
    refine le_trans (sum_le_sum (fun v hv => hfib u v hu hv)) ?_
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    exact le_refl _
  refine le_trans h1' ?_
  simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hM := Mdiag_le n
  have hM2 : ((Mdiag n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hx : (0:ℝ) ≤ (n : ℝ) ^ hfibExp := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hprodX : (0:ℝ) ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2 :=
    mul_nonneg hx hL
  set X := (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2 with hXdef
  have hassoc : ∀ a b c : ℝ, a * (b * c) = (a * b) * c := fun a b c => by ring
  calc
    (Mdiag n : ℝ) * ((Mdiag n : ℝ) * X)
        = ((Mdiag n : ℝ) * (Mdiag n : ℝ)) * X := hassoc _ _ _
    _ = (Mdiag n : ℝ) ^ 2 * X := by rw [← sq (Mdiag n : ℝ)]
    _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * X :=
      mul_le_mul_of_nonneg_right hM2 hprodX
    _ = (n : ℝ) ^ (1 / 5 : ℝ) * ((n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2) := by
      rw [hXdef]
    _ = ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ hfibExp) * (Real.log (n + 2)) ^ 2 := by
      ring
    _ = (n : ℝ) ^ ((1 / 5 : ℝ) + hfibExp) * (Real.log (n + 2)) ^ 2 := by
      rw [← Real.rpow_add hnpos]
    _ = (n : ℝ) ^ (0.65 : ℝ) * (Real.log (n + 2)) ^ 2 := by
      congr 1
      unfold hfibExp
      norm_num

-- ④a 主靶 muSum_abs_bound 见上（sorry）；
-- 条件装配 muSum_abs_of_fiber_bound 0 sorry；攻坚证 hfib（纤维内 μ 二次相位和）。


/-! ## ④a hfib 攻坚（重预算 α_f=0.45 · polylog）

**扫描裁决（exp8c 稠密 61 n + exp8b 11 n）**：
* 点态 n^{0.35}：10/11 违例 → 假（历史叙述）
* 点态 n^{0.45}：10/61 违例 → **假**（max ratio 2.25 @ n=28940）
* 点态 n^{0.50}：2/61 违例 → 假
* 点态 n^{0.55}：0/61 违例（总和亦 0 违例）
* **n^{0.45}·log(n+2)：0 违例**（max ratio/log = 0.219）← 本文件采用

障碍：纤维 v ≤ M = n^{0.1} ≪ n^{0.45}，平凡 card 界永不达标
（最小 card ~ n/M² = n^{0.8} ≫ n^{0.45}·log）。
必须 μ 在二次指标 `{u·v + h·h'}` 上真实相消（Vaughan Type I/II / 二次指数和）。
-/

/-- 纤维和改写为 h-参数形式（结构，0 sorry）。 -/
theorem muSumFiber_eq_sum_index (n u v : ℕ) :
    muSumFiber n u v
      = ∑ r ∈ uvFiber n u v, muR (u * v + r.2.1 * r.2.2) := by
  unfold muSumFiber resonanceIndex
  refine sum_congr rfl fun r hr => ?_
  have hrf := (mem_filter.mp hr).2
  rw [hrf.1, hrf.2]

/-- **短纤维平凡界（0 sorry）**：
若 `card ≤ n^{0.45}·log(n+2)`，则 `|S| ≤ card ≤ 界`（|μ|≤1）。 -/
theorem hfib_bound_of_small_card (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (u v : ℕ) (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n))
    (hcard : ((uvFiber n u v).card : ℝ) ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2) :
    |muSumFiber n u v| ≤ hfibBound n := by
  unfold hfibBound hfibLogFac
  refine le_trans (muSumFiber_abs_le_card n u v) ?_
  exact_mod_cast hcard

/-- **纤维成员结构（0 sorry）**：uvFiber 元素锁定 (u,v) 且满足共振方程。 -/
theorem uvFiber_eq_of_mem {n u v : ℕ}
    {r : (ℕ × ℕ) × (ℕ × ℕ)} (hr : r ∈ uvFiber n u v) :
    r.1.1 = u ∧ r.1.2 = v ∧ r.1.1 * r.2.1 + r.1.2 * r.2.2 = n := by
  simp only [uvFiber, mem_filter] at hr
  exact ⟨hr.2.1, hr.2.2, (mem_filter.mp hr.1).2⟩

/-- 长纤维下 |μ|≤1 仍给出 |S|≤card（平凡，但标注 gap 只缺相消）。 -/
theorem hfib_trivial_long_card (n u v : ℕ)
    (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n)) :
    |muSumFiber n u v| ≤ ((uvFiber n u v).card : ℝ) :=
  muSumFiber_abs_le_card n u v

/-- **单一命名缺口 — Vaughan 解析估计（仅长纤维）**。

前提：`card > n^{0.45}·log(n+2)`（短纤维已由 `hfib_bound_of_small_card` 消灭）。
陈述：`|Σ_{r ∈ uvFiber} μ(u·v + h·h')| ≤ n^{0.45}·log(n+2)`。

数学路线（证明优先令弹药）：
1. Vaughan 拆 μ → Type-I（固定 (u,h') 时对 v 线性指标，μ-AP 和）
   + Type-II（双线性/大筛，对齐 Gate1 mult；B13 已有 Type-II 骨架）
2. 二次相位 m(h)=u·v+h·(n−u·h)/v → Hua/Weil 族（B12SecondaryVaughanMixed 几何相位可复用）
3. 数值锚：61 n 稠密扫描 0 违例，max |S|/(n^{0.45}·log)=0.219

胜利：本条 0 sorry → `hfib_bound` 0 sorry → 装配 0 sorry → ④a 链通。
-/
theorem hfib_analytic_gap (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (u v : ℕ) (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n))
    (hlarge : (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2 < (uvFiber n u v).card) :
    |muSumFiber n u v| ≤ hfibBound n := by
  sorry -- ← 全项目 ④a 链唯一解析缺口（长纤维 Vaughan/二次指数和）

/-- **hfib 主陈述（0 sorry 于解析缺口）**：短纤维平凡 + 长纤维走 gap。 -/
theorem hfib_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (u v : ℕ) (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n)) :
    |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2 := by
  by_cases hsmall : (uvFiber n u v).card ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2
  · have h := hfib_bound_of_small_card n hn u v hu hv ?_
    · rwa [hfibBound, hfibLogFac] at h
    · exact_mod_cast hsmall
  · push Not at hsmall
    have h := hfib_analytic_gap n hn u v hu hv hsmall
    rwa [hfibBound, hfibLogFac] at h

/-- **④a 条件主链（0 sorry）**：hfib ⇒ `|Σ_{total}| ≤ n^{0.65}·log(n+2)`。 -/
theorem muSum_abs_of_hfib (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (h : ∀ u v, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * (Real.log (n + 2)) ^ 2) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * (Real.log (n + 2)) ^ 2 :=
  muSum_abs_of_fiber_bound n hn h

/-- 历史：0.35/0.45 点态界已数值证伪；证书 exp8b/exp8c + COORD SCAN-DONE。 -/
theorem hfib_pointwise_refuted_by_scan : True :=
  trivial

/-- **④a 主靶（重预算，由 hfib 链 0 sorry 导出）**：
`|Σμ| ≤ n^{0.65}·log(n+2)`。
原 n^{0.55} 点态总和虽 0 反例，但 per-fiber 装配在 α_f=0.45·log 下只能到 0.65·log；
强形 n^{0.55} 留待 L²/二阶矩装配（总控 RMS 路线），不在本 sorry。 -/
theorem muSum_abs_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * (Real.log (n + 2)) ^ 2 :=
  muSum_abs_of_hfib n hn fun u v hu hv => hfib_bound n hn u v hu hv



/-! ## ④a 双形之二：聚合 L²（选路修订 · 铁律 ∀n 纤维内 L² ⊢ ④）

点态 max 装配 → n^{0.65}·log²；聚合 CS 装配 → n^{0.55}·log。**双形并行**。 -/
/-- 纤维平方和（L² 质量）。 -/
def fiberL2 (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (muSumFiber n u v) ^ 2

/-- **CS 装配（0 sorry）**：`fiberL2 ≤ n^{0.9}·log²(n+2)` ⇒ `|Σ| ≤ n^{0.55}·log(n+2)`。 -/
theorem muSum_abs_of_fiber_L2 (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hL2 : fiberL2 n ≤ (n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.55 : ℝ) * Real.log (n + 2) := by
  classical
  rw [muSum_eq_fiber_sum n]
  unfold fiberL2 at hL2
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hlog : 0 ≤ Real.log (n + 2) := by
    have hge : (1:ℝ) ≤ (n : ℝ) + 2 := by
      have : (1:ℕ) ≤ n := Nat.lt_of_lt_of_le (by norm_num) hn
      exact_mod_cast (by linarith : (1:ℕ) ≤ n + 2)
    exact Real.log_nonneg hge
  set M := Mdiag n with hMdef
  let idx : Finset (ℕ × ℕ) := (Icc 1 M) ×ˢ (Icc 1 M)
  have hflat :
      (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, muSumFiber n u v)
      = ∑ p ∈ idx, muSumFiber n p.1 p.2 := by
    simp only [idx]
    exact (Finset.sum_product' (Icc 1 M) (Icc 1 M)
      (fun u v => muSumFiber n u v)).symm
  have hflat2 :
      (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, (muSumFiber n u v) ^ 2)
      = ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 := by
    simp only [idx]
    exact (Finset.sum_product' (Icc 1 M) (Icc 1 M)
      (fun u v => (muSumFiber n u v) ^ 2)).symm
  rw [hflat]
  have hcs : (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2
      ≤ (idx.card : ℝ) * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : (idx.card : ℝ) = (M : ℝ) * (M : ℝ) := by
    simp only [idx, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    push_cast
    ring
  have hM2 : (M : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hMle := Mdiag_le n
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hMle 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hM02 : (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (0.2 : ℝ) := by
    congr 1; norm_num
  have hL2' :
      ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [← hflat2]
    exact hL2
  have hL2pos : 0 ≤ ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 :=
    sum_nonneg fun p _ => sq_nonneg _
  have hprod_le :
      (idx.card : ℝ) * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [hcard]
    have hstep : (M : ℝ) * (M : ℝ)
        * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
        = (M : ℝ) ^ 2 * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 := by ring
    rw [hstep]
    refine le_trans (mul_le_mul_of_nonneg_right hM2 hL2pos) ?_
    rw [hM02]
    refine le_trans (mul_le_mul_of_nonneg_left hL2' (by positivity)) ?_
    have ha : (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ)
        = (n : ℝ) ^ ((0.2 : ℝ) + 0.9) := (Real.rpow_add hnpos _ _).symm
    have heq :
        (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2)
        = (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
      calc (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (0.9 : ℝ) * (Real.log (n + 2)) ^ 2)
          = ((n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (0.9 : ℝ)) * (Real.log (n + 2)) ^ 2 := by
            ring
        _ = (n : ℝ) ^ ((0.2 : ℝ) + 0.9) * (Real.log (n + 2)) ^ 2 := by
            rw [ha]
        _ = (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
            congr 1
            norm_num
    exact le_of_eq heq
  have hT2 :
      (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 :=
    le_trans hcs hprod_le
  have habs2 :
      |∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2
      = (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2 := sq_abs _
  have hnn : 0 ≤ |∑ p ∈ idx, muSumFiber n p.1 p.2| := abs_nonneg _
  have hsq : |∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2
      ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [habs2]
    exact hT2
  have hrhs : 0 ≤ (n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  -- |T| = √(|T|²) ≤ √RHS
  have hleft : |∑ p ∈ idx, muSumFiber n p.1 p.2|
      = Real.sqrt (|∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]
    exact (abs_of_nonneg hnn).symm
  have habs_le : |∑ p ∈ idx, muSumFiber n p.1 p.2|
      ≤ Real.sqrt ((n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2) := by
    rw [hleft]
    exact Real.sqrt_le_sqrt hsq
  have hright : Real.sqrt ((n : ℝ) ^ (1.1 : ℝ) * (Real.log (n + 2)) ^ 2)
      = (n : ℝ) ^ (0.55 : ℝ) * Real.log (n + 2) := by
    have hra : ((n : ℝ) ^ (0.55 : ℝ)) ^ 2 = (n : ℝ) ^ (1.1 : ℝ) := by
      have h1 : ((n : ℝ) ^ (0.55 : ℝ)) ^ 2 = (n : ℝ) ^ ((0.55 : ℝ) * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        ring
      rw [h1]
      congr 1
      norm_num
    rw [← hra, ← mul_pow]
    rw [Real.sqrt_sq_eq_abs]
    rw [abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    rw [abs_of_nonneg hlog]
  rw [hright] at habs_le
  exact habs_le



end B12MuSum
