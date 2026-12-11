import Conjectures.Goldbach.FrontierType2B2B4

/-!
# `B12ArcTools`：66maer 两小件的 b12 自建形式化

本文件独立重建 discussion #9481（66maer，2026-12-10）所称"已通过 Lean 4.36.0
检查"的两个小件，并在 b12 的波/相位/弧结构上给出自包含的 0-sorry 版本：

1. **弧宽换元（arc width substitution）**。
   b12 的 `wide` 弧由分母 `q`、中心 `a/q`、半宽 `H/(q n)` 定义
   （`DyadicMixedB4ArcGeometry.wide`）。我们定义折叠坐标
   `arcFold n q a H θ = a/q + (H/(q n)) · θ`，证明它把标准区间 `[-1,1]`
   双射到该弧上（`arcFold_mem_arcSet_iff`、`arcSet_eq_image_arcFold`、
   `arcFold_injective`），并给出显式 Jacobian 的积分换元
   `∫_arc f = (H/(q n)) · ∫_{-1}^{1} f(a/q + (H/(q n))·θ)`
   （`integral_arcFold`；`[0,1]` 版本 `integral_arcFold_unit`，Jacobian `2H/(q n)`）。
   对 b12 的目标相位 `phase (-(n·t))`，折叠后
   `phase(-(n)(a/q + (H/(q n))θ)) = phase(-(n·a/q)) · phase(-(H/q)·θ)`：
   弧心字符因子与"归一化目标频率 `H/q`"分离（`targetPhase_arcFold`）。
   对 b12 的波 `wave u l r t = Σ_h phase((u·h)·t)`，折叠把每个模式拆成
   弧心相位与宽度归一化相位（`wave_arcFold`），并给出目标相位投影
   （`arcProjection_fold`）。

2. **弧区投影的字符消失判据（character vanishing criterion）**。
   定义弧心字符投影
   `arcCharProj q χ h = Σ_{a ∈ numSet q} χ(a) · phase(h·a/q)`，
   即 b12 宽弧中心 `a/q`（`numSet q` 为既约分子集）上的
   Gauss–Ramanujan 配对。证明：
   - `arcCharProj q χ h` 就是 `χ` 带加法特征位移的 Gauss 和
     （`arcCharProj_eq_gaussSum`）；
   - 若 `χ` 本原（primitive）且 `h` 模 `q` 不可逆（`¬ h.Coprime q`），则
     `arcCharProj q χ h = 0`（`arcCharProj_eq_zero_of_not_coprime`）：
     这是"非匹配字符通道消失"的 Gauss 和判据（本原乘法特征 ×
     非本原加法特征）；
   - 若 `h` 模 `q` 可逆，则 `arcCharProj q χ h = χ⁻¹(h)·τ(χ)`，且
     `‖τ(χ)‖ = √q ≠ 0`（`arcCharProj_eq_inv_mul_base_of_coprime`、
     `arcCharProj_base_ne_zero`），于是有尖锐二分
     `arcCharProj q χ h = 0 ↔ ¬ h.Coprime q`（`arcCharProj_eq_zero_iff`）；
   - 非主特征在零频（平凡加法特征）处消失：
     `arcCharProj q χ 0 = 0`（`arcCharProj_zero_of_ne_one`）。

两件的合流（`sum_arcCenter_character_wave`）：把 b12 的波在弧心集合上用
特征权求和，折叠后得到
`Σ_a χ(a)·wave(a/q+(H/(qn))θ) = Σ_h phase((u·h)(H/(qn))θ)·arcCharProj q χ (u·h)`；
于是本原 `χ` 下只有 `u·h` 与 `q` 互素的频率通道存活
（`sum_arcCenter_character_wave_eq_matching`）。

## 与 66maer 原语的对应与差异

- 66maer 原文只说"弧区投影的字符消失判据和弧宽换元已分别通过 Lean 4.36.0
  检查"，未给仓库、模块或精确陈述；本文件是按 b12 结构自建的模型版本，
  不是其源码的转写（其 Lean 声明迄今不可核实）。
- 原文括注"`q ∤ h` 时 `Σ_a χ(a)e(ah/q)=0` 之类"若按字面理解对一般本原
  `χ` **不成立**（例如 `h ≡ 1 (mod q)` 时为 `τ(χ) ≠ 0`）。正确的消失判据是把
  "`q ∤ h`"换成"`h` 模 `q` 不可逆"（`gcd(h,q)>1`），并保留 `χ` 本原假设；
  `q ∣ h` 只是该判据的特殊情形。本文件采用正确版本并在报告中登记差异。
- b12 的 longLong 块没有 Dirichlet 特征，只有 `lowMoebiusWeight·μ·log`
  权重；本文件的两件是"折叠弧区 + 弧心字符投影"的局部工具，不直接给出
  区段一的上界 `n^{1+o(1)}(Y^{-1}+H·B₂/n)`，也不触碰 LL 的 μ 相消缺口。
-/

noncomputable section

namespace B12ArcTools

open Finset

/-! ## 1. 弧区几何与弧宽换元 -/

/-- b12 `wide` 弧的半宽：`H/(q n)`。 -/
def arcWidth (n q H : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * (n : ℝ))

/-- b12 `wide` 弧的中心：`a/q`。 -/
def arcCenter (q a : ℕ) : ℝ := (a : ℝ) / (q : ℝ)

/-- 分母 `q`、中心 `a/q`、半宽 `H/(q n)` 的弧；它是
`DyadicMixedB4ArcGeometry.wide` 的组成单元。 -/
def arcSet (n q a H : ℕ) : Set ℝ := {t : ℝ | |t - arcCenter q a| ≤ arcWidth n q H}

/-- 折叠坐标 `t = a/q + (H/(q n))·θ`，把 `θ ∈ [-1,1]` 映到弧上。 -/
def arcFold (n q a H : ℕ) (θ : ℝ) : ℝ := arcCenter q a + arcWidth n q H * θ

/-- 以 `[0,1]` 为标准参数的同一折叠：`t = a/q + (H/(q n))·(2s-1)`。 -/
def arcFold01 (n q a H : ℕ) (s : ℝ) : ℝ := arcCenter q a + arcWidth n q H * (2 * s - 1)

/-- b12 的 `wide` 恰是其组成弧的并。 -/
theorem mem_wide_iff (n B H : ℕ) (t : ℝ) :
    t ∈ DyadicMixedB4ArcGeometry.wide n B H ↔
      ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ t ∈ arcSet n q a H := by
  rfl

/-- 折叠坐标落在弧内当且仅当标准参数落在 `[-1,1]`。 -/
theorem arcFold_mem_arcSet_iff (n q a H : ℕ) (θ : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < H) :
    arcFold n q a H θ ∈ arcSet n q a H ↔ |θ| ≤ 1 := by
  have hδ : 0 < arcWidth n q H := by
    unfold arcWidth
    positivity
  rw [arcSet, Set.mem_ofPred_eq, arcFold,
    show arcCenter q a + arcWidth n q H * θ - arcCenter q a
        = arcWidth n q H * θ by ring,
    abs_mul, abs_of_pos hδ, mul_le_iff_le_one_right hδ]

/-- 折叠映射是单射（半宽严格为正）。 -/
theorem arcFold_injective (n q a H : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < H) :
    Function.Injective (arcFold n q a H) := by
  have hδ : arcWidth n q H ≠ 0 := by
    unfold arcWidth
    positivity
  intro θ₁ θ₂ h
  have h' : arcWidth n q H * θ₁ = arcWidth n q H * θ₂ := by
    have := congrArg (fun x : ℝ => x - arcCenter q a) h
    simpa only [arcFold, add_sub_cancel_left] using this
  exact mul_left_cancel₀ hδ h'

/-- 弧恰是标准区间 `[-1,1]` 在折叠映射下的像。 -/
theorem arcSet_eq_image_arcFold (n q a H : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < H) :
    arcSet n q a H = arcFold n q a H '' Set.Icc (-1 : ℝ) 1 := by
  have hδ : 0 < arcWidth n q H := by
    unfold arcWidth
    positivity
  have hδne : arcWidth n q H ≠ 0 := ne_of_gt hδ
  ext t
  constructor
  · intro ht
    refine ⟨(t - arcCenter q a) / arcWidth n q H, ?_, ?_⟩
    · rw [Set.mem_Icc]
      have ht' : |t - arcCenter q a| ≤ arcWidth n q H := ht
      rw [abs_le] at ht'
      constructor
      · rw [le_div_iff₀ hδ]
        linarith [ht'.1]
      · rw [div_le_iff₀ hδ]
        linarith [ht'.2]
    · unfold arcFold
      field_simp
      ring
  · rintro ⟨θ, hθ, rfl⟩
    rw [Set.mem_Icc] at hθ
    rw [arcFold_mem_arcSet_iff n q a H θ hn hq hH]
    exact abs_le.mpr hθ

/-- **弧宽换元**（显式 Jacobian）：弧上的积分等于标准区间 `[-1,1]` 上的
加权积分，权为半宽 `δ = H/(q n)`。 -/
theorem integral_arcFold (f : ℝ → ℂ) (n q a H : ℕ)
    (_hn : 0 < n) (_hq : 0 < q) (_hH : 0 < H) :
    (∫ t in (arcCenter q a - arcWidth n q H)..(arcCenter q a + arcWidth n q H), f t)
      = arcWidth n q H * ∫ θ in (-1 : ℝ)..1, f (arcFold n q a H θ) := by
  have hsmul := intervalIntegral.smul_integral_comp_add_mul (f := f)
    (a := (-1 : ℝ)) (b := (1 : ℝ)) (c := arcWidth n q H) (d := arcCenter q a)
  rw [show arcCenter q a + arcWidth n q H * (-1 : ℝ)
        = arcCenter q a - arcWidth n q H by ring,
      show arcCenter q a + arcWidth n q H * (1 : ℝ)
        = arcCenter q a + arcWidth n q H by ring,
      Complex.real_smul] at hsmul
  exact hsmul.symm

/-- **弧宽换元**的 `[0,1]` 版本：Jacobian 为 `2·H/(q n)`。 -/
theorem integral_arcFold_unit (f : ℝ → ℂ) (n q a H : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < H) :
    (∫ t in (arcCenter q a - arcWidth n q H)..(arcCenter q a + arcWidth n q H), f t)
      = (2 * arcWidth n q H) *
          ∫ s in (0 : ℝ)..1, f (arcFold01 n q a H s) := by
  have hsmul := intervalIntegral.smul_integral_comp_add_mul
    (f := fun θ : ℝ => f (arcFold n q a H θ))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ)) (d := (-1 : ℝ))
  have h01 : (∫ s in (0 : ℝ)..1, f (arcFold n q a H (-1 + 2 * s)))
      = ∫ s in (0 : ℝ)..1, f (arcFold01 n q a H s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    congr 1
    unfold arcFold arcFold01 arcCenter
    ring
  rw [h01,
    show (-1 : ℝ) + 2 * (0 : ℝ) = -1 by norm_num,
    show (-1 : ℝ) + 2 * (1 : ℝ) = 1 by norm_num] at hsmul
  have htwo : (∫ θ in (-1 : ℝ)..1, f (arcFold n q a H θ))
      = (2 : ℂ) * ∫ s in (0 : ℝ)..1, f (arcFold01 n q a H s) := by
    rw [← hsmul, Complex.real_smul,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
  rw [integral_arcFold f n q a H hn hq hH, htwo]
  ring

/-- 相位加法公式：`phase (x + y) = phase x * phase y`。 -/
theorem phase_add (x y : ℝ) :
    DyadicMixedB4Geometric.phase (x + y)
      = DyadicMixedB4Geometric.phase x * DyadicMixedB4Geometric.phase y := by
  unfold DyadicMixedB4Geometric.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **目标相位折叠**：在弧上写 `t = a/q + (H/(q n))·θ`，b12 的目标相位
`phase(-(n·t))` 分解为弧心字符因子 `phase(-(n·a/q))` 与归一化相位
`phase(-(H/q)·θ)`；归一化频率 `H/q` 与 `n` 无关。 -/
theorem targetPhase_arcFold (n q a H : ℕ) (θ : ℝ)
    (hn : 0 < n) (hq : 0 < q) :
    DyadicMixedB4Geometric.phase (-(n : ℝ) * arcFold n q a H θ)
      = DyadicMixedB4Geometric.phase (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          DyadicMixedB4Geometric.phase (-((H : ℝ) / (q : ℝ)) * θ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have harg : -(n : ℝ) * arcFold n q a H θ
      = -(n : ℝ) * ((a : ℝ) / (q : ℝ)) + (-((H : ℝ) / (q : ℝ)) * θ) := by
    unfold arcFold arcCenter arcWidth
    field_simp
    ring
  rw [harg, phase_add]

/-- **波折叠**：b12 的波 `wave u l r t = Σ_h phase((u·h)·t)` 在折叠坐标下
拆成弧心相位与宽度归一化相位的乘积。 -/
theorem wave_arcFold (u l r n q a H : ℕ) (θ : ℝ) :
    DyadicMixedB4Geometric.wave u l r (arcFold n q a H θ)
      = ∑ h ∈ Ioc l r,
          DyadicMixedB4Geometric.phase (((u * h : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) *
            DyadicMixedB4Geometric.phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ) := by
  unfold DyadicMixedB4Geometric.wave
  refine Finset.sum_congr rfl fun h _ => ?_
  have harg : ((u * h : ℕ) : ℝ) * arcFold n q a H θ
      = ((u * h : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))
        + ((u * h : ℕ) : ℝ) * arcWidth n q H * θ := by
    unfold arcFold arcCenter
    ring
  rw [harg, phase_add]

/-- **目标相位投影的折叠形式**：弧上 `wave · phase(-n·t)` 的积分化为标准区间
`[-1,1]` 上的同一被积函数（显式 Jacobian `H/(q n)`）。 -/
theorem arcProjection_fold (u l r n q a H : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hH : 0 < H) :
    (∫ t in (arcCenter q a - arcWidth n q H)..(arcCenter q a + arcWidth n q H),
        DyadicMixedB4Geometric.wave u l r t * DyadicMixedB4Geometric.phase (-(n : ℝ) * t))
      = arcWidth n q H * ∫ θ in (-1 : ℝ)..1,
          DyadicMixedB4Geometric.wave u l r (arcFold n q a H θ) *
            DyadicMixedB4Geometric.phase (-(n : ℝ) * arcFold n q a H θ) := by
  exact integral_arcFold
    (fun t : ℝ => DyadicMixedB4Geometric.wave u l r t *
      DyadicMixedB4Geometric.phase (-(n : ℝ) * t)) n q a H hn hq hH

/-! ## 2. 弧区投影的字符消失判据 -/

open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry

/-- 弧心字符投影：在 b12 宽弧的既约中心 `a/q` 上，以 Dirichlet 特征 `χ`
加权的加法相位配对
`Σ_{a ∈ numSet q} χ(a) · phase(h·a/q)`。 -/
def arcCharProj (q : ℕ) (χ : DirichletCharacter ℂ q) (h : ℕ) : ℂ :=
  ∑ a ∈ numSet q, χ (a : ZMod q) * phase ((h : ℝ) * ((a : ℝ) / (q : ℝ)))

/-- 主特征通道就是 Ramanujan 和：`arcCharProj q 1 h = c_q(h)`。 -/
theorem arcCharProj_one_eq_ramanujan {q : ℕ} [NeZero q] (h : ℕ) :
    arcCharProj q (1 : DirichletCharacter ℂ q) h
      = DyadicMixedB4ArcCenters.ramanujan q (h : ℤ) := by
  classical
  unfold arcCharProj DyadicMixedB4ArcCenters.ramanujan
  refine Finset.sum_congr rfl fun a ha => ?_
  have hcop : a.Coprime q := by
    have ha' := ha
    simp only [numSet, Finset.mem_filter] at ha'
    exact ha'.2
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  rw [MulChar.one_apply hunit, one_mul]
  congr 1

/-- `arcCharProj q χ h` 是 `χ` 带加法特征位移 `h` 的 Gauss 和：
`Σ_{a ∈ range q} χ(a)·e(h·a/q) = τ(χ, mulShift h)`。 -/
theorem arcCharProj_eq_gaussSum {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (h : ℕ) :
    arcCharProj q χ h
      = gaussSum χ (ZMod.stdAddChar.mulShift (h : ZMod q)) := by
  classical
  have hnum := DyadicMixedB4Ramanujan.numSet_eq_coprime_filter hq
  rw [arcCharProj, hnum, Finset.sum_filter]
  trans ∑ a ∈ range q,
      χ (a : ZMod q) * BombieriVinogradov.LargeSieve.additivePhase
        ((h : ℝ) * (a : ℝ) / (q : ℝ))
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hc
    · rw [DyadicMixedB4Ramanujan.phase_eq_additivePhase]
      congr 2
      ring
    · have hnu : ¬ IsUnit (a : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime a q).mp hu)
      rw [MulChar.map_nonunit χ hnu]
      simp
  · rw [← DyadicMixedB4GaussLift.gaussSum_as_fraction_sum (d := q) χ h]

set_option maxHeartbeats 600000 in
/-- **字符消失判据（核心）**：本原特征 `χ` 与模 `q` 不可逆的频率 `h`
（`gcd(h,q) > 1`）配对时，弧心投影为零。这是 Gauss 和
"本原乘法特征 × 非本原加法特征 = 0" 的 b12 弧区形式。 -/
theorem arcCharProj_eq_zero_of_not_coprime {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {h : ℕ}
    (hh : ¬ Nat.Coprime h q) :
    arcCharProj q χ h = 0 := by
  rw [arcCharProj_eq_gaussSum hq]
  have hnp : ¬ AddChar.IsPrimitive
      ((ZMod.stdAddChar (N := q)).mulShift (h : ZMod q)) :=
    AddChar.not_isPrimitive_mulShift (ZMod.stdAddChar (N := q)) (r := (h : ZMod q))
      (fun hu => hh ((ZMod.isUnit_iff_coprime h q).mp hu))
  exact gaussSum_eq_zero_of_isPrimitive_of_not_isPrimitive
    (N := q) (R := ℂ) (e := (ZMod.stdAddChar (N := q)).mulShift (h : ZMod q)) (χ := χ) hχ hnp

/-- **匹配通道公式**：本原特征 `χ` 与模 `q` 可逆的频率 `h` 配对时，
投影等于特征因子 `χ⁻¹(h)` 乘基态 Gauss 和 `arcCharProj q χ 1`。 -/
theorem arcCharProj_eq_inv_mul_base_of_coprime {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) {h : ℕ} (hc : Nat.Coprime h q) :
    arcCharProj q χ h = χ⁻¹ (h : ZMod q) * arcCharProj q χ 1 := by
  have hunit : IsUnit (h : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hc
  let u : (ZMod q)ˣ := hunit.unit
  have hu : (u : ZMod q) = (h : ZMod q) := hunit.unit_spec
  rw [arcCharProj_eq_gaussSum hq, arcCharProj_eq_gaussSum hq,
    Nat.cast_one, AddChar.mulShift_one]
  have hmul : ZMod.stdAddChar.mulShift (h : ZMod q)
      = ZMod.stdAddChar.mulShift (u : ZMod q) := by rw [hu]
  rw [hmul, gaussSum_mulShift_eq χ ZMod.stdAddChar u, hu]

/-- 本原特征 `χ`（`q > 1`）的基态 Gauss 和非零：`‖τ(χ)‖ = √q`。 -/
theorem arcCharProj_base_ne_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    arcCharProj q χ 1 ≠ 0 := by
  rw [arcCharProj_eq_gaussSum hq, Nat.cast_one, AddChar.mulShift_one]
  intro hzero
  have hnorm := DirichletCharacter.norm_gaussSum_stdAddChar (N := q) (χ := χ) hχ
  rw [hzero, norm_zero] at hnorm
  have hpos : (0 : ℝ) < Real.sqrt (q : ℝ) := by
    rw [Real.sqrt_pos]
    exact_mod_cast (by omega : 0 < q)
  exact (ne_of_gt hpos) hnorm.symm

/-- 非主特征在零频（平凡加法特征）处消失：`Σ_{a ∈ numSet q} χ(a) = 0`。 -/
theorem arcCharProj_zero_of_ne_one {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    arcCharProj q χ 0 = 0 := by
  rw [arcCharProj_eq_gaussSum hq]
  simp only [Nat.cast_zero, AddChar.mulShift_zero]
  unfold gaussSum
  simpa using MulChar.sum_eq_zero_of_ne_one hχ

/-- **尖锐消失判据**：本原特征下，弧心投影消失当且仅当频率模 `q` 不可逆。 -/
theorem arcCharProj_eq_zero_iff {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (h : ℕ) :
    arcCharProj q χ h = 0 ↔ ¬ Nat.Coprime h q := by
  constructor
  · intro hzero
    by_cases hc : Nat.Coprime h q
    · exfalso
      rw [arcCharProj_eq_inv_mul_base_of_coprime hq χ hc] at hzero
      have hunit : IsUnit (h : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hc
      have hcne : χ⁻¹ (h : ZMod q) ≠ 0 :=
        (MulChar.apply_ne_zero_iff (χ := χ⁻¹) (a := (h : ZMod q))).mpr hunit
      exact mul_ne_zero hcne (arcCharProj_base_ne_zero hq hχ) hzero
    · exact hc
  · intro hnc
    exact arcCharProj_eq_zero_of_not_coprime hq hχ hnc

/-! ## 3. 合流：折叠弧上波投影的字符消失 -/

/-- **折叠弧上的波投影展开**：在弧心集合上以 `χ` 加权求和的 b12 波，
按频率 `h` 展开后每个通道恰是宽度归一化相位乘 `arcCharProj q χ (u·h)`。 -/
theorem sum_arcCenter_character_wave {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (u l r n H : ℕ) (_hn : 0 < n) (θ : ℝ) :
    (∑ a ∈ numSet q, χ (a : ZMod q) * wave u l r (arcFold n q a H θ))
      = ∑ h ∈ Ioc l r,
          phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ) *
            arcCharProj q χ (u * h) := by
  classical
  have hqpos : 0 < q := by omega
  calc
    (∑ a ∈ numSet q, χ (a : ZMod q) * wave u l r (arcFold n q a H θ))
        = ∑ a ∈ numSet q, ∑ h ∈ Ioc l r,
            χ (a : ZMod q) *
              (phase (((u * h : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) *
                phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [wave_arcFold u l r n q a H θ, Finset.mul_sum]
    _ = ∑ h ∈ Ioc l r, ∑ a ∈ numSet q,
            χ (a : ZMod q) *
              (phase (((u * h : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) *
                phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ)) :=
          Finset.sum_comm
    _ = ∑ h ∈ Ioc l r,
          phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ) *
            arcCharProj q χ (u * h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [arcCharProj, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring

/-- **非匹配字符通道消失**：本原 `χ` 下，折叠弧上波投影只剩
`u·h` 与 `q` 互素的频率通道。 -/
theorem sum_arcCenter_character_wave_eq_matching {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (u l r n H : ℕ) (hn : 0 < n) (θ : ℝ) :
    (∑ a ∈ numSet q, χ (a : ZMod q) * wave u l r (arcFold n q a H θ))
      = ∑ h ∈ (Ioc l r).filter (fun h => Nat.Coprime (u * h) q),
          phase (((u * h : ℕ) : ℝ) * arcWidth n q H * θ) *
            arcCharProj q χ (u * h) := by
  classical
  rw [sum_arcCenter_character_wave hq χ u l r n H hn θ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hc : Nat.Coprime (u * h) q
  · simp [hc]
  · have hzero : arcCharProj q χ (u * h) = 0 :=
      arcCharProj_eq_zero_of_not_coprime hq hχ hc
    simp [hc, hzero]

end B12ArcTools
