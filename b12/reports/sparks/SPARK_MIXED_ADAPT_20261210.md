# SPARK_MIXED_ADAPT · Mixed→Bilateral 适配性专项核对

日期：2026-12-10 · 任务：`L-goldbach-b12-secondary-vaughan-bilateral` 关键路径专项
纪律：只读 + 可编译；未改任何 B12*.lean；临时检查文件（Tmp*.lean）用完已删。
预算：2–3 小时；本文件逐节落盘。

---

## 0. 结论先行（TL;DR）

| # | 问题 | 结论 |
|---|---|---|
| 1 | Mixed 编译/公理 | **绿**。`lake build ...B12SecondaryVaughanMixed` exit 0，18255 jobs，real 1m13.3s；文件本地 sorry=0/axiom=0/native_decide=0；最终定理公理 = `[propext, Classical.choice, Quot.sound]` |
| 2 | 12-08 工件是否还在 | **全在且全绿**：`B12BilateralReduction`（`F_bilat_eq`、`F_mixed_o`、`B12SecondaryVaughanBilateral_of_G`）、`B12BilateralShortStep`（`FourBlockDecomposition_exact`、`G_o_of_fourBlocks`）、`B12StructureB`（`longLong_eq_d_sub_W`）、`B12BilateralGrh`、`B12LongPerron`；均 0 sorry、标准三公理 |
| 3 | Mixed 的 F 是哪两个 J | `F = J(Lpart₁, Λ₂) + J(Rpart₁, Lpart₂)`；且 `F_eq : F = J(L₁,Λ₂)+J(Λ₁,L₂)−J(L₁,L₂)`（窗口按因子位固定：第一因子 (U,B1)，第二因子 (B1,B2)） |
| 4 | 冻结 Bilateral 是四块中的哪一块 | **不是任何一块**。冻结目标 `F_bilat = J(R₁,R₂)`；四块分解的是 `G = J(Λ₁,Λ₂) = SL+FS−SS+LL`；而 `F_bilat = G − F_mixed`（已证）。`longLongPair=LL` 只是 G 的一块 |
| 5 | Mixed 机制能否用于 J(Λ,Λ) | **不能直接**：Mixed 引擎 `norm_single_le`/`norm_both_le` 只吃 **step ≤ bigStep 的 Type-I 原子**；ΛΛ 双边含长原子（step > bigStep），`norm_pair_le` 假设不满足 |
| 6 | 三短块是否已证 | **未证**。`G_o_of_fourBlocks` 的 h1–h3 仍是假设；Mixed:3390 `cost_sum_le` 只是 `cornerCost` 总预算 ≤`4T log³·n^{127/128}`，不是三块界。SS 与引擎同形（轻改造可期），SL/FS 含短×长，现有引擎不覆盖 |
| 7 | X 精确陈述 | `X := ∀e>0 ∃N ∀n≥N, Even n → ‖G n‖ ≤ e·n`，`G n = J n (band n (Ucut n)(B1cut n) Λ) (band n (B1cut n)(B2cut n) Λ)`；充分包 X1–X4 = 三短块 + LL 各 `o(n)`（量词同上） |
| 8 | 冻结题面 R 定义 | **本机冻结文件有抄写笔误**：R 第二因子写作 `mangoldt - trunc M (U n)`；平台权威陈述（`.git/goldbach-lease.json` 与 `research/gaps.json`）与 Mixed:3894 均为 `mangoldt - trunc mangoldt (U n)`。**按字面本机冻结题面，12-08 归约不适用**；修正一词后完全吻合 |
| 9 | Mixed 能否绕开 fiberL2 | **不能（实质上）；形式上只是换缺口**。Mixed 路线把 Bilateral 归约到 G=o(n)（四块含 longLongPair），仍是 Chowla 族 μ 相消；且局部 Lean 树中 fiberL2 链与 Bilateral 链**无任何桥接引理**，现有 fiberL2 成果无法直接接入 |

---

## 1. 编译核验（任务第 1 项）

工作目录 `D:\AIproject\goldbach\goldbach-work\lean`，toolchain `leanprover/lean4:v4.36.0`。

### 1.1 主目标

```
$ time lake build Conjectures.Goldbach.B12SecondaryVaughanMixed
...
⚠ [18255/18255] Ran Conjectures.Goldbach.B12SecondaryVaughanMixed:irArts
Build completed successfully (18255 jobs).

real    1m13.335s
[exited with code 0]
```

- 仅警告：`if_pos`/`if_neg` deprecated、`B₃`/`hW`/`hRH` 未使用、`:3371` 建议 `ring_nf`。**无 error**。
- 文件本地计数（`B12SecondaryVaughanMixed.lean`，3911 行，195050 bytes）：
  `grep -c sorry = 0`，`grep -c axiom = 0`，`grep -c native_decide = 0`。

### 1.2 12-08 依赖工件（全部重新编译确认）

| 命令 | 结果 | 耗时 |
|---|---|---|
| `lake build Conjectures.Goldbach.B12BilateralReduction Conjectures.Goldbach.B12BilateralShortStep` | exit 0，18259 jobs | real 9.96s |
| `lake build Conjectures.Goldbach.B12StructureB Conjectures.Goldbach.B12BilateralGrh` | exit 0，18265 jobs | real 9.62s |
| `lake build Conjectures.Goldbach.B12LongPerron Conjectures.Goldbach.B12LongLaAudit` | exit 0，18269 jobs | real 9.87s |

各文件 `sorry/axiom/native_decide` 计数均为 0/0/0；唯一带 sorry 的是冻结题面
`B12SecondaryVaughanBilateral.lean`（1 条，即目标本身）。

### 1.3 `#print axioms`（临时文件，已删）

对以下定理逐一 `#print axioms`，全部仅依赖 `[propext, Classical.choice, Quot.sound]`：

- `Conjectures.Goldbach.B12SecondaryVaughanMixed`（Mixed 最终定理）
- `B12Bilateral.F_bilat_eq`、`B12Bilateral.F_mixed_o`、`B12Bilateral.B12SecondaryVaughanBilateral_of_G`
- `B12BilateralShort.FourBlockDecomposition_exact`、`B12BilateralShort.G_o_of_fourBlocks`
- `B12StructureB.longLong_eq_d_sub_W`
- `B12BilateralGrh.G_o_of_GRH`、`B12BilateralGrh.B12SecondaryVaughanBilateral_of_GRH_full`

（检查文件 `TmpSparkAxiomCheck.lean` 运行 3m36s，输出后已删除。）

**核验结论：Mixed 及其 12-08 配套工件真实可编译、无 sorry/无自定义公理；冻结题面以外的全链已被机器验证。**

---

## 2. 陈述精读（任务第 2 项）

### 2.1 Mixed 的核心定义（`B12SecondaryVaughanMixed.lean`）

**截断 Vaughan 恒等式**（`:945-969`）：

```lean
def trunc (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ D then f k else 0, by simp⟩
def mob : ArithmeticFunction ℝ := ArithmeticFunction.moebius
def smallMu (n : ℕ) := trunc mob (Ucut n)
def smallLambda (n : ℕ) := trunc vonMangoldt (Ucut n)
def logPart (n : ℕ) := smallMu n * ArithmeticFunction.log
def shortFactor (n : ℕ) := smallMu n * smallLambda n
def zetaPart (n : ℕ) := shortFactor n * (ζ : ArithmeticFunction ℝ)
def Lpart (n : ℕ) := logPart n - zetaPart n + smallLambda n
def Rpart (n : ℕ) :=
  (mob - smallMu n) * (vonMangoldt - smallLambda n) * (ζ : ArithmeticFunction ℝ)

theorem vaughan_identity (n : ℕ) : Lpart n + Rpart n = vonMangoldt := by ...
```

即 **Λ = Lpart + Rpart**，其中 `Lpart = μ_U·log − (μ_U·Λ_U)·ζ + Λ_U`，
`Rpart = (μ − μ_U)(Λ − Λ_U)·ζ`。注意：**Rpart 的第二因子是 `vonMangoldt - smallLambda n`**（即 Λ−Λ_U）。

**band 与 coeff 的一致性**（`:967-969`）：

```lean
def band (n lo hi : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ Ucut n < m / a),
    lowMoebiusWeight (Ucut n) a * w (m / a)
```

`FrontierType2B2B4.lean:6803`：`lowMoebiusWeight U a = ∑ d ∈ a.divisors.filter (U < d), (μ d : ℝ)`。
因此 `band n lo hi v m` 与冻结 `coeff n lo hi v m` **定义上逐项相同**（同一 filter、同一内和），这一点没有缺口。

**J 与 J 的代数性质**（`:3467-3497`）：

```lean
def J (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t => plainPolynomial n (fun m => (u m : ℂ)) t *
      plainPolynomial n (fun m => (v m : ℂ)) t * phase (-(n : ℝ) * t)) t

theorem J_integrable ...
theorem J_comm (n : ℕ) (u v : ℕ → ℝ) : J n u v = J n v u
theorem J_sub_left (n : ℕ) (u v w : ℕ → ℝ) :
    J n (fun m => u m - v m) w = J n u w - J n v w
```

**Mixed 的 F**（`:3510-3512`）：

```lean
def F (n : ℕ) : ℂ :=
  J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt) +
  J n (band n (Ucut n) (B1cut n) (Rpart n)) (band n (B1cut n) (B2cut n) (Lpart n))
```

即 **F = J(L₁, Λ₂) + J(R₁, L₂)**，窗口按因子位固定：
第一因子 `band (Ucut,B1cut)`，第二因子 `band (B1cut,B2cut)`（下同，不再重复）。

**F_eq**（`:3514-3519`）：

```lean
theorem F_eq (n : ℕ) : F n =
    J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt) +
    J n (band n (Ucut n) (B1cut n) vonMangoldt) (band n (B1cut n) (B2cut n) (Lpart n)) -
    J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) (Lpart n)) := by
  rw [F, band_Rpart, J_sub_left]
  ring
```

即 **F = J(L₁,Λ₂) + J(Λ₁,L₂) − J(L₁,L₂)**。这是把 F 第二项的 `band Rpart = band Λ − band Lpart`
展开后得到的包含–排斥形；由 `J(Λ₁,L₂) − J(L₁,L₂) = J(R₁,L₂)`，它与定义式等价。

### 2.2 Mixed 的引擎与定量界

**短块总预算**（`B12TwoBudget.cost_sum_le`, `:3388-3391`）——即火花报告所称
“Mixed:3330-3425 短块目标”的真正出处：

```lean
theorem cost_sum_le (n : ℕ) (hn : 65536 ≤ n) {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ u ∈ Icc 1 (bigStep n), ∑ v ∈ Icc 1 (bigStep n),
      B12TwoGeometry.CornerFour.cornerCost n (bigStep n) (B2cut n) (Hcut n) u v) ≤
      4 * T * logBudget n ^ 3 * (n : ℝ) ^ (127 / 128 : ℝ)
```

注意：它界的是 **cornerCost 在 u,v ≤ bigStep 上的总和**，是 `norm_pair_le` 的预算零件，
**不是** `shortShortPair`/`shortLeftFull`/`fullShortRight` 的界。

**两个引擎界**：

```lean
-- :3521-3529
theorem norm_single_le ... :
    ‖J n (band n L B vonMangoldt) (band n lo hi (Lpart n))‖ ≤
      (2 * T ^ 3) * B12Generic.totalConstantB * finalScaleB n T

-- :3602-3609
theorem norm_both_le ... :
    ‖J n (band n lo hi (Lpart n)) (band n lo' hi' (Lpart n))‖ ≤
      (16 * B12TwoWaves.K) * T ^ 7 * logBudget n ^ 5 * (n : ℝ) ^ (127 / 128 : ℝ)
```

其中 `FrontierType2B2B3ShortStep.lean:1541`：`finalScaleB n T = T^4 * logBudget n^7 * n^(255/256)`。
两个引擎的共同假设：`cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n`、`width`、`cover`，
以及 **所有原子 step ∈ Icc 1 (bigStep n)**（`B12Actual.step_range`）。这正是 Lpart 的
Type-I 展开能满足、而 Λ 的长原子不能满足的分界。

**norm_F_le**（`:3652-3658`）：

```lean
theorem norm_F_le (n : ℕ) (hn : 65536 ≤ n)
    (SBound : Ucut n * Ucut n ≤ n)
    (cap : B2cut n * (Ucut n * Ucut n) ≤ bigStep n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (T1 : 1 ≤ T) (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖F n‖ ≤ totalConstant * T ^ 7 * logBudget n ^ 7 * (n : ℝ) ^ (255/256 : ℝ)
```

**saving**（`:3848-3849`）与 **最终定理**（`:3862-3898`）：

```lean
theorem saving : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N,
    ‖B12Estimates.F n‖ ≤ e * (n : ℝ)

theorem Conjectures.Goldbach.B12SecondaryVaughanMixed : (by
  ... let R := fun n : ℕ =>
        (show ArithmeticFunction ℝ from
          (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
      let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (L n)) (coeff n (B₁ n) (B₂ n) Λ) +
        J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (L n))
      ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖F n‖ ≤ e * (n : ℝ)) := by ...
```

**注意**：最终定理中的 `R` 第二因子是 `mangoldt - trunc mangoldt (U n)`（Λ−Λ_U），与 `B12TypeI.Rpart` 一致。

### 2.3 冻结题面 R 定义：本机文件抄写笔误（关键发现）

本机冻结文件 `B12SecondaryVaughanBilateral.lean:34-37`：

```lean
let R := fun n : ℕ =>
  (show ArithmeticFunction ℝ from
    (M - trunc M (U n)) * (mangoldt - trunc M (U n)) * zeta)   -- ← 第二个 trunc M
let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (R n))
```

平台权威陈述（两处独立记录）均为 `mangoldt - trunc mangoldt (U n)`：

- `D:\AIproject\goldbach\goldbach-work\.git\goldbach-lease.json`，gap id
  `L-goldbach-b12-secondary-vaughan-bilateral`：`(M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta`
- `D:\AIproject\goldbach\goldbach-work\research\gaps.json`（同 id）：同上

Mixed 最终定理 `:3892-3894` 亦为 `mangoldt - trunc mangoldt (U n)`；`B12TypeI.Rpart`
（`:954-955`）为 `(mob - smallMu n) * (vonMangoldt - smallLambda n) * ζ`。

**后果（手工核验，n=2）**：取 U=Ucut 2=1。

| 量 | 值 | 说明 |
|---|---|---|
| `Lpart 2 2` | `log 2` | logPart: μ_U(1)log2+μ_U(2)log1 = log2；zetaPart/smallLambda 各项为 0 |
| `Rpart 2 2`（正确 R） | `0` | A(1)=μ(1)−μ_U(1)=0，B(1)=Λ(1)−Λ_U(1)=0，A(2)B(1) 亦 0 |
| `R_frozen(U=1) 2`（字面 R） | `1` | A(1)=0；A(2)=−1；B(1)=Λ(1)−μ_U(1)=−1；故 A(2)B(1)=1 |
| `Λ 2` | `log 2` | — |

于是字面冻结 R 满足 `Lpart 2 2 + R_frozen 2 2 = log 2 + 1 ≠ Λ(2) = log 2`，
**`L + R = Λ` 不成立**，`F_bilat = G − F_mixed` 的代数前提被破坏。

**判定**：这是本机冻结文件的**一词抄写笔误**，不是数学问题。平台权威题面、Mixed 最终定理、
12-08 归约三者完全一致（正确 R）。**在证明字面本机题面之前，必须先由题面负责人确认并把
`B12SecondaryVaughanBilateral.lean:36` 的第二个 `trunc M` 改为 `trunc mangoldt`**；
否则 12-08 全链证明的是“修正版题面”，而非字面版。（本任务只读，未改该文件。）

---

## 3. 四块分解定位（任务第 3 项）

### 3.1 两个不同的“四块”，不要混淆

**(A) L/R 代数四块**（任务背景里的总控观察）：

```
J(Λ₁,Λ₂) = J(L₁,L₂) + J(L₁,R₂) + J(R₁,L₂) + J(R₁,R₂)
F_mixed  = J(L₁,Λ₂) + J(R₁,L₂) = J(L₁,L₂)+J(L₁,R₂)+J(R₁,L₂)
⇒ J(R₁,R₂) = J(Λ₁,Λ₂) − F_mixed
```

这就是 12-08 文件 `B12BilateralReduction.lean` 的内容（`:24-38, :55-102`）：

```lean
def F_bilat (n : ℕ) : ℂ :=
  B12Estimates.J n (band n (Ucut n) (B1cut n) (Rpart n))
    (band n (B1cut n) (B2cut n) (Rpart n))
def F_mixed (n : ℕ) : ℂ := ...   -- 与 B12Estimates.F 定义相同
def G (n : ℕ) : ℂ :=
  B12Estimates.J n (band n (Ucut n) (B1cut n) vonMangoldt)
    (band n (B1cut n) (B2cut n) vonMangoldt)
theorem F_mixed_eq (n : ℕ) : F_mixed n = B12Estimates.F n := rfl
theorem F_bilat_eq (n : ℕ) : F_bilat n = G n - F_mixed n := by ...
theorem F_mixed_o (e : ℝ) (he : 0 < e) : ∃ N, ∀ n ≥ N, Even n → ‖F_mixed n‖ ≤ e * n   -- 由 Mixed 定理
theorem B12SecondaryVaughanBilateral_of_G (hG : ∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖G n‖ ≤ e*n) :
    ∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖F_bilat n‖ ≤ e * n
```

**(B) 短/长原子四块**（`B12BilateralShortStep.lean`，只针对 G）：

```lean
-- :127-162 定义
def shortShortPair (n) := ∫ indicator (shortL · shortR · phase)
def longLongPair (n)   := ∫ indicator (longL · longR · phase)      -- 硬缺口
def shortLeftFull (n)  := ∫ indicator (shortL · lamWaveR · phase)  -- 含 shortL × longR
def fullShortRight (n) := ∫ indicator (lamWaveL · shortR · phase)  -- 含 longL × shortR

-- :418-420
theorem FourBlockDecomposition_exact (n : ℕ) :
    B12Bilateral.G n
      = shortLeftFull n + fullShortRight n - shortShortPair n + longLongPair n

-- :486-496
theorem G_o_of_fourBlocks
    (h1 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖shortShortPair n‖ ≤ e*n)
    (h2 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖shortLeftFull n‖ ≤ e*n)
    (h3 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖fullShortRight n‖ ≤ e*n)
    (h4 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖longLongPair n‖ ≤ e*n) :
    ∀ e>0, ∃N, ∀n≥N, Even n → ‖B12Bilateral.G n‖ ≤ e*n
```

`lamWave` 的原子展开（`B12TypeI.logItems/logWeight` 与 `B12BilateralShort.lamWave_eq`）：
把 band Λ 展开为 `∑ logWeight · wave (step) ...`，**step = a·s**（a 为 band 窗指标、s 为 μ 指标），
短/长按 `step ≤ bigStep n` 切分；`bigStep n = Ucut n * ⌊n^{111/256}⌋₊ ≈ n^{127/256}`。

### 3.2 关系表（本任务核心）

| 对象 | 定义 | 窗口/阈值 | 状态（本机 Lean 树） |
|---|---|---|---|
| `F_mixed` = `B12Estimates.F` | `J(L₁,Λ₂)+J(R₁,L₂)` | 第一因子 (U,B1)，第二 (B1,B2) | **已证 o(n)**（Mixed，n^{255/256}·log⁷ 界） |
| `G` | `J(Λ₁,Λ₂)` | 同上 | **无界**；`G=o(n)` 为 X |
| `F_bilat` | `J(R₁,R₂)` | 同上 | 冻结目标（修正 R 笔误后） |
| `shortShortPair` (SS) | shortL×shortR | 双方 step ≤ bigStep | **未证**（h1） |
| `shortLeftFull` (SL) | shortL×fullR | 一方短、一方含长 | **未证**（h2） |
| `fullShortRight` (FS) | fullL×shortR | 一方含长、一方短 | **未证**（h3） |
| `longLongPair` (LL) | longL×longR | 双方 step > bigStep | **未证**（h4）；=`d(n)−W(n)`（StructureB:68） |
| `fiberL2`（另一条链） | `Σ_{u,v≤Mdiag} S_uv²` | Mdiag=n^{1/10} | 结构 0 sorry；唯一缺口 `fiberL2_offdiag_gap` |

**关键恒等式链**（全部已机器证明，除标注外）：

```
F_bilat = G − F_mixed                      (F_bilat_eq, Reduction:55)
G = SL + FS − SS + LL                      (FourBlockDecomposition_exact, ShortStep:418)
LL = dCoeff − WShell                       (longLong_eq_d_sub_W, StructureB:68)
```

**冻结 Bilateral 不是四块中的任何一块**：它是 `J(R₁,R₂)`，由 `G` 与 `F_mixed` 的差给出；
四块是 `G` 的短/长分解。把 `F_bilat` 说成 `longLongPair` 是**错误的**——两者分别是
L/R 分解与短/长分解中的不同对象，不能等同。

### 3.3 三短块与 GRH/Perron 条件链的现状

- `B12BilateralGrh.lean`：`LongCancel`（`:38-40`）就是 `longLongPair=o(n)` 的 Prop 包装；
  `G_o_of_GRH`（`:71`）原样调用 `G_o_of_fourBlocks`（`_hGRH` 未接线）；
  `B12SecondaryVaughanBilateral_of_GRH_full`（`:100`）给出 GRH+三短块+LongCancel ⇒ 冻结目标。
- `B12LongPerron.lean`：`ContourShift`（`:86`）是残差移线的 Prop 假设；
  `B12SecondaryVaughanBilateral_of_Perron`（`:105`）是条件端到端。
  两条都是**假设包装**，不是无条件证明（与火花 C 的怀疑派判决一致）。
- `B12BilateralGrh.lean:86` 的 `B12SecondaryVaughanBilateral_of_GRH` 实际结论是 `‖G n‖≤e n`
  （命名不精确），真正冻结目标结论在 `_full`（`:100`）。

### 3.4 三短块是否在 Mixed 内证明？（协调者的第 ④ 问）

**没有。** 证据：

1. `shortShortPair/shortLeftFull/fullShortRight` 在整棵 Lean 树中只出现在
   `B12BilateralShortStep.lean`（定义 + `G_o_of_fourBlocks` 的 h1–h3）、
   `B12BilateralGrh.lean` 与 `B12LongPerron.lean`（作为假设），**没有任何定理给出它们的界**。
2. Mixed 文件根本未定义这三个对象；`:3390` 的 `cost_sum_le` 是 `cornerCost` 预算，
   只在双方 step ≤ bigStep 的 pair 引擎内使用。
3. `research_local/b12/PROGRESS.md:53,64` 明写“唯一开口：longLongPair=o(n)（及三短块界）”、
   “三短块界待套 norm_pair_le”——即 12-08 当时也未证。
4. `research_local/audit/sparks/DRAFT_discussion_b12_sparks_report.md:21` “三短块已有界”
   与磁盘现状不符，**不能引用**。

补充分析：SS 双方原子 step ≤ bigStep，与 `norm_both_le` 同形，**轻改造可期**（需补
lamWave 短原子的纤维权重界）；SL/FS 的“full”侧展开后含长原子（short×long 交叉项），
`norm_pair_le` 的 `uRange/vRange : step ∈ Icc 1 bigStep` 不满足，**现有引擎不覆盖**。

---

## 4. 适配性三态判定（任务第 4 项）

### 4.1 ① Mixed 的证明机制能否直接/轻改造用于 J(Λ,Λ) 或其余所需块？

**J(Λ,Λ)：不能直接，也不能轻改造。** 原因是结构性的：

- Mixed 的两个引擎都建立在 **Lpart 的 Type-I 原子展开**上：`B12Actual.series` 把
  `band Lpart` 展开为 `logItems(·,·,Ucut) ⊕ items(·,·,Ucut²)`，每个原子
  `step = a·d`（a∈band 窗，d≤Ucut 或 ≤Ucut²），故由 `cap : B2cut·Ucut² ≤ bigStep`
  保证 **所有 step ≤ bigStep**（`B12Actual.step_range`），`norm_pair_le` 可用。
- `G = J(Λ₁,Λ₂)` 的两个因子都是 **完整 Λ-band**；其自然展开 `lamWave` 的 μ 指标 s 可到
  n/a，原子 step = a·s 会出现 **step > bigStep 的长原子**（这正是 ShortStep 要切分的原因）。
  `norm_pair_le` 的 `uRange/vRange` 假设不成立，Mixed 机制在第一步就断。

**其余块（四块）：**

| 块 | 与 Mixed 引擎的关系 | 判定 |
|---|---|---|
| SS（short×short） | 双方 step ≤ bigStep，与 `norm_both_le` **同形**；`waves_integral_eq_pair` 对任意 wave 和通用 | **轻改造可期**（需新证 lamWave 短原子的纤维权重界 Σ_{step=u}\|lowMoebiusWeight(a)·μ(s)·suffixLog\| ≲ T³log；divisor 界应够） |
| SL（shortL×fullR） | fullR = shortR + longR ⇒ SL = SS + shortL×longR，含 **短×长** | **不可**（long 侧 step > bigStep，引擎不覆盖） |
| FS（fullL×shortR） | 同上，含 **长×短** | **不可**（同上） |
| LL（long×long） | 双方长原子 | **硬缺口**，见 4.2 |

**社区 FrontierType2 系列覆盖到哪？** `B12TwoWaves.norm_pair_le`（Mixed:3363-3388）及其
`cornerCost`/预算（`cost_sum_le`）就是 FrontierType2B2B3ShortStep/B2B4 的短步几何。
它们覆盖的是 **双边短步（u,v ≤ bigStep）的 Type-I/II 双线性**；**不覆盖任一侧长步的 ΛΛ 双线性**。
因此“社区模块已覆盖 ΛΛ 双线性”只在短步子域成立，长步域没有现成引擎。

### 4.2 ② 若不能，四块路线是否至少把缺口换成“ΛΛ 双线性”？与 fiberL2/Chowla 相比谁更接近可证？

**是的，缺口被换成了 ΛΛ 双线性 G = J(Λ₁,Λ₂)**（两个不同 band 窗的完整 vonMangoldt 双线性），
四块再把 G 拆成 SL/FS/SS/LL；硬核是 LL=longLongPair。

**与 fiberL2/Chowla 的对比（关键：两条链是不同对象，且无桥）：**

| 维度 | 四块/LL 链 | fiberL2 链 |
|---|---|---|
| 对象 | `longLongPair = d(n) − W(n)`：长原子 μ·log 的**单一双线性指数和**（带 wave/权） | `Σ_{u,v≤Mdiag} S_uv²`：共振纤维 μ 和的**聚合二阶矩** |
| 盒子 | 长原子 step > bigStep≈n^{127/256}，内变量 h≤n/step 逐块变化 | 写死 `Mdiag=n^{1/10}`，`h,h'≤n/Mdiag` 的小盒 |
| 目标 | `o(n)` | 结构层已 0 sorry；缺口 `fiberL2Off ≤ n·log² − cardBound`（等价 nc=o(n^{9/5})） |
| 可证粗界 | 直接 `B12TwoWaves` 预算 n^{381/256}=n^{1.488}（ShortStep:246-264），缺 **n^{0.488}** | 无相消 `n^{1.9}log²`（M=n^{1/10}），缺 n^{0.1}；**但若盒子抬到 bigStep，缺口回到 n^{0.488} 量级**（SPARK_BAR_RECHECK §0/§1.3） |
| Lean 桥 | 冻结链内部自洽（BilateralReduction 已证到 G） | **与 Bilateral/四块链无任何 import/引理桥**；`B12FiberL2` 不被任何 B12Bilateral 文件引用 |

**谁更接近可证？** 在**已形式化的口径**下：四块链更近——它把冻结目标规约到一条显式、
机器验证的路径（Mixed + G），缺口是具体可陈述的 LL=o(n)；fiberL2 即使证出来也**接不回**
冻结链（缺桥）。在**解析难度**上：二者同属 Chowla 族 μ 相消，均超出当前无条件引擎；
LL 需从 n^{1.488} 省到 n^{1−δ}（δ≤125/256），fiberL2 小盒只需省 n^{0.1}，但那个小盒
**不覆盖**冻结链的长原子；按 SPARK_BAR_RECHECK 的结论，覆盖长原子后 fiberL2 口的
最弱指数也退化到 ~129/128，**没有实质降杆**。所以：**四块路线不是“更接近可证的解析路线”，
而是“更接近完成的工程路线”**；解析硬核与 fiberL2 同级。

### 4.3 ③ “Bilateral ⇐ Mixed + X”的精确 X

**X（最小充分陈述，量词/窗口/强度全给出）：**

```lean
-- 记 Λ = ArithmeticFunction.vonMangoldt，band 同 B12TypeI.band
X : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖B12Estimates.J n
          (band n (Ucut n) (B1cut n) vonMangoldt)
          (band n (B1cut n) (B2cut n) vonMangoldt)‖ ≤ e * (n : ℝ)
```

即 `X = G = o(n)`（仅在偶数 n 上）。**窗口**：第一因子 `(Ucut,B1cut)`，第二因子
`(B1cut,B2cut)`；**强度**：只有 `o(n)`，无显式指数要求。

**充分包（更强、但已是条件端到端定理的输入）：**

```lean
X1 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖shortShortPair n‖ ≤ e*n
X2 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖shortLeftFull n‖ ≤ e*n
X3 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖fullShortRight n‖ ≤ e*n
X4 : ∀ e>0, ∃N, ∀n≥N, Even n → ‖longLongPair n‖ ≤ e*n
X1 ∧ X2 ∧ X3 ∧ X4 ⇒ X        -- G_o_of_fourBlocks（已证）
X ∧ F_mixed=o(n) ⇒ 冻结目标 -- B12SecondaryVaughanBilateral_of_G + F_mixed_o（已证）
```

**已机器验证的完整链条**（`B12BilateralReduction.lean`，公理仅标准三条）：

```
Mixed 定理  ⇒  F_mixed = o(n)                      (F_mixed_o)
X           ⇒  F_bilat = G − F_mixed = o(n)        (B12SecondaryVaughanBilateral_of_G)
X1–X4       ⇒  X                                   (G_o_of_fourBlocks)
```

**注意两个前提**：
1. 上述 `F_bilat` 是 `B12TypeI.Rpart` 版本（正确 R）。对**字面本机冻结文件**，需先把
   `B12SecondaryVaughanBilateral.lean:36` 的第二个 `trunc M` 改为 `trunc mangoldt`；
   平台权威陈述（`.git/goldbach-lease.json`、`research/gaps.json`）本来就是修正版。
2. Mixed 定理本身只在 `n≥N`、`Even n` 上给 `≤e·n`，不需要 `T`/`divisorBound` 等内部参数
   （最终定理已把它们消掉）；X 的量词与之一致。

### 4.4 Mixed 路线能否绕开 fiberL2？——能/不能/部分

**结论：实质“不能”；形式“部分”。**

- **不能（实质）**：Mixed 路线把 Bilateral 换成 `G=o(n)`，四块硬核 `longLongPair` 是
  μ·log 长原子的双线性指数和，与 fiberL2 同属 Chowla 邻域的 μ 二次相消；现有无条件引擎
  （Type-I/II、B12TwoWaves、Weyl、筛法）都压不住（ShortStep:246-264 的定量负结果）。
- **部分（形式）**：它确实**绕开了 fiberL2 这个具体陈述**——剩余缺口不再写作
  `fiberL2Off`/`ncPart`，而写作 `longLongPair=o(n)`。但：
  1. 解析难度没有降低（若把 fiberL2 抬到冻结链的真实盒子，同样需要 ~n^{0.488} 相消）；
  2. 局部 Lean 树中**没有** `longLongPair` ⇐ `|Σμ|`/`fiberL2` 的桥（本任务复核：无 import、
     无引理），所以现有 fiberL2 成果**不能**直接灌入 Mixed 路线；
  3. 反过来也没有 `fiberL2` ⇐ `longLongPair` 的桥。
- **建议表述**：Mixed 路线**不绕开 fiberL2/Chowla 缺口**；它把冻结题面规约到一条
  已形式化到 G 的等价路径，并把解析硬核显式化为 `longLongPair=o(n)`。若要复用 fiberL2
  的已有 0-sorry 结构层，必须先新建“长原子波和 ↔ 共振纤维 μ 和”的桥（研究项目级，
  不能当作既有工件）。

---

## 5. 下一步（按优先级）

1. **题面修正（阻塞项，需题面负责人批准）**：把本机
   `B12SecondaryVaughanBilateral.lean:36` 的 `mangoldt - trunc M (U n)` 改为
   `mangoldt - trunc mangoldt (U n)`，与平台 JSON（`goldbach-lease.json`/`gaps.json`）
   和 Mixed:3894 对齐。修正后 `B12Bilateral.B12SecondaryVaughanBilateral_of_G` 直接适用于
   冻结目标（`band` 与 `coeff` 的定义体逐项相同：`lowMoebiusWeight (Ucut n) a` 就是
   `Σ_{d|a, Ucut n<d} μ d`，窗口 filter 亦相同；展开该 def 后 rfl 即可桥接）。
2. **X 的分解攻坚**：
   - 先做 **SS**（`shortShortPair=o(n)`）：最接近现成引擎。路线：用
     `waves_integral_eq_pair` 把 SS 写成 `B12TwoWaves.pair`，补 lamWave 短原子的
     纤维权重界（`Σ_{step=u}‖logWeight‖ ≤ C·T³log`），再套 `norm_pair_le` + `cost_sum_le`。
     预计是“半天级”轻改造，但需新引理，磁盘上尚无。
   - **SL/FS**：先决定是否重新分组（例如把 short×long 单独作为新块），或寻找短×长的
     新预算；现有 `norm_pair_le` 不能直接用。
   - **LL**：唯一硬核。无条件路线 = Chowla 族相消（与 b23/fiberL2 同源）；
     条件路线已就绪（`B12BilateralGrh.LongCancel` + `B12LongPerron.ContourShift`），
     但 `ContourShift` 本身未证，是另一条独立的残差移线工程。
3. **不要在文档中写“三短块已有界”**：`DRAFT_discussion_b12_sparks_report.md:21` 该句
   与磁盘不符；本报告 §3.4 已给出反证。对外的准确定性是：
   “四块恒等式 + 条件端到端已证；三短块界与 LL=o(n) 仍为假设”。
4. **状态登记**：12-08 工件（F_bilat_eq / FourBlockDecomposition_exact /
   G_o_of_fourBlocks / longLong_eq_d_sub_W）全部在盘、编译绿、标准三公理；
   平台任务 `L-goldbach-b12-secondary-vaughan-mixed` 的状态请总控侧核对
   （不在本任务只读范围）。
5. **建议下一次专项**：把 SS 的轻改造真正写出来（新文件，不动 B12 主文件），
   这是四块路线中唯一“有明确施工形态、且不与 LL 同难”的一步。

---

## 6. 证据索引（文件:行号）

| 内容 | 位置 |
|---|---|
| Mixed 最终定理 / norm_F_le / saving | `B12SecondaryVaughanMixed.lean:3862` / `:3652` / `:3848` |
| Mixed F / F_eq / J / J_comm / J_sub_left | `:3510` / `:3514` / `:3467` / `:3480` / `:3489` |
| vaughan_identity / Lpart / Rpart / band | `:957` / `:953` / `:954` / `:967` |
| norm_single_le / norm_both_le / cost_sum_le | `:3521` / `:3602` / `:3388` |
| F_bilat / F_mixed / G / F_bilat_eq / F_mixed_o / of_G | `B12BilateralReduction.lean:24` / `:29` / `:36` / `:55` / `:105` / `:123` |
| short/long 块定义 / FourBlockDecomposition_exact / G_o_of_fourBlocks | `B12BilateralShortStep.lean:127,137,147,156` / `:418` / `:486` |
| longLong_eq_d_sub_W | `B12StructureB.lean:68` |
| LongCancel / G_o_of_GRH / of_GRH_full | `B12BilateralGrh.lean:38` / `:71` / `:100` |
| ContourShift / of_Perron | `B12LongPerron.lean:86` / `:105` |
| bigStep / finalScaleB | `FrontierType2B2B3ShortStep.lean:35` / `:1541` |
| lowMoebiusWeight | `FrontierType2B2B4.lean:6803` |
| 平台权威题面（R 正确版） | `.git/goldbach-lease.json`、`research/gaps.json`（gap id `L-goldbach-b12-secondary-vaughan-bilateral`） |
| 本机冻结题面（R 笔误） | `B12SecondaryVaughanBilateral.lean:34-37` |

---

## 7. 交付清单（对照任务 5 项）

1. ✅ 编译核验：Mixed exit 0（1m13s），sorry/axiom/native_decide=0，`#print axioms` 标准三条（临时文件已删）。
2. ✅ 陈述精读：:3330-3425 对应 `cost_sum_le`（cornerCost 预算）与各引擎；:3652/:3848/:3862 全引；
   `vaughan_identity` 与 `F_eq` 区分清楚；Mixed F = `J(L,Λ)+J(R,L)`。
3. ✅ 四块分解：文件/定理/行号/h1–h4 全定位；两个“四块”区分；冻结 Bilateral 不是四块中的任何一块，
   而是 `G − F_mixed`；`longLongPair = d − W`。
4. ✅ 三态判定：① 不能直接用于 J(Λ,Λ)；SS 可轻改造、SL/FS 不可、LL 硬核；FrontierType2 只覆盖短步。
   ② 四块把缺口换成 ΛΛ 双线性（硬核 LL），与 fiberL2 同级难度且无桥。③ X 精确陈述与充分包
   X1–X4 已给出；条件端到端已机器验证。
5. ✅ 本报告逐节落盘于 `D:\AIproject\goldbach\research_local\audit\sparks\SPARK_MIXED_ADAPT_20261210.md`。

