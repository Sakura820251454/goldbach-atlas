# AMMO_GAP_CHECK · 路线①开工前置门：弹药量词核对

日期：2026-12-10 · 任务：核对路线①（移位重排 + 线性 Chowla + energy L²）的弹药能否对上
`B12FiberL2.fiberL2_offdiag_gap` 的量词。只读侦察，未写/未改任何 Lean 文件。

**实读来源**
- 裁决：`D:\AIproject\goldbach\goldbach-work\research_local\b12\typ_prework\ROUTE_VERDICT.md`
- 数值（禁止重跑，仅引用）：同目录 `typ_scan_results.json` / `typ_sweep_results.json` / `route1_shift_gates.json`
- 弹药本地副本：`D:\AIproject\goldbach\research_local\b12\fiberL2_num\ammo\`（9 lean + tree_main.txt）、
  `D:\AIproject\goldbach\goldbach-work\.arsenal_tmp\{vv,tk,lti,ext,pr7429,scan}\`
- `binary_chowla_moebius_of_grh` 源码不在本地弹药里（README 在 `.arsenal_tmp\vv\goldbach-chowla-README.md`），
  按记忆中的联网替代通道用 GitHub API/raw 实读仓库 `Visio-Vanitas/goldbach-chowla`（main，2026-12-10），
  下载物仅作只读文本，存 `C:\Users\AA\AppData\Local\Temp\ammo_gap_20261210\`，未执行任何仓库内脚本。

---

## 1. 量词落差（最优先）：binary_chowla_moebius_of_grh vs fiberL2_offdiag_gap

### 1.1 弹药原文（实读，非转述）

陈述体：`lean/GoldbachChowla/Reductions/Stage1Split.lean`（下载副本 `Stage1Split.lean:19-26`）：

```lean
abbrev BinaryChowlaMoebius : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      |∑ n ∈ Finset.Ioo 0 H,
        (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (H - n) : ℝ)| ≤
        C * (H : ℝ) / (Real.log (H : ℝ)) ^ (1 - ε)
```

装配：`lean/GoldbachChowla/VerifiedHarvest.lean:236-243`（下载副本）：

```lean
theorem binary_chowla_moebius_of_grh (hGRH : DirichletGRH) :
    GoldbachChowlaSplit.BinaryChowlaMoebius
```

`DirichletGRH`（`lean/GoldbachChowlaUpstream/ChowlaMajorArcRoughMoebius.lean:21-24`）是显式半平面非零：

```lean
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```

（README 声称 0 sorry、仅标准三公理；我未复验编译，只核实陈述。）

对应我方目标（`goldbach-work\lean\Conjectures\Goldbach\B12FiberL2.lean:847-850`）：

```lean
theorem fiberL2_offdiag_gap (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    fiberL2Off n ≤ (n : ℝ) * (Real.log (n + 2)) ^ 2 - cardBound n
```

即**逐点 n ≥ 1024**、显式预算；路线①的 L-b 需要每个 shift 的 |C_s| 界
（shift 的两种可能口径见 1.3；μ 指标是 I(h)=uv+h(n−uh)/v，见 `shift_profile.py` 的
D=m'−m 分组与 `ROUTE_VERDICT.md` 施工计划 L-b）。

### 1.2 H₀ 有效值：**陈述层无数字；组装后也不是可引用的数值**

- 陈述层只有 `∃ H₀ : ℕ, 4 ≤ H₀`——存在量词，类型里没有数字。
- 组装层 `Stage1Split.binary_chowla_moebius_of_split`（第 200 行）取
  `H₀ = max H₁ H₂`，其中 H₁ 来自 `TypicalMoebiusCancellation`、H₂ 来自
  `ReflectedExceptionalPairs`，二者同样只给 `∃ H₀`；H₁ 又来自 Stage2 的 max。
- 证明层里确实有叶子选了具体数：`ChowlaHadicFiberEquidistribution` 的证明取
  **c₀ = 1/100000、H₀ = 4**（第 4425 行附近 `⟨(1:ℝ)/100000, C*K, ..., 4, ...⟩`）。
  但 major-arc 叶子的 H₀ = `max 4 ⌈exp L₀⌉`，L₀ 是 `cm_eventually` 的 `∃ L₀ : ℝ`
  （证明走 eventually 过滤器；见下载副本 `ChowlaMajorArcRoughMoebius.lean:443-448,662-697`；
  该 H₀ 经 `rough_prefix_bound` 被 `ChowlaMajorArcBilinearForm` 抽取，
  `.arsenal_tmp\vv\vc_MajorArcBilinear.lean:2,2502-2509`，再进 Stage2 组装），
  其量级由衰减不等式 `exp(−(737/10⁶)L) ≤ 1/(2L^A)` 决定：取 A=1、隐常数 C₀=1 时
  L₀ ≈ 1.4×10⁴（L=10⁴ 时 LHS 6.5e−4 > RHS 5e−5；L=1.5×10⁴ 时反转），
  即 H₀ = e^{L₀} 在该量级下 ≳ e^{10⁴} ≫ 1024（C₀ 隐式未知，这里只作量级说明，
  不作形式下界）。组装后的 H₀ 是这些见证的 max，**没有任何陈述层数字**。
- 稿件（`paper/main.tex:158,167`）只写 "every sufficiently large even integer H"。

**结论**：不存在可引用的数值 H₀。要把它用到 n=1024，需先证 `H₀ ≤ 1024`：
陈述层做不到（∃），证明层要展开若干古典选择见证与隐常数，且 major-arc 成分的量级
远离 1024。逐点目标 n≥1024 这一档**无法用该定理实例化**。
这不是量纲问题，是量词/常数问题：即使形状全对，也必须先补"显式阈值或有限区间单独验证"。

### 1.3 反射形 → 固定差形：分层清点，**换形后仍缺件**

定理给我方的是**单点反射和（anti-diagonal）**：
`Σ_{n<H} μ(n) μ(H−n)`，固定目标和 H、全区间、无差位移。

L-b 要的是**固定差相关（diagonal，带纤维权重 K）**。这里"shift"有两种可能口径
（取决于 L-a 纤维版按 h 还是按指标 m 排）：
- (i) 若按 h 排（`offdiag_sum_rearrange_by_shift` 的自然形式，裁决书说需纤维版）：
  `C_s = Σ_h μ(I(h)) μ(I(h+s))`，而 μ 指标差
  `I(h+s)−I(h) = s(n−2uh−us)/v` **随 h 线性变化**，不是固定差；
- (ii) 若按指标 m=I(h) 排（`shift_profile.py` 的 G(D) 口径，D=m'−m）：
  `C_D = Σ_{m: m,m+D∈指标集} μ(m) μ(m+D)`，是固定指标差，但配对集是**二次值集的稀疏子集**。

两个口径下 binary_chowla 都不覆盖（详见下表第 1、2 层）。

两类和不互相蕴含：anti-diagonal 的逐 H 单点界不给出任何固定差 diagonal 的界
（每个 H 只是一个线性泛函的约束），反之亦然；GRH 下的证明机制也不同——反射版靠
H-adic minor-arc determinant engine（本仓库已 verified），固定移位版属于所引
Lichtman / Lü–Wang–Wu / OpenAI 的 fixed-shift 框架，但**harvested corpus 中没有端到端的
固定移位 μμ 定理**：我检索了 `goldbach-proofs` 的声明索引（`index_conjectures.jsonl.gz`，
553,277 行；chowla 命名定理仅 54 条，binary 端到端只有反射版
`Conjectures.Goldbach.BinaryChowlaMoebius` / `BinaryChowlaLiouville`）与
`goldbach-chowla` 仓库树（38 个文件，无固定移位 μμ 模块），唯一已成形的"固定移位"件是
ΛΛ 版 `abel_summation_shifted_correlation` / `vonMangoldtCorrelation`
（`.arsenal_tmp\tk\tk_HLPairCorrelation.lean:414`，含奇异级数 S(h)），以及
Quasi-RH 大移位素数上的线性 μ 和 `moebius_shifted_primes_large_shift_of_quasi_rh`
（`x ≤ h ≤ 2x`，不是固定差）。μμ 固定差的 Abel/相关引理需自建。

换形所需层数（逐层判定）：

| 层 | 内容 | 状态 |
|---|---|---|
| 第 0 层 | `∃H₀` 实例化到目标 n（n≥1024） | **缺**：陈述里无数字，见 1.2 |
| 第 1 层 | 反射单点和 → 固定差相关 | **缺·真新引理**：无已知推出关系（不同二次型），需 fixed-shift 定理或对 H 的平均 |
| 第 2 层 | 全区间 → 纤维子集 + 二次指标 + 核 K | **工程层**：AP 指示和 + Abel；现有 Abel 是 ΛΛ 版，μμ 版未建（裁决书自己也标了"μμ 版需核可否移植"） |
| 第 3 层 | 尺度/预算：μ 指标最大 ~ (n/Mdiag)² ≈ n^{1.8}，要的是显式 n·log² 预算而非 ε-渐近 | **需重做**：即使有固定差定理，也要把渐近形式换成可对 n≥1024 的显式预算 |

**三态结论：换形后仍缺件。** 不是"直接调"（形状不同），也不是"一层换形"
（第 1 层是真缺件，不是恒等变形）。对 L-b 的直接含义：
"组装三件全 verified"里第三件 `binary_chowla_moebius_of_grh` **不能作为 L-b 的黑盒输入**；
L-b 必须自建固定差 μμ 相消（或改走路线③的二次 Weyl/有限二次纤维机器）。

### 1.4 顺手核：μμ 还是 λλ？λ 级移植补哪块？

- `binary_chowla_moebius_of_grh` 是 **μμ**。同仓库另有 **λλ** 版
  `binary_chowla_liouville_of_grh : BinaryChowlaLiouville`（`Stage1Split.lean:28-35`、
  `VerifiedHarvest.lean:249-256`），量词与 μμ 版逐字相同（只把 `moebius` 换成 `liouville`）。
- 所以"λ 级移植"在**定理层是零成本**：不需要把 μμ 移植成 λλ，λλ 已有；
  但 λλ 版带着与 μμ 版**完全相同的量词缺陷**（∃H₀、反射 H−n），救不了 1.2/1.3 的落差。
- 对我方 fiber 目标（序列是 μ，`muR`）：三关 λ✓（Σ|C_s|/budget = 0.27–0.55，
  `route1_shift_gates.json`）只证明"目标不等式对 λ 也成立、预算余量 ≈1.8–3.7×"，
  即**所需相消强度 ≤ λ 级**；
  它不是 μ→λ 的可调用上界（μ 有零值、λ 无，无逐点 domination），不能把 λλ 定理
  当作 μ 目标的黑盒。真要"λ 级输入"，缺的仍是 1.3 的固定差桥，而不是 λλ 定理。

---

## 2. H-adic 二次相位：ChowlaHadicFiberEquidistribution 骨架能否覆盖 I(h)

实读文件：`D:\AIproject\goldbach\research_local\b12\fiberL2_num\ammo\ChowlaHadicFiberEquidistribution.lean`
（216 KB，198 声明；另有 `.arsenal_tmp\vv\vc_MomentTransfer.lean`、`vc_FiberEquidist.lean` 为同源副本）。

### 2.1 骨架实貌（不是"二次相位机器"，是线性行列式点计数）

核心定义（第 18–27 行）：

```lean
def relates (H α x y k : ℕ) : Prop :=
  ∃ z : ℤ, (y : ℤ) = (α : ℤ) * (x : ℤ) + (H : ℤ) * z ∧
    (x : ℤ) ∣ z * (k : ℤ) - 1

def determinantCondition (H x y k : ℕ) : Prop :=
  x.Coprime k ∧ (x : ℤ) ∣ (y : ℤ) * (k : ℤ) - (H : ℤ)
```

- `relates` = **线性同余纤维** `y ≡ α x (mod H)` + 完成参数 `z` 满足 `x | zk−1`（即 z
  在模 x 下可逆，k 为其逆）；`determinantCondition` 等价于 2×2 矩阵
  `[[x, k],[y, d]]`（`d = (yk−H)/x`）的行列式 `= −H`，配 top 行 primitive
  `gcd(x,k)=1`（`relates_determinant` / `exists_fiber` / `determinant_to_matrix_card`，
  第 33–57、2543 行起）。
- `completionWindow`（第 129–133 行）只允许**线性 AP 条件**：
  `c₁x ≤ k ≤ c₂x ∧ ∀ p ∈ S.primeFactors, p ∣ ap·x + bp·k`——条件只作用在 `(x,k)`，
  对 `y` 没有除 `y ≡ αx mod H` 之外的任何限制。
- 主定理 `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`（第 4408 行起）：
  对偶数 `H`（阈值 `∃H₀`）与盒子 `x ∈ [Aa₁,Aa₂]`, `y ∈ [B₀b₁,B₀b₂]`（要求
  `A,B₀ ≥ H^{1/100}`, `H ≤ A·B₀`）计 primitive 行列式点数，主项是
  `(6/π²)(a₂−a₁)(b₂−b₁)(c₂−c₁)∏_{p|S} 1/(p+1)`，误差 `O(S⁵ H^{−c₀})`。
  这是**盒内格点均匀分布**（光滑主项），不是振荡和。
- 文件里的 μ 只出现在 `primitive_line_card_mobius`（第 4169 行）：用
  `μ(e)`（`e | H`）对 primitive 行做 Möbius 反演——是"模 H 的除子"上的 μ，
  不是"指标 I(h) 上的 μ"。
- 全文（grep）**没有** Weyl / van der Corput / 二阶差分 / 二次剩余 / Gauss 和机器；
  仅有的相位是 `intervalFourier`/`reciprocalPhase` 的**一次**加法特征，用于数 AP。

### 2.2 与 I(h) 的对接尝试

我方：纤维约束 `u·h + v·h' = n`（线性），指标 `I(h) = uv + h·h'`
（= 矩阵 `[[u,−h],[h',v]]` 的行列式，也即 `(u,h)·(v,h')` 的内积，**沿纤维是 h 的二次式**）。
自然尝试：取 `H := n`, `x := v`, `y := I`, 找 `α,z,k` 使 `relates n α v I k` 成立。

- `y = αx + Hz` 可解要求 `gcd(v,n) | I`。而 `gcd(v,n) = gcd(v,uh)`（因 n=uh+vh'），
  且 `I ≡ hh' (mod gcd(v,n))`；一般**不整除**。反例：`u=2,h=3,v=2,h'=1,n=8` 时
  `g=2`, `I=7`, `g∤I` → 无 α。即"纤维点 ↦ 行列式点"只是**部分嵌入**，不是双射。
- 即使嵌入成功，引擎数的是**整个盒子里所有**满足 `y ≡ αx mod H` 的点，不是
  `y = I(h)` 这条抛物线上的点；主项是 `6/π²` 的平滑密度，对 `y` 的具体算术结构
  （μ(y)）不敏感。
- 若想用 `μ(y) = Σ_{d²|y} μ(d)` 展开把 μ 塞进去，需要数 `d² | I(h)` 的纤维点。
  这是**二次同余**条件，不在 `completionWindow` 支持的 `p | ap·x+bp·k` 线性族里，
  也不在 `determinantCondition` 的 `x | yk−H` 族里（后者对 y 是线性的）。
- 尺度上盒子下界 `A ≥ H^{1/100}` 等不构成障碍（v ≤ n^{0.1} ≫ n^{0.01}），
  真正的墙是**二次相位/二次同余**，与"增长指标"无关；`vc_MomentTransfer` 也只是
  prime-lifetime 乘积与一次 Fourier 模型，不含二次。

### 2.3 三态结论：**不能**（现状）；"改造后能"的清单 ≈ 路线③工具链，不是轻改

改造清单（若强行在本骨架上加二次能力）：
1. 把 `primitive_line_card_mobius` 的"模 H 除子 μ 反演"换成指标侧的
   `μ(I(h)) = Σ_{d²|I(h)} μ(d)` 展开——需要新的精确反演引理（现有 `matrix_mobius_inversion`
   只对行列式除子成立）；
2. 增加 `{h : d² | uv + h(n−uh)/v}` 的**二次同余根计数**（含 2 进、非平方自由 d² 的
   精确根数）——这正是 `.arsenal_tmp\tk\tk_FiniteQuadFibers.lean` 的 `root_card_*`
   （`root_card_odd_prime` / `root_card_odd_squarefree` / `root_card_square_eq_zero` 等）；
3. 主项从 `6/π²` 线性密度换成二次局部密度（Gauss 和/根密度），误差分析从 Farey 互反
   换成二阶差分/Weyl——`.arsenal_tmp\tk\tk_RealPolyWeyl.lean` 的
   `weyl_sum_real_polynomial_bound` 直接吃实系数多项式相位（二次 I(h) 对口）；
4. 误差必须对 d 一致（d 到 √I ~ n^{0.9}），这是新的均匀性负担。

结论：**ChowlaHadicFiberEquidistribution 现状不能覆盖 I(h) 的二次相位**；
"改造后能"的代价等于把路线③的 `FiniteQuadFibers + RealPolyWeyl` 整机并入，
不是"塞进行列式点计数骨架"的轻改。路线①若指望这一件当 L-b 的中段机器，
等于同时押上路线③的工具链与工作量——裁决书"新引理数最少"的论断在这一环不成立。

---

## 3. 路线②快审：TriangularMobiusCancellationKit vs E_off_nc

实读文件：`D:\AIproject\goldbach\goldbach-work\.arsenal_tmp\tk\tk_TriangularMobiusCancel.lean`
（38.5 KB，LLSR，纯 Mathlib 无外部公理）。我方对象（`B12ReflectBudget.lean:58-64`）：

```lean
def ncPart (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
      if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
        then muR (resonanceIndex r) * muR (resonanceIndex s)
        else 0
```

即 E_off_nc = **同一纤维内、指标不同**的有序对 μ(I(r))μ(I(s)) 之和。

### 3.1 Kit 的精确 hypotheses（逐字）

Kit 的舞台是**两个独立方自由整数 m,q 的除子格**，权重是**对数分数**：

- `profileSum D a = Σ_{i∈D} a i`，且总满足 `profileSum S a = 1`
  （`squarefree_mobius_triangle_eq` 用 `a p = log p / log m`，`profileSum_log_div_eq_one` 保证 =1）。
- `signedFull S T a b K = Σ_{D⊆S, E⊆T} (−1)^{|D|+|E|} K(Σ_D a, Σ_E b)`
  （对两个 primeFactors 集合的所有子集求和）。
- `halfCut t`：`t<1` 取 1、`t=1` 取 1/2、`t>1` 取 0——**互补截断**边界（t 与 2−t 配对）。

零/边界定理的精确假设：
- `signedFull_linear_eq_zero`：K = `linearKernel u v = 1−u−v`，**S、T 均非空** ⇒ 0。
- `signedFull_product_eq_zero`：K = `productKernel = u·v`，**`2 ≤ S.card ∨ 2 ≤ T.card`**
  ⇒ 0。证明分解 `signedFull = altLinear(S)·altLinear(T)`，单边 ≥2 元素时交错线性矩为 0。
- `signedTriangle_quadratic_even`：K = `quadraticKernel = 1−u−v+2uv`，两 profile 归一
  （=1）、`S,T` 非空、奇偶性 `(−1)^{|S|+|T|}=1` ⇒ 结果
  **`if S.card = 1 ∧ T.card = 1 then 1 else 0`**。
- `signedTriangle_quadratic_singleton_left/right`：单边 singleton 时结果为 1（另一侧也 singleton）
  或 0——**唯一非零边界就是 singleton×singleton，值 ≤ 1**。
- `squarefree_mobius_triangle_eq`：m,q **方自由**，把 `Σ_{d|m,e|q} μ(d)μ(e) K(log d/log m,
  log e/log q) halfCut(...)` **精确等于** primeFactors 子集上的 `signedTriangle`。这是
  **恒等传输**，不是零定理，也不产生界。

### 3.2 我方 E_off_nc 的余项落在哪

逐条对照，hypotheses 在**第一项**就不成立：

1. **索引对象不同**：Kit 的 μ 是 `μ(d)`，d 取遍固定方自由 m 的除子；我方 μ 是
   `μ(I(r))`，指标 I(r)=uv+hh' 是 h 的二次值，随 r 变、且一般不方自由。
   没有固定的 m,q 让 d,e 去当"除子"。
2. **权重不同**：Kit 要求 `Σ_{p|m} log p/log m = 1` 的对数分数；我方权重是常数 1
   （示性对/μ 值本身），没有 halfCut 互补截断，也没有 u+v 的三角形边界。
3. **配对域不同**：Kit 的 (D,E) 跑遍**两个独立**幂集（乘积域）；我方 (r,s) 受同一纤维
   `u·h + v·h' = n` 耦合，不是乘积域，且还挖掉 r=s 与 I(r)=I(s)。
4. 按 §4 的正确分解写 `μ(I)=λ(I)·|μ(I)|`、`|μ(I)|=Σ_{d²|I}μ(d)`，则
   `E_off_nc = Σ_{d,e} μ(d)μ(e) · Σ_{r≠s, d²|I(r), e²|I(s), I(r)≠I(s)} λ(I(r))λ(I(s))`。
   在**同一纤维的完整平方域**上，这个 2 点计数可因子化成两个 1 点和的乘积减对角：
   `(Σ_r μ(I(r)))² − Σ_r μ(I(r))²`（完整 E_off；ncPart = E_off − reflectPart，
   而 reflectPart 是非负可数半壁、已有 0-sorry 上界）。这正是 `fiberL2` 的
   **L² 能量本体**（`B12FiberL2` 的定义），不是"可界 1 点和"：单点 μ 和 S_uv 本身
   没有已知的逐纤维小界（有的话缺口早没了）。展开 |μ| 后单点和写成
   `S_uv = Σ_d μ(d) · Σ_{r: d²|I(r)} λ(I(r))`——一个 **λ 加权二次同余纤维和**，
   恰是路线③的对象；Kit 对 λ 与二次纤维没有任何输入。
   Kit 的零核（交错子集和）作用在**子集格**上，而这里的求和是对**纤维点**；
   d-求和是 μ 权乘 λ-纤维和，没有 `(−1)^{|S|+|T|}` 的子集交错误差项可消。
5. 唯一能被 Kit 严格覆盖的非零边界是 singleton×singleton 的 `≤1` 项；而实测
   E_off_nc = +61092（n=16384）、−292708（n=500000）——**量级差 4–6 个数量级**，
   说明非零主体根本不在 Kit 的边界项里，而在 Kit 假设之外（变指标、二次同余、耦合配对域）。

### 3.3 ②升/降裁决：**降（保持备胎，不升主攻）**

理由一句话：Kit 的零定理全部依赖"固定方自由 m,q + 归一化对数权重 + 独立子集格"，
我方 E_off_nc 是"变二次指标 + 常数权重 + 耦合成对域"；强行展开后余项恰好是
`Σ (S_uv)² − 对角`，即原缺口本体，不是可界 1 点和。数值红旗（E_off_nc≠0 且量级远超
singleton 边界）与结构性判断一致：**"μμ 二点 + 二次核 ⟹ 非对角为 0"在本问题上不成立**，
Kit 只能解释"为什么严格零不可能"，不能提供上界。保留其
`squarefree_mobius_triangle_eq` 作为将来若出现**固定 m,q 除数格**子问题的精确传输工具，
但不投入路线②主线。

---

## 4. λ 换元一句话（勘误 + 正确形式）

**勘误**：`Σ_{d²|m} μ(d) = |μ(m)|`（平方自由指示），**不是 λ(m)**；
`m=p` 时左边 = μ(1)=1，而 λ(p)=−1。

**正确换元（路线③）**：λ 是 μ 与"平方指示函数"的 Dirichlet 卷积，
即对每个 m≥1

> **λ(m) = Σ_{d² | m} μ(m / d²) = Σ_{d | m, m/d 为平方} μ(d)**。

验证：m=p ⇒ μ(p)=−1=λ(p)；m=p² ⇒ μ(1)=1=λ(p²)；
m=pq ⇒ μ(pq)=1=λ(pq)；m=p³ ⇒ μ(p)=−1=λ(p³)。（Dirichlet 级数：
`Σ λ(m)m^{-s} = ζ(2s)/ζ(s) = (Σ_d d^{-2s})(Σ_k μ(k)k^{-s})`。）

**若路线③要从 μ 一侧出发**，正确的分解是
**μ(m) = λ(m) · Σ_{d²|m} μ(d)**（符号 × 平方自由指示；两边对非平方自由 m 同为 0，
对平方自由 m 有 λ=μ 且第二个因子=1）。

对路线③的含义：
- `Σ_{d²|m} μ(d)` 这部分（|μ|）可以配合**二次同余计数** `d² | I(h)` 使用；
- 剩下的 λ(m) 是完全积性 ±1 符号，**不能**由同余计数直接处理，需另接
  λ 的分布输入（BV/Type I-II/奇偶相消）——这正是"λ 级输入"该出现的位置。
- 原勘误若照抄（把 |μ| 当 λ），等于把符号 λ 丢掉换成了平方自由指示，路线③的
  相消对象就错了；先校准此换元再开工是必要的。

---

## 交卷总评

**一句话总评**：路线①的三件套里，`binary_chowla_moebius_of_grh` 是"GRH + 不显式 H₀ +
单点反射和"的渐近定理，而 fiberL2 要的是"n≥1024 逐点 + 固定差 + 二次指标纤维"；
形状与量词都对不上，**不是一层换形能补的**，L-b 必须自建固定差 μμ 输入，
H-adic 引擎也只管线性行列式点计数、吃不下 I(h) 的二次相位；路线②按精确假设应降为备胎，
路线③的 λ 换元需把 `Σ_{d²|m}μ(d)=|μ(m)|` 改为 `λ=μ*1_□`。

| 节 | 三态结论 |
|---|---|
| 1 量词落差 | **换形后仍缺件**：H₀ 无有效值（∃ 量词）；反射单点和→固定差相关是真新引理；纤维稀疏/二次指标/核 K 是工程层；μμ 与 λλ 两版同形同缺陷 |
| 2 H-adic 二次相位 | **不能**（现状）；"改造后能"清单 = FiniteQuadFibers 根计数 + RealPolyWeyl + 二次主项/误差重构，≈ 并入路线③，非轻改 |
| 3 路线② | **降**：Kit 零定理的固定方自由除数格/对数权重/独立子集假设不覆盖 E_off_nc；余项主体 = Σ S_uv²（减对角与 reflectPart）= 原缺口本体，数值 ≠0 且远超 singleton 边界 |
| 4 λ 换元 | 勘误成立：`Σ_{d²|m}μ(d)=|μ(m)|`；正确为 **λ(m)=Σ_{d²|m}μ(m/d²)**（λ=μ*1_□），μ=λ·|μ| |

**对 L-b 施工的直接影响**
1. L-b 不能调 `binary_chowla_moebius_of_grh` 当黑盒：即使忽略 H₀，泛函形状也不同；
   "组装三件全 verified"在 L-b 这一环不成立。开工前应把 L-b 的输入明确为
   **新的固定差 μμ 相关引理**（或改走路线③），并同步向总控报"路线①第三件不匹配"。
   另：该定理带 `DirichletGRH` 假设；接入后 `fiberL2_offdiag_gap`（进而 B12 主链）
   将成为 GRH-条件命题——需总控确认这是可接受的交付形态（裁决书默认接受 GRH 输入，
   但最终定理的陈述形态会变，需显式写进假设桥）。
2. 若仍走路线①：先做 L-a（纯组合，不受影响），同时把固定差输入写成显式假设桥
   （带诚实标注：GRH、固定差、显式阈值/预算），不要把 `∃H₀` 藏进 sorry。
3. 路线②可归档为"否证性检查"：它解释了 E_off_nc≠0 的结构原因，不再投入人力。
4. 路线③若启动，先把 λ 换元校准为 `λ=μ*1_□`，把 |μ| 的平方除子展开交给
   `tk_FiniteQuadFibers`，把符号 λ 交给 λ 级分布输入（BV/Type I-II）。
