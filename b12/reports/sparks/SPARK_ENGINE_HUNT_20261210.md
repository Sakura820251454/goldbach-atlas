# SPARK_ENGINE_HUNT · 无条件 μ/λ 沿二次指标的 2 点相消引擎狩猎

日期：2026-12-10 · 角色：三火花之一（新引擎/文献与 corpus 搜索）· 全程只读
问题：存不存在（corpus 内或经典文献）**无条件**的 μ/λ 沿二次多项式参数的 2 点相消引擎，
强度足以支撑 `fiberL2_offdiag_gap`？
交卷：**无货（黑盒级）**。详见 §0、§4、§5、§7。

---

## 0. 判定（先写死）

**无货。** 四分区弹药库索引 + 经典文献均未找到可直接调用、无条件、形状对口的
μ/λ 二次指标 2 点相消引擎。最接近的五个候选全部在"形状/稀疏度/逐点性"上失败，
而不是只在"速率"上失败：

1. **Green–Tao 2012（含 Bourgain 多项式相位）**：无条件、速率 N·log^{-A}N（对速率绰绰有余），
   但控的是 `μ(n) × n 的 nilsequence`，不是 `μ(P(h))`（Möbius 在多项式取值上）。
2. **Matomäki–Radziwiłł / MSTT**：无条件，MSTT 甚至"所有区间"逐点成立，但微元是
   `μ(n)`（线性自变量）乘相位；我们的 μ 自变量是二次值 `I(h)`。
3. **Tao 熵减二点 Chowla / Hughes 显式版**：无条件，但对数平均、仿射移位、且显式声明
   "不是自然密度两点相关"；对数平均无法被逐点 n 的缺口消费（§6）。
4. **Frantzikinakis 2018 独立多项式平均 Chowla**：唯一无条件的"多项式移位 2 点相关"引擎，
   但在 m 上平均、在移位 n 上按一致密度收敛；我们的配对沿一条二次曲线耦合，基底稀疏。
5. **#8514 GL₂ 谱路线（Kuznetsov/谱大筛）**：corpus 里只有 Weil 界的 Kloosterman 几何二阶矩，
   没有 μ/λ 接口（`kloosterman_mu=0`、`spectral_mu=0`）；且谱/分布型方法过不了三关的
   Type-I-blind 对手（违例 9.40×）。

弱横杆重评（§5）不改变结论：松弛只把"所需强度"从幂次相消降到**对数/次多项式相消**，
但所有候选的障碍是**全和→稀疏二次子集**的转接与**逐点 n 的全称量词**，不是强度。
`N` 可任意大只放宽阈值，不提供任何"例外集"空间。

---

## 1. 缺口的精确量词与强度折算（两种横杆）

### 1.1 冻结题面与缺口

- 冻结题面：`D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12SecondaryVaughanBilateral.lean:38-39`
  `∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖F n‖ ≤ e·n`——**无条件、逐点 n**，无 GRH 槽位、无例外集。
- 唯一缺口：`D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12FiberL2.lean:847-850`
  ```
  fiberL2Off n ≤ n·log²(n+2) − cardBound n      (n ≥ 1024)
  ```
- 结构（同文件 44-52 行 + `B12Gate2.lean:40,47-51` + `B12MuCross.lean:20-21,231-232`）：
  `M = ⌊n^{1/10}⌋`，`H = n/M ≈ n^{0.9}`，共振四元组 `(u,v,h,h')` 满足
  `1≤u,v≤M`、`1≤h,h'≤H`、`u h + v h' = n`，指标 `I = u v + h h'`；
  `fiberL2Off = Σ_{u,v} Σ_{r≠r' in fiber} μ(I(r))μ(I(r'))`
  `= Σ_{u,v} [S_{u,v}² − Σ μ²]`，`S_{u,v}=Σ_{fiber} μ(I)`。
  故缺口 ⟺ `Σ_{u,v} S_{u,v}² ≤ n log²(n+2)`（对角被 cardBound 吸收）。

### 1.2 与 n≥1024 阈值的关系（自检）

非空纤维需 `n ≤ (u+v)H`，即 `u+v ≳ n/H = M`。`Mdiag 1024 = ⌊1024^{0.1}⌋ = 2`，
正是 `M≥2` 的起点——冻结阈值的 1024 与组合可行性一致。n=1024 时纤维
`u=v=2`：`h+h'=512`，511 个点，`S²` 已可能超过 `n log²≈4.9×10⁴`（trivial 511²≈2.6×10⁵），
所以即便在阈值处也必须真相消。

### 1.3 尖锐平凡界（本轮新算，重要）

固定 `(u,v)`，`g=gcd(u,v)`。同余 `u h ≡ n (mod v)` 可解的必要条件是 `g | n`；可解时
`c_{u,v} ≤ min(Hg/v, Hg/u)+1 = Hg/max(u,v)+1`（两方向 residue 类计数）。
于是（只用 `|μ|≤1` + 可解性，不用任何分布输入）：

```
Σ_{u,v} c_{u,v}²  ≤  2H² · Σ_{g|n} Σ_{a,b≤M/g} 1/max(a,b)²  +  2Σ_{u,v:g|n} 1
                 =  2H² · O(τ(n) log M)  +  O(M²)
                 =  n^{1.8+o(1)}        （H² = n^{1.8}, M² = n^{0.2}）。
```

关键点：**粗糙界 `Σc² ≲ n^{1.9}` 没有用 `g|n`**；用了可解性后平凡界降到 `n^{1.8+o(1)}`，
其中 `n^{o(1)}` 是除子因子 `τ(n)`（最坏情形：高度合数 n 在 `[M/2,M]` 附近有 `n^{o(1)}`
个大纤维，每个 `c≈H`）。这个阶与并行火花 C 的弱横杆 `n^{9/5}/log²` 同阶——**弱横杆只差
一个次多项式因子**，原横杆 `n·log²` 则差 `n^{0.8−o(1)}/log²`（平方根级）。

| 横杆 | 目标 | 相对尖锐平凡界 `n^{1.8+o(1)}` 所需相消 |
|---|---|---|
| 原冻结缺口 | `n·log²` | `n^{0.8−o(1)}/log²`（≈ 每大纤维平方根） |
| 弱横杆（火花 C） | `n^{9/5}/log²` | `n^{o(1)}·log²`（需吃掉 τ(n) 除子因子） |
| 粗界口径（火花 C 表述） | `n^{9/5}/log²` | 相对 `n^{1.9}` 即 `n^{0.1}log²`（`log⁴` 视装配常数） |

### 1.4 大纤维的代数形状（研究线索，不是引擎）

恒等式（逐点验证）：
```
I + n = (u + h')(v + h),      I − n = (u − h')(v − h),
I² − n² = (u² − h'²)(v² − h²).
```
即指标是"移位乘积"：`μ(I) = μ(xy − n)`，`x=u+h'`, `y=v+h`。大纤维（`v|n`, `u=kv`,
`k≈M/v`）上配方得
```
I = (n/(2kv))² + (kv)² − k·(h − n/(2kv))² = C − k y²,
```
`C` 为有理平方 ⟺ `n² + 4k⁴v⁴` 为平方（Pythagoras 型，稀有）。一般纤维的二次式在 Q 上
不可约——这正好落在"Chowla 多项式取值"公开问题的核心（§3.7、§3.8）。

---

## 2. 弹药库索引检索（四分区）

索引目录：`D:\AIproject\goldbach\goldbach-work\.arsenal_tmp\lti\`
（任务书写 `.arsenal_tmp`；实际四个 `index_*.jsonl.gz` 在此）。行数：

| 分区 | 行数 | 说明 |
|---|---|---|
| index_conjectures | 553,277 | goldbach-proofs 主库（repo `CGandGameEngineLearner/goldbach-proofs`）|
| index_migrated | 112,430 | 迁移库（含 subfish-zhou `goldbach-lean` 的 MathlibNt 分析数论库）|
| index_mathlib | 242,758 | mathlib4 |
| index_formalpapers | 4,584,229 | google-deepmind/formal-papers（1.9 GB 解压）|

方法：Python gzip 全量扫描（三小分区 + formalpapers 前缀）＋ formalpapers 流式正则补扫；
匹配 `name + sig`，case-insensitive。工作脚本与原始命中在
`D:\AIproject\goldbach\research_local\audit\sparks\_tmp_engine_hunt\`
（`census_conj.py`、`census_conj.json`、`hits.jsonl`、`fp_rare.jsonl`）。
先前的 typ 代理已做过两轮全库扫描（`.arsenal_tmp\scan\{scan_out,decisive_out,grail_out}.txt`），
本轮结论与其 `AMMO_GAP_CHECK.md` 一致并补上了精确计数。

### 2.1 goldbach-proofs 主库全量 census（553,277 行）

| 关键词 | 命中行数 | 判读 |
|---|---|---|
| bourgain | **0** | 无 Bourgain 引擎 |
| radziwill | **0** | 无 Radziwiłł 定理 |
| matomaki | 8 | 全部是 `matomaki_square_minor`（8 份副本；minor-arc 平方相位估计，非 MR 短区间定理）|
| sarnak | **0** | — |
| daboussi | **0** | — |
| entropy_decrement | **0** | 无 Tao 熵减 |
| log_average | 26 | 全是 `zeroCount_mul_log_le_circleAverage` 类误命中 |
| spectral ∧ (μ/λ/chowla/kloosterman/kuznetsov) | **0** | 谱与 μ/λ 零接口 |
| kloosterman ∧ (μ/λ/chowla) | **0** | Kloosterman 与 μ/λ 零接口 |
| two_point ∧ (μ/λ/chowla) | **0** | 无两点引擎 |
| correlation ∧ (μ/λ) | 418 | 全部 `ChowlaTypical{Liouville,Moebius}Cancellation`（215/200）+ BinaryChowla（2）+ 1 其它；即已知 GRH/反射族 |
| chowla | 2152 | 全部落在 `BinaryChowla*`、`ChowlaTypical*`、`ChowlaHadic*`、`ChowlaReflected*` 家族（GRH/线性反射/H-adic 行列式点计数）|
| kuznetsov | 74 | 全部 `Conjectures/SieveParity/{KuznetsovGeometricSecondMoment,BesselKuznetsovTransformDecay}` |
| kloosterman | 814 | `KloostermanGeneralWeilBound`、`KloostermanPrimePowerWeil`、`B13*Saving`、`FareyHyperbolaRectangles`——都是相位/Weil 界 |
| hua | 19 | Chen 稀疏立方、Erdős 问题中的相位块界，非 Hua 均值 |
| weyl | 161 | `doubleWeylSum` 等相位和（含 `SingleN*Grh/Weyl*`，GRH 件）|
| vinogradov | 1250 | `VinogradovThreePrimes`、`VinogradovPolylogMinorSaving`——相位/素数指数和 |
| large_sieve | 249 | Selberg 大筛、增量大筛、Gram 大筛——Type I 分布工具 |
| type_ii | 1222 | QuadraticPrimes/LpfBaseline 等 Vaughan Type II 机器 |
| polynomial ∧ μ/λ | 1496 | 绝大多数是 `LiouvilleRed3FactorDistribution`（1430 行，λ 在短 AP 中的分布型目标，Type I 风味；非二次值 2 点引擎）与本项目自有 B12 文件；无引擎 |
| two_point | 636 | 全是 `twoEndpointAPError`、`two_point_pow_aux`、Rademacher 两点等误命中 |
| halasz | 340 | 269 行是 Erdős P1201 的 `halaszMertensConstant`；其余是 Chen 文件里名为 `halasz` 的 Hilbert 空间 Cauchy–Schwarz，不是 Halász 均值定理 |

**Corpus 判定**：主库有大量 μ/λ **机器**（Vaughan Type II、大筛、BV、Kloosterman/Weil、
H-adic 点计数、反射 Chowla），但**没有任何一条无条件的"μ/λ 沿二次指标 2 点相消"声明**；
与 `AMMO_GAP_CHECK.md` 的"553,277 行无端到端固定移位 μμ 定理"互证，并进一步显示
**谱×μ、Kloosterman×μ、两点×μ 三个复合检索都是 0**。

### 2.2 其余三分区

- **migrated（112,430）**：含 subfish-zhou/wu2008 的 `MathlibNt` 分析数论库
  （Vaughan Type I/II、大筛、BV、Fouvry 型 Poisson——`vaughan 516`、`large_sieve 86`、
  `vinogradov 81`、`kloosterman 79`），全部是 Type I/II 与相位工具；无 Chowla/MR/Tao/Bourgain。
- **mathlib（242,758）**：`liouville 77`、`mobius` 若干都是基础算术函数定义/恒等式；
  无解析数论引擎。
- **formalpapers（4,584,229）**：Python 扫描在 4.58M 行上过慢（1.9 GB 解压），
  改流式正则补扫；命中的 11,987 行中：`weyl 9622` 是 Weyl 群/Lie 代数，
  `bourgain 1438` 是 Banach 格 **Bourgain–Diestel 性质**，`davenport 363` 是矩阵 Davenport 界，
  `chowla 198` 是 **Chowla 余弦和**（另一问题），`kuznetsov 4` 是 ODE 的 Lyapunov–Kuznetsov 量，
  `kloosterman 2` 是有限域 Weil 界，`vinogradov 72` 是相位指数和，`large_sieve 1` 是 well-spaced 覆盖。
  **零个** 解析数论 μ/λ 引擎。（诚实边界：formalpapers 扫描为部分覆盖，但其语料是
  DeepMind formal-papers 的通用数学形式化，与本题引擎无关。）

### 2.3 corpus 结论

**四分区 corpus 内无货。** 这不是"没找到"，而是三个复合检索（谱×μ、Kloosterman×μ、
两点×μ）精确为 0，且 `bourgain/radziwill/sarnak/entropy_decrement` 全为 0。
主库的 Chowla 家族全部可归类为：GRH 输入（`binary_chowla_moebius_of_grh` 显式取 `DirichletGRH`；
`ChowlaTypical*` 的陈述本身无 GRH 形参，但 COORD `STEP7-B2-AMMO-MINED` 记录其证明链输入为
"GRH+Vaughan 三线"——按纪律同样不可进链）、线性反射模板（`H−q·h`）、
或 H-adic 行列式点计数（`ChowlaHadicFiberEquidistribution`，AMMO_GAP_CHECK §2 已实读确认其无二次/Weyl 机器）。

---

## 3. 候选引擎逐个核对（精确量词/速率/失败点）

### 3.1 Green–Tao 2012（与 Bourgain 多项式 Möbius 正交性）

- **Bourgain, arXiv 1112.1032**（"On the correlation of the Moebius function with random
  rank-one systems"）：Möbius 与 rank-one 系统正交，`o(N)`，**无速率**；是后续结果的先驱。
- **Green–Tao, arXiv 0807.1736**（Annals 2012）：对任意多项式 nilsequence `F(g(n)Γ)`，
  ```
  (1/N) Σ_{n≤N} μ(n) F(g(n)Γ) ≪_A log^{-A} N   (∀A>0)
  ```
  **无条件**；摘要并声明"μ 与任意 bracket polynomial 不相关"——即
  `Σ_{n≤N} μ(n)e(P(n)) ≪ N log^{-A}N`（P 为实系数多项式相位）。
- **形状**：μ 作用在**线性自变量 n** 上，乘以 **n 的相位**。我们的缺口是
  `μ(I(h))`——μ 作用在**二次值**上，且根本没有相位。两者不可互推：
  `μ(n)·e(P(n))` 是"Type I × 振荡相位"，`μ(P(h))` 是"多项式取值上的 μ"（Chowla 本体）。
- **速率**：`N log^{-A}N` 对原横杆 `n log²` 都绰绰有余（log^{-A} ≤ log²），弱横杆更不用说。
  **失败点纯粹是形状**，不是速率。
- **补充**：Green–Tao 的证明依赖定量 nilsequence 等分布（arXiv 0709.3562），
  常数不显式但对我们的"存在 N"无碍（N 自由）。

### 3.2 Matomäki–Radziwiłł 及后续（短区间/几乎全区间/几乎全尺度）

- **MR 2016（arXiv 1501.04585）**：对乘性函数，`μ` 在**几乎所有**区间 `[x, x+ψ(x)]`
  （`ψ(x)→∞` 任意慢）内有相消。**普通平均**（非对数平均），但"几乎所有 x"，
  且是**1 点** `Σ_{x<n≤x+ψ} μ(n)`。
- **MR II 2020（arXiv 2007.04290）**：在所有几乎处短区间给出**幂次节省**，
  仍是"almost all intervals"。
- **MSTT 2022（arXiv 2204.03754，"All intervals"）**：对**所有**区间 `(X, X+H]`，
  `H ≥ X^{5/8+ε}`，任意 nilsequence，
  ```
  Σ_{X<n≤X+H} (f(n)−f♯(n)) F(g(n)Γ) ≪ H log^{-A} X,   f ∈ {Λ, μ, d_k}
  ```
  **无条件、逐点 X、所有区间**——这是"平均化墙"在**线性形状**下被彻底击穿的证明。
  但微元仍是 `μ(n)`（自变量 n 线性）乘相位，**不是** `μ(P(h))`。
- **MRT 2020（arXiv 2007.15644）**：在 `x` 上平均的所有多项式相位
  `λ(n)e(−P(n))`；平均口径，非逐点。
- **失败点**：全部是 "μ(n) ×（n 的相位/常数）" 形状。我们的 μ 自变量是二次值，
  且求和变量 h 与 μ 的自变量不同。即使把 `I(h)` 反解成 m，像集是稀疏二次序列
  （密度 ~`n^{-0.8}log n`），全区间定理不能限制到稀疏子集。

### 3.3 Tao 熵减二点 Chowla 及显式化

- **Tao 2016（arXiv 1509.05422）**：对 `a₁b₂−a₂b₁≠0`，
  ```
  Σ_{x/ω<n≤x} λ(a₁n+b₁)λ(a₂n+b₂)/n = o(log ω),   ω=ω(x)→∞
  ```
  **无条件**，破 parity barrier，但：**对数平均**（权 1/n）、**仿射形**、`o(log ω)` 无速率。
- **Tao 2016b（arXiv 1605.04628）**：对数平均 Chowla ⟺ 对数平均 Sarnak。
- **Hughes 2026（arXiv 2609.28526）**：把熵减证明定量化，"effective logarithmic two-point
  Chowla bounds in every window"；阈值 `x ≥ ω ≥ exp₄(C h ε^{-2})`（四重指数塔），
  摘要明确写："These results concern logarithmic averages, **not natural-density
  two-point Chowla correlations**."
- **Pilatte 2023（arXiv 2310.19357）**：`Σ_{n≤x} λ(n)λ(n+1)/n ≪ (log x)^{1−c}`；
  Helfgott–Radziwiłł 2021：`log x/(loglog x)^{1/2}`。均为对数平均。
- **失败点**：对数平均在 n 上，不能给逐点 n 的界（§6）；且仿射移位≠二次纤维配对。
  即使弱横杆只需对数级节省，也必须先解决"对数平均→逐点/稀疏子集"的转接——
  这一步不存在已知工具。

### 3.4 MRT 2018（几乎全尺度）

- **arXiv 1809.02518**：k 点 Chowla（k 奇数或 k=2）对**几乎所有尺度 X**（零对数密度例外集）
  成立：`E_{n≤X} λ(n+h₁)…λ(n+h_k) = o(1)`；仿射移位。
- **失败点**：例外集是零对数密度，但冻结题面是 `∀n≥N`（无例外）；且仿射移位。

### 3.5 Frantzikinakis 2018（独立多项式平均 Chowla）——最接近的 2 点多项式引擎

- **arXiv 1606.08420, Theorem 2.1**（实读 arXiv HTML）：设 `p₁,…,p_ℓ: ℕ^r→ℤ` 独立多项式，
  `f₀,…,f_ℓ` 乘性、至少一个 strongly aperiodic（λ/μ 满足），则存在区间序列
  `M=([M_k])`，`M_k→∞`，使
  ```
  UD-lim_{n→∞} ( E_{m∈M} f₀(m) f₁(m+p₁(n)) ⋯ f_ℓ(m+p_ℓ(n)) ) = 0.
  ```
  即：**在 m 上平均**、移位是**独立多项式的独立变量 n**、收敛是 n 的**一致密度**。
- **失败点**：(i) 平均变量是 m（基底），我们可提供的平均变量只有 (u,v)，而 (u,v)
  求和正是缺口的 L² 本体，不能当定理的 E_m 用；(ii) 移位 `p(n)` 是独立变量 n 的多项式；
  我们的配对差 `D=I(h')−I(h)` 随 h 变化，`STEP7-B3-SHIFT-PROFILE` 实测 n=8192：
  296 万对、65.7 万 distinct D、**每 D 均值仅 4.5 对**，质量不集中（top10 |G(D)| 占 Σ|G| 0.1%），
  没有"独立平均移位"可用；(iii) μ 的自变量是 `m`（线性）与 `m+p(n)`（线性移位），
  不是二次值。
- **价值**：它是唯一无条件的"多项式移位 2 点相关"框架，若未来需要重排，这是模板；
  但按上述形状检验，不能直接消费。

### 3.6 Teräväinen 2020（Liouville 在多项式自变量）

- **arXiv 2010.07924**：`λ(P(n))` 无穷次变号，若 (i) P 在 Q 上分解为线性因子；
  (ii) P 是可约三次；(iii) P 是某类二次之积；(iv) P 不在密度零例外集。
  对 (i) 更一般地证明 `Σ g(P(n))` 的非平凡相消（"99% Elliott"），g 为有界乘性函数。
- **失败点**：变号不是和界；可分解 P 是特例（我们的二次式一般不可约，§1.4）；
  1 点而非 2 点；且"密度零例外集"不含全称保证。**不够当引擎**，但它是
  "μ/λ 在多项式取值上"最接近的正面定理，可作为可行性参照。

### 3.7 二次多项式上的 Möbius（2026 前沿）

- **arXiv 2610.41356**（"Primes and the Möbius function over quadratic polynomials"）：
  对**几乎所有** `h ≤ X^{1/2−o(1)}`，`Σ_{n≤X} μ(n²+h)` 有相消。
- **失败点**：almost all h；我们的多项式系数由冻结目标 n 与 (u,v) 唯一决定，
  不能选 h；且是全称 `∀n`，零密度例外不可用。**二次值相消的最强公开结果仍是平均型。**

### 3.8 2026 固定移位突破（binary Chowla / 移位素数）

- **Duker Lichtman, arXiv 2611.28392（2026-11）**：
  `Σ_{n≤x} μ(n)μ(n+1) ≪_ε x/(log x)^{1−ε}`；并 `Σ_{p≤x} μ(p+2) ≪ π(x)/(log x)^{1/2−ε}`。
  这是**固定移位、自然密度**的幂次/对数节省，无平均。
- **Lü–Wang–Wu, arXiv 2610.20242（2026-10）**：证明 `Σ_{p≤x} μ(p+2)=o(π(x))`
  （Hardy–Littlewood–Chowla 猜想）。
- **失败点**：固定移位 1（或素数移位 2），线性自变量；节省为 log 幂，**无幂次节省**
  （`x/(log x)^{1−ε}`）。我们的配对差 D 从 ~1 到 ~n^{1.8} 变化，且基底是稀疏二次像；
  即使有"所有 D 的一致固定移位界"，也无法限制到 4.5 对/D 的稀疏子集。
  但这是目前**最强的无条件 2 点 μμ 技术**（graph expansion + determinant +
  Poisson–Dirichlet），值得关注其是否可推广到变移位。

### 3.9 双线性 μμ（GCD 二次型）

- **Azimifard, arXiv 2611.00525（2026-10）**：
  `T(N)=Σ_{m,n≤N} μ(m)μ(n)(m,n)²/(mn) = cN + O_ε(N^{2/3+ε})`，幂次节省、无条件。
- **失败点**：矩形自由变量 m,n 上的双线性 μμ 和，不是"二次曲线/纤维稀疏配对"；
  μ 作用在自由变量上，不是 `μ(I(h))`。不能从矩形和限制到二次像。

### 3.10 #8514 GL₂ 谱路线（Kuznetsov / 谱大筛）

- **corpus 实貌**：`Conjectures/SieveParity/KuznetsovGeometricSecondMoment.lean:1017` 的
  主定理（repo `CGandGameEngineLearner/goldbach-proofs`，commit fb471cd6）：
  ```
  ∀ Φ C₁ C₂ ... ∃ C, ∀ q m coprime:
  Σ_{r≥0} (|Kl(m,m;rq)|/(rq))·|Φ(4πm/(rq))|
    ≤ C·τ(q)·τ(m)·(1+√m/q)·log²(qm)
  ```
  这是**几何侧（Weil 界）二阶矩**，不是谱分解；同库另有
  `KloostermanGeneralWeilBound.lean`（225 KB，一般 Weil 界）、
  `KloostermanPrimePowerWeil.lean`、`BesselKuznetsovTransformDecay.lean`。
  **census：`kloosterman ∧ (μ/λ/chowla) = 0`，`spectral ∧ (μ/λ/chowla) = 0`。**
- **文献边界**：Kuznetsov 迹公式与谱大筛（Deshouillers–Iwaniec）作用于 GL₂ 自守形式的
  Fourier 系数 `ρ_f(n)`/`λ_f(n)`（除数型/自守权重）。`μ` 是 `1/ζ` 的系数，**不是 GL₂
  L-函数的系数**；delta-symbol 方法能处理除数型权重，处理不了 λ 的符号（parity barrier）。
  已知"μ + 谱"的结果是 horocycle flow / Möbius disjointness（Bourgain 1110.0992），
  形状是 `μ(n)f(nα)`，不是二次值相关。
- **三关**：COORD `STEP7-B1-ADVERSARY-3GATE`：Type-I-blind 对手 `(-1)^{Ω≤Q}` 在
  fiberL2/(n log²) 上违例 **9.40×**，u_ν 违例 **16.47×**；谱/分布型方法是线性统计
  （Type-I-like），无法区分 P*。**即使有 μ 接口也过不了三关。**

### 3.11 Hua 二次数论积分 / Vinogradov / Weyl

- **corpus/本地**：`lx_VinogradovMeanValue.lean:1995` `hua_lemma`：
  `∫₀¹ ‖Σ_{n≤N} e(αn^k)‖^{2^k} ≪_ε N^{2^k−k+ε}`；
  `tk_RealPolyWeyl.lean:159` `weyl_sum_real_polynomial_bound`（实系数多项式相位的 Weyl 界，
  直接吃 I(h) 的二次相位）；`lx_Enc_ExpSums.lean` 的 `vinogradov_prime_exp_sum_bound`、
  `lx_Enc_WeylBounds.lean`。
- **适用边界**：这些是**相位和**引擎，控制 `Σ e(P(n))`；我们的缺口是**μ 权重**的纯算术和，
  没有相位可喂。只有在 Vaughan 分解之后、把 μ 系数分离出去，Weyl/Hua 才能界"相位因子"；
  但它们对 μ 的符号/parity 没有任何输入。**不能当引擎**，只能当装配中的局部工具
  （路线③的 Weyl 因子层）。

### 3.12 大筛 / Bombieri–Vinogradov / Type II

- **corpus**：`SelbergSharpLargeSieve.lean`、`MultiplicativeLargeSieve.lean`、
  `additive_large_sieve`（FrontierType2B*）、`gram_large_sieve`、
  `MobiusBV`（`ShiftedPrimeSquareLayers.lean`，无条件的 μ 的 BV 型分布）、
  migrated MathlibNt 的 Vaughan Type I/II。
- **失败点**：大筛/BV 是**分布型（Type I）**信息；三关的 Type-I-blind 对手违例 9.40×，
  证明只用 Type I/筛权重信息**必然失败**（`B12FiberL2.lean` 文件头纪律也已写死）。
  BV 管的是 μ 在**线性 AP** 中的分布，不是二次值；Vaughan Type II 是线性双线性形，
  不是"二次值上的 2 点相关"。

### 3.13 Halász / pretentious

- **corpus**：`halasz 340` 全部是 `halaszMertensConstant`（Erdős P1201）与一个名为
  `halasz` 的 Hilbert 空间 Cauchy–Schwarz；无 Halász 均值定理；`pretentious` 仅 2 条
  （`UniformlyNonpretentious` 定义）。
- **文献**：Halász 定理给乘性函数在**区间**上的 1 点和相消；`μ(P(h))` 作为 h 的函数
  **不是乘性函数**（P(h) 的因子结构与 h 的因子结构无关）。**不适用。**

### 3.14 多项式 Chowla 的公开状态（边界锚）

- Borwein–Choi–Ganguli（arXiv 1109.3107）摘要明说：Chowla 猜想
  `Σ_{n≤x} λ(f(n))=o(x)` 对 `deg f > 1` **"seems to be extremely hard and still remains
  wide open"**——连 1 点的 o(x) 都没有。
- Teräväinen 2020 只给变号/特殊 P。
- 2610.41356 只给 almost all h。
- **推论**：任何声称"无条件二次值 2 点相消"的引擎，至少要先跨过"1 点 o(H) 未知"这堵墙；
  我们的缺口反过来蕴含大纤维上的 1 点平方根型界（§1.3），所以比已知公开问题更强。

---

## 4. 排名表

"适配度"按 **对象（μ 在二次值 vs μ 在线性自变量）× 求和集（稀疏二次像 vs 全区间/全盒）×
量词（逐点 n vs 平均/almost all）** 三项判。速率列按原横杆 `n·log²` 判；弱横杆见 §5。

| # | 引擎 | 无条件? | 速率 | 与我们量的适配度 | 离 n·log² 差距 | 第一步 |
|---|---|---|---|---|---|---|
| 1 | **Green–Tao 2012 强正交于 nilsequence**（含 Bourgain 多项式相位，arXiv 0807.1736 / 1112.1032） | ✓ | `N log^{-A}N`（∀A，常数不显式） | **形状错**：`μ(n)·e(P(n))`，不是 `μ(P(h))`；无相位可用 | 速率 0 差距；形状 ∞ | 写下 `μ(I(h))→μ(n)×相位` 的恒等/转接尝试；预期失败（无此恒等） |
| 2 | **MSTT 2022 所有区间高阶一致**（2204.03754；MR 1501.04585、MR II 2007.04290、MRT 2007.15644） | ✓ | `H log^{-A}X`；H≥X^{5/8+ε}；MR 为 almost all intervals | **形状错 ×2**：1 点、线性自变量 μ(n)×nilsequence；非 μ 二次值 | 速率 0；形状 ∞ | 检验是否存在 `Σ_h μ(I(h)) f(h)` 的区间嵌入；预期不可嵌入 |
| 3 | **Tao 熵减二点 Chowla**（1509.05422；Hughes 2609.28526；Pilatte 2310.19357） | ✓ | `o(log ω)`；Hughes 阈值 `exp₄(Chε^{-2})`；显式声明非自然密度 | **对数平均 + 仿射形**；非逐点、非二次值 | 速率在弱横杆下可能够（log 级）；形状/逐点 ∞ | 做 §5.2 的对数平均重排判定（预期在第 2 步失败） |
| 4 | **MRT 2018 几乎全尺度 Chowla**（1809.02518） | ✓ | `o(1)`（k 奇或 2），零对数密度例外尺度 | almost all scales + 仿射 | 例外集 ∞（题面无例外） | 无（量词不匹配，不可修） |
| 5 | **Frantzikinakis 2018 独立多项式平均 Chowla**（1606.08420 Thm 2.1） | ✓ | `UD-lim_n E_{m∈M} = 0`（定性、平均 m、一致密度 n） | **最接近的 2 点多项式引擎**，但平均变量是 m、移位 n 独立；配对沿二次曲线耦合 | 弱横杆下速率可能够；形状/平均 ∞ | **形状检验**（§7）：把 `(I(h),I(h'))` 写成 `(m, m+p(n))` 且 m 在区间稠密——用 n=8192/16384 的移位谱数据判死/判活；半天 |
| 6 | **Teräväinen 2020 Liouville 在多项式自变量**（2010.07924） | ✓ | 变号（无速率）；99% Elliott（P 分解为线性因子） | 1 点、特殊 P、变号不是和界 | 强度/形状双缺 | 检查大纤维二次式的判别式平方条件（Pythagoras）出现率；预期 n^{o(1)} 稀有 |
| 7 | **二次多项式上的 μ（almost all h）**（2610.41356） | ✓ | 未读全文；almost all `h≤X^{1/2−o(1)}` | almost all h；h 由目标 n 决定，不能选 | 例外集 ∞ | 无（almost-all 不能支撑 ∀n） |
| 8 | **Duker Lichtman 2026 binary Chowla / Lü–Wang–Wu 2026**（2611.28392 / 2610.20242） | ✓ | `x/(log x)^{1−ε}`（固定移位 1）；`μ(p+2)≪π(x)/(log x)^{1/2−ε}` | 固定移位、线性自变量；无幂次节省 | 稀疏子集无法从全和限制；弱横杆下 log 节省也未必够（τ(n) 因子） | 读 graph-expansion/determinant 方法是否可处理变移位；文献调研 1 天 |
| 9 | **双线性 μμ GCD 二次型**（2611.00525） | ✓ | `cN+O(N^{2/3+ε})` | 矩形自由 m,n；μ 在自由变量 | 形状 ∞ | 无（不能限制到二次曲线） |
| 10 | **#8514 GL₂ 谱（Kuznetsov/Kloosterman）** | ✓（corpus 件） | Weil 界二阶矩 `Cτ(q)τ(m)(1+√m/q)log²(qm)` | **无 μ/λ 接口**（census=0）；GL₂ 系数≠μ；Type-I-like | 形状 ∞；三关 Type-I-blind 违例 9.40× | 若要追：先写"μ-加权 Kloosterman 和"的恒等式；预期不存在 |
| 11 | **Hua/Vinogradov/Weyl**（hua_lemma、weyl_sum_real_polynomial_bound） | ✓ | `N^{2^k−k+ε}` 等相位界 | **相位引擎**，不是 μ 权重；缺口无相位 | 形状 ∞ | 无；只作路线③的 Weyl 因子层 |
| 12 | **大筛/BV/Type II**（SelbergSharp、MobiusBV、Vaughan） | ✓ | BV 型 `x/log^A x`；Type II 双线性 | **Type I 分布/线性双线性**；三关 Type-I-blind 违例 9.40× | 形状 ∞ | 无（纪律已写死：非 Type-I 可证） |
| 13 | **Halász/pretentious** | ✓ | 区间 1 点相消 | `μ(P(h))` 对 h 非乘性 | 不适用 | 无 |
| 14 | **corpus 内 Chowla 家族**（BinaryChowla/ChowlaTypical/ChowlaHadic） | ✗（binary 显式取 DirichletGRH；typical 按 COORD 记录证明输入含 GRH） | 反射单点渐近 `H/log^{1−ε}H`；条件件 | 反射 H−n / 线性模 H；非二次纤维 | 量词/形状/无条件性三不符（AMMO_GAP_CHECK 已定案） | 无（GRH 绝对不可用） |

**排名解读**：按"可追性"（形状相近度 × 改造代价）排，前三是
① Frantzikinakis（唯一 2 点多项式框架，但平均变量不对）、
② Green–Tao/MSTT（速率/逐点性都强，但对象是 μ 线性自变量）、
③ 2026 固定移位突破（技术最强，但固定线性移位）。
三者都不是黑盒，且改造都需要新的转接定理。**没有一条能在当前 corpus/文献里"直接调"。**

---

## 5. 弱横杆重评（总控 2026-12-10 更新后）

总控更新（来自并行火花 C，本报告采纳为评估口径）：
- ① 冻结题面只要**定性 o(n)**，`N` 可任意大 ⇒ 无速率/差速率的定性结果可能够用；
- ② 所需强度最弱到 **`~n^{9/5}/log²`**（即相对粗界 `n^{1.9}` 的 `n^{0.1}log⁴` 级相消即可，
  不再是 `n·log²`）；
- ③ GRH 仍**绝对不可用**（本报告所有候选的"GRH 件"一律只作参照，不进推荐链）。

### 5.1 弱横杆的精确量化：它把问题变成"次多项式节省"

用 §1.3 的尖锐平凡界 `Σc² ≤ n^{1.8+o(1)}`（`o(1)` 来自 `τ(n)`）：

| 口径 | 目标 | 所需节省 | 性质 |
|---|---|---|---|
| 原缺口 | `n log²` | `n^{0.8−o(1)}/log²` | 幂次（平方根级） |
| 火花 C 粗界口径 | `n^{9/5}/log²` 对 `n^{1.9}` | `n^{0.1}log⁴` | 小幂次 |
| **尖锐口径（本报告）** | `n^{9/5}/log²` 对 `n^{1.8+o(1)}` | `n^{o(1)}log²` | **次多项式**（要吃掉 `τ(n)`） |

结论：**弱横杆把"需要幂次相消"降为"需要次多项式/对数级相消"**。这是一个实质松弛：
原缺口要求每大纤维平方根级相消（远超公开问题）；弱横杆只要求比 `τ(n)` 除子因子再小
`log²`，随机模型（每纤维 `|S|≈√c`）绰绰有余。**但**：
1. 已知的"二次值 μ"结果连 1 点的 `o(H)`（任一幂/对数节省）都没有（§3.14）；
2. 已知的对数节省结果（Tao/Pilatte/Duker Lichtman）都是**全和/固定线性移位**，
   不能限制到我们的稀疏二次像；
3. 弱横杆仍需**逐点 n**（题面无例外集），而所有对数/平均引擎都是 almost all / 平均。

**有限 n 修正（重要）**：弱横杆 `n^{1.8}/log²` 并非逐点弱于原横杆 `n log²`：二者交叉于
`n^{0.8} ≈ log⁴ n`（数值上约 `n ≈ 3×10⁵`）。在 `n ≲ 3×10⁵`（含数值锚 1024–10^5 整段）
弱横杆反而**更强**；`N` 自由只保证渐近弱。若把 Lean 缺口换成弱横杆，有限区间必须保留
`min(n log², n^{1.8}/log²)` 或另补界，否则 n=1024–10^5 的验证不自动成立。

### 5.2 对数平均能否被我们的求和消费？（总控点名）

**判定：不能。** 障碍不在权重、也不在阈值，而在"全和 → 稀疏二次像"的转接。
逐条：

1. **权重不是障碍**：在二进块 `[X,2X]` 内 `1/m ≍ 1/X`，对数平均 `Σ a_m/m` 与均匀平均
   `(1/X)Σ a_m` 只差常数。所以即便 Tao 的权是 1/n，也不会仅因权重而失配。
2. **求和集是障碍（核心）**：Tao/Hughes 的定理对**块内所有 m**求和；
   我们的求和是 `Σ_h μ(I(h))μ(I(h'))`，`I(h)` 是二次像。单个纤维的像密度 ~`H/H² = 1/H = n^{-0.9}`；
   配对（按移位 D 分组）更稀：`STEP7-B3-SHIFT-PROFILE` 实测 n=8192：296 万对、
   65.7 万 distinct D、每 D 均值 4.5 对。全和界 `Σ_{m≤X} a_m` 无法推出稀疏子集上的界
   （没有已知的稀疏转接/传递原理）。
3. **变量对不上**：Tao 定理的两个 λ 自变量是**同一求和变量**的仿射形 `a₁n+b₁, a₂n+b₂`；
   我们的求和变量是 h，μ 的自变量是 h 的二次式；把 h 换成 m=I(h) 后，m 只取二次像，
   且 `h↦I(h)` 不是区间参数化（在顶点两侧各单调，像仍是稀疏集）。
4. **逐点 n 是硬墙**：冻结题面 `∀n≥N` 无例外集；Tao/MRT/Hughes/MSTT 或是 almost all、
   或是对 n 平均、或是对 x 平均。`N` 自由只能把阈值推后，**不能把"almost all"变成"all"**。
5. **(u,v) 平均也不可用**：缺口本身就是对 `(u,v)` 的**平方和**（L² 本体），
   不是对 (u,v) 的平均。若有一个"对 (u,v) 平均"的定理，它给出的界要除以 `M²=n^{0.2}`
   才能威胁缺口，而定理的族的二次式随 (u,v) 变化，无现成结果。
6. **没有单调性/极大不等式**：`fiberL2Off n` 非单调、符号不定，无法从"平均小"推出
   "每个 n 小"。

**小结**：弱横杆放宽的是"强度"，没有放宽"全和→稀疏子集"和"逐点 n"。对数平均引擎
在原理上仍不可消费。

### 5.3 弱横杆下逐候选重排

| 候选 | 弱横杆下速率是否够？ | 形状/逐点是否仍失败？ | 弱横杆下结论 |
|---|---|---|---|
| Green–Tao / Bourgain | 够（log^{-A} ≪ 任何 log 预算） | 是（μ 线性自变量 × 相位） | **仍无货** |
| MSTT all-intervals | 够 | 是（1 点、线性自变量） | **仍无货** |
| Tao/Hughes 对数平均 | 弱横杆下"log 级节省"名义上够 | 是（对数平均 + 仿射 + 稀疏像） | **仍无货** |
| MRT 几乎全尺度 | 够 | 是（例外尺度 + 仿射） | **仍无货** |
| Frantzikinakis | 够（定性 UD 极限） | 是（平均 m、独立移位 n、线性值） | **仍无货**；但值得做形状检验 |
| Teräväinen | 变号不是和界 | 是（特殊 P、1 点） | **仍无货** |
| 2610.41356 | 未定（almost all h） | 是 | **仍无货** |
| Duker Lichtman 2026 | log 节省，弱横杆下"可能够"（需吃 τ(n)） | 是（固定线性移位、全和） | **仍无货** |
| 双线性 GCD | 够（幂次节省） | 是（矩形自由变量） | **仍无货** |
| GL₂ 谱 | 够（Weil 界） | 是（无 μ 接口 + Type-I-blind） | **仍无货** |
| Hua/Vinogradov/Weyl | 够（相位界） | 是（无 μ 符号） | **仍无货** |
| 大筛/BV/Type II | 够 | 是（Type I-blind） | **仍无货** |

**弱横杆重评的总判定**：**结论不变（无货），但理由从"强度不够"转为"形状/稀疏/逐点不够"。**
这很重要：继续找"更强"的引擎是错方向；若还要找，只能找**能处理稀疏二次像的逐点引擎**，
而这正是公开问题本体。

**弱横杆带来的唯一真正新机会（in-house，不是外部引擎）**：尖锐平凡界 `n^{1.8+o(1)}`
离弱横杆只差 `n^{o(1)}log²`。若能把 §1.3 的计数（`g|n` 可解性 + 纤维 pinning `k≈M/v`）
做得比 `τ(n)` 更细，再叠一个**对数级**的 λ 符号相消输入，弱横杆可能在自建路线内收口。
这把"必须找 Chowla 级引擎"降为"必须找对数级 λ 输入 + 精细计数"——但仍无现成引擎。

---

## 6. 平均化空间的 Lean 装配判定

实读装配链（全部逐点 n）：

1. 冻结题面（`B12SecondaryVaughanBilateral.lean:38-39`）：
   `∀ e>0, ∃ N, ∀ n≥N, Even n → ‖F n‖ ≤ e·n`——`F n` 是**单个 n** 的对象，无平均。
2. 缺口（`B12FiberL2.lean:847-850`）在 `fiberL2_le_n_log_sq`（同文件 856-868）
   被**逐 n** 使用：`have hs := fiberL2_offdiag_gap n hn`，再与 `fiberL2Diag_le_card n`、
   `resonance_card_le_cardBound n` 做 `linarith`。
3. `muSum_abs_of_fiber_L2_10`（同文件 870+）在**给定 n** 上把 `fiberL2 n ≤ n log²`
   转成 `|muSumUnweighted n| ≤ n^{0.6}log(n+2)`，也是逐 n。
4. 因此任何"对 n 平均"或"almost all n"的引擎都**无法插入**该装配：没有地方对 n 求和、
   没有例外集可以丢弃、没有单调性/极大不等式把平均转成逐点。
5. `N` 自由只允许把有限多个坏 n（< N）排除，**不允许**无穷例外集；Tao/MRT/Hughes 的
   例外集通常无穷（零密度/零对数密度），即使 N 任意大也删不掉。

**结论**：平均化空间 = **0**。这是量词层的硬约束，与强度横杆无关。

---

## 7. 交卷：最值得追的一条 + 第一步

### 7.1 一句话

**无货。** 不存在可直接调用的无条件 μ/λ 二次指标 2 点相消引擎。弱横杆把"强度"问题
降为"次多项式/对数级节省"，但所有候选仍死在**形状（μ 在二次值 vs μ 在线性自变量）、
稀疏（全和→二次像）、逐点（all-n vs 平均/almost all）**三关。

### 7.2 若必须追一条外部引擎

**追 Frantzikinakis 2018（arXiv 1606.08420）的框架，但只做"形状检验"，不做移植。**
理由：它是唯一无条件的"**2 点相关 × 多项式移位**"引擎，且弱横杆下其定性 UD 极限
在速率上足够；其它候选要么对象错（GT/MSTT 的 μ 线性自变量），要么求和集错
（Tao/Duker Lichtman 的全和/固定移位）。

**第一步（半天，可判死）**：在真实纤维数据上做参数化检验。
对 n=16384 与 n=10^6（取有 `v|n`、`u≈M` 的大纤维），枚举配对 `(I(h), I(h'))`，
计算差 `D=I(h')−I(h)` 的分布，并判定是否存在把配对写成
`(m, m+p(n))`（m 在区间稠密、n 为独立移位变量）的参数化。
判据：若 m 的像密度 ~`1/H` 且 D 的每值重数 ~`O(1)`（`STEP7-B3-SHIFT-PROFILE` 已给
n=8192 的 65.7 万 D / 均值 4.5 对），则定理的 `E_m`（对 m 全区间平均）无法对齐——
**判死**。预期：判死。

### 7.3 更现实的 in-house 方向（若追外部引擎判死）

弱横杆下，真正可动的是 §1.3 + §5.1 的**尖锐计数**：
- 把 `Σc² ≤ n^{1.8+o(1)}` 落成 Lean 引理（用 `g|n` 可解性 + 纤维 pinning），
  量化"弱横杆还差多少"；
- 与 `B12ReflectBudget` 已有的 `reflectPart ≤ cardBound`、`fiberL2Off_eq_reflect_add_nc`
  合并，把非碰撞部分压到最小；
- 剩余若是 `n^{o(1)}log²` 级，则只需一个**对数级 λ 符号相消**输入（不需要 Chowla 级引擎），
  这才可能接上路线③的 BV/二次同余工具链。

**第一步（1–2 小时，纯组合）**：写一个只读数值脚本，对 n ∈ {1024, 4096, 16384, 10^6}
（除子丰富样本 2^k/10^6 与素数样本各若干）精确计算 `Σc²`、`Σ_{g|n} log(M/g)`、大纤维计数，
验证 `n^{1.8+o(1)}` 的实际常数与 `τ(n)` 因子是否真实可达；若实际 `Σc²` 远低于
`n^{1.8+o(1)}`（例如只有 `n^{1.8}/log` 级），弱横杆可能已接近组合可证。

### 7.4 不建议追的

- **GL₂ 谱/ Kloosterman / 大筛 / BV / Type I**：不是"更强就能用"，而是三关
  Type-I-blind 对手 9.40× 违例已判死；谱×μ、Kloosterman×μ 在 corpus 中精确为 0。
- **Hua/Vinogradov/Weyl**：相位引擎，无 μ 符号输入；只能做路线③的 Weyl 因子层。
- **GRH 件**（BinaryChowla、ChowlaTypical、major/minor arc）：冻结题面无条件，绝对不可进链。

---

## 8. 诚实边界

1. **formalpapers 分区为部分扫描**：1.9 GB 解压、4.58M 行，Python/流式扫描均因 I/O 被截断；
   已见 11,987 行命中全部是误命中（Bourgain–Diestel、Weyl 群、Chowla 余弦和、Davenport
   矩阵界、有限域 Kloosterman、Vinogradov 相位和），但其语料是通用数学形式化，
   不含解析数论引擎的风险很低。主库/migrated/mathlib 为**全量**扫描。
2. **文献为 arXiv 摘要/HTML 级核对**：Tao/Hughes/MRT/MSTT/Frantzikinakis 的量词与速率
   均取自 arXiv 摘要或正文（Frantzikinakis 的 Theorem 2.1 取自 ar5iv HTML 实读）；
   未逐行核 PDF 证明。Duker Lichtman 2611.28392、Lü–Wang–Wu 2610.20242、Azimifard
   2611.00525 只读摘要，速率以摘要为准。
3. **"二次值 μ 的 1 点 o(H) 未知"** 依据 Borwein–Choi–Ganguli（arXiv 1109.3107）摘要的
   明示 + 2020–2026 检索未见反例；若 2026 年有未检索到的突破，结论需复核。
4. **尖锐平凡界 `n^{1.8+o(1)}`** 是本报告的推导（§1.3），依赖 `g|n` 可解性与
   `min(Hg/u,Hg/v)` 计数；已逐行验算，但未写成 Lean，常数未优化。
5. **冻结题面的 `n≥1024`**：本报告 §1.2 给出 `Mdiag 1024=2` 的可行性解释；
   若总控的最终装配对阈值另有要求，量级结论不变。

---

*报告完。原始数据/脚本：`D:\AIproject\goldbach\research_local\audit\sparks\_tmp_engine_hunt\`
（`census_conj.json` 为主库全量 census；`hits.jsonl` 三小分区命中；`fp_rare.jsonl`
formalpapers 部分命中；`scan_engine.py`/`scan2.py`/`census_conj.py` 可复跑）。*

