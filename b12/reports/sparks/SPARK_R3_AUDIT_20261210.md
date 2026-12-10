# SPARK_R3 · 路线③整机核审（λ 换元 + 二次同余计数 + 实系数 Weyl/BV）

日期：2026-12-10（含当日晚间"弱横杆"总控更新、及尖锐组合包络 `n^{9/5+o(1)}` 的重评；见 §5.3、§11）
审计员：三火花之一（路线③）
纪律：只读 Lean / 盘上 json；未写未碰任何 B12*.lean；未复跑大计算（仅做 O(1) 手算与 python 标量核算）。

---

## 0. 三态结论（先给）

**原横杆（fiberL2_offdiag_gap 原文，`B12FiberL2.lean:847-850`：n ≥ 1024，`fiberL2Off ≤ n·log²(n+2) − cardBound`）**

> **缺 X_strong；按"现有弹药整机能否证明"口径 = 死。**

缺件：每纤维 μ 和（或每 d 的 λ 二次纤维和）达到**平方根级相消**；且"每 d √"经三角求和后仍有 `(log n)^{2√2}` 级损失，要补掉这层 polylog 需要跨 d 的联合 λ 相消（等价于原 μ 和本身）。三件套中：
- `fp_BV` 是 **Λ（von Mangoldt）/素数的素模 Bombieri–Vinogradov**，Type-I 分布，**不含 λ 奇偶信息**，模数形状（素数 q ≤ √x）与本次需要的平方模数 `4uvd²`（可达 n² 量级）也对不上；
- `tk_FiniteQuadFibers` 给出二次同余的**精确根计数**，只负责 `μ = λ·|μ|` 中的 `|μ|`（平方自由指示）密度，主项是**正的** `6/π²·|F|`；
- `tk_RealPolyWeyl` / `fp_WeylInequality` 只界 `Σ e(P(h))` 型实系数多项式指数和，**吃不到 `λ(P(h))`**（λ 没有可用短傅里叶/指数表示，这就是奇偶障碍）。

**弱横杆（总控更新：冻结题面只要定性 o(n)，N 任意大，H₀ 可吸收；最弱充分形约 `ncPart ≤ C·n^{9/5}/log²`）**

> **缺 X_weak（不是够）。口径说明：若把"路线③整机"严格限定为 `fp_BV + tk_FiniteQuadFibers + tk_RealPolyWeyl` 三件套的封闭组合，则 = 死（三件全是计数/相位件，没有任何一件对 μ/λ 符号给界，见 §5.2(iv)）；若允许新增一个精确命名的 λ 幂次相消 sorry（§6.2），则 = 缺 X，其余装配可 0-sorry 闭合。**

X_weak = 每纤维 μ 和的**幂次相消**：`|S_uv| ≤ C·|F_uv|^{1−δ}·(log n)^B`，`δ > 0` 任意（每 d λ 版：`|Σ_{h∈F, d²|I(h)} λ(I(h))| ≤ C·N_d^{1−δ}(log n)^B`，对 d 一致）。
弱杆把"平方根 + 逐点常数 + n≥1024"降成"任意小正幂 + 常数/阈值任意"：由尖锐平凡界 `Σ c² ≤ n^{9/5+o(1)}`（用 `gcd(u,v) ∣ n` 可解性与双侧 residue 界，见 §5.2 与并行火花 `SPARK_ENGINE_HUNT §1.3`），任意固定幂次 `n^{−δ}` 或 `|F|^{−δ}`（δ>0 任意小）都足以吃掉 `τ(n)` 除子因子。但**没有**把所需相消从幂次级降成对数级：语料库现有的无条件 λ 引擎全部是对数级（`ChowlaTypicalLiouvilleCancellation`、`BinaryChowlaLiouville`，以及外部 harvest 的 OpenAI 007 仿射二点 Chowla `O(X/(log X)^c)`），对数级压不掉 `τ(n)`（`τ(n) ≫ (log n)^A` 沿高合数 n 列）；`LiouvilleRed3FactorDistribution` / `LiouvilleReflectedMoments` 是固定 `n²+1` / 反射素数 `X−p`、且 `d ≤ log X`、`X/loglog X` 级，形状与模数范围都不对。

**量词关键（回应总控："缺的是不是定性 o(N) 的 λ 相消"）**：不是。弱杆下"逐纤维定性 o(|F|)"（无速率）**不够**——Σ 纤维后 `Σ o(|F|)²` 不可控；必须给出**幂次** `N_d^{1−δ}`（或等价的纤维级 `|F|^{1−δ}`），`δ>0` 任意（例如 δ=0.01 即可）。阈值 N₀ 和常数任意（可吸收进最终 N）。精确形式见 §6。
（勘误：本报告初稿曾按错误的纤维质量分布 `Σ|F|^p~n^{1.9−1.8δ}` 推出 `δ>1/18`；该分布错把 `v′=1` 纤维当成 `c≈H`。按双侧 pinning `c≤H/max(a,b)+1`（或单侧界对 `p<2` 的同一指数）重算，**任意 `δ>0` 都够**。粗/尖锐平凡包络的差别只在"无 saving 时的起点"与 Type-I 对手状态，不在 δ 门槛。）

---

## 1. fp_BV 实读：它精确证明什么

**文件**：`D:\AIproject\goldbach\goldbach-work\.arsenal_tmp\vv\fp_BV.lean`（973 行，grep `sorry` = 0；文件头声明 `import PaperLib.NumberTheory.{Analytic.PolyaVinogradov, Sieve.BilinearLargeSieve, Sieve.VaughanCharacterSum}`）。

**函数类**：**Λ 与素数**，不是 μ，也不是 λ。

- `psiIntMod x q a := Σ_{n ≤ ⌊x⌋, n ≡ a (mod q)} vonMangoldt n`（`:40-46`）；
- `thetaMod q a x`：AP 中的素数对数（`:57-59`）；
- 主定理 `sum_prime_Ioc_maxPsiModError_le`（`:722-727`）：

```
(∑ p ∈ (Ioc P₀ Q₀).filter Nat.Prime, maxPsiModError x p)
  ≤ 2^20 · (x/P₀ + x^{19/20} + Q₀·√x) · (log x)^7
```

条件只有 `3 ≤ x`、`1 ≤ P₀`、`Q₀ ≤ √x`。θ 版 `sum_prime_Ioc_maxThetaModError_le`（`:828-834`）常数 `2^20+4`。多对数窗版 `exists_sum_prime_rpow_window_maxPsiModError_le`（`:953-961`）：任意 A>0，存在 B，使 `(log x)^B < p ≤ √x/(log x)^B` 上误差和 `≤ C·x/(log x)^A`。

**是否无条件**：是。陈述里**没有 GRH 槽位**，只靠 Vaughan 四项分解 + 素模大筛（`vonMangoldt_sum_eq_vaughan`、`LargeSieve.primeModulus_globalBilinear_le`）。
**0-sorry 是否属实**：文件本地 grep `sorry`=0、`axiom`=0，属实；传递依赖（PaperLib 三件）未在本次审计中复验编译，只核实陈述与本地文件清洁。

**对三关/本缺口的判定**：`fp_BV` 是 **Type-I/分布信息** 的定理（素数在 AP 中的分布），对 μ/λ 的**奇偶（parity）**完全不可见。任何只由 BV 型信息推出的结论都必须对所有 BV-兼容模型成立；而三关数据（`route1_shift_gates.json`）里 Type-I 盲模型在旧横杆上违例 2.05–8.31×、Selberg 3.10–8.23×。因此 `fp_BV` **不能作为本缺口 λ 相消的引擎**。另外双重不匹配：
1. 模数：BV 要**素数模** `p ≤ √x`；本缺口归约后的模数是 `4uvd²`（d 到 √(max I) ~ n^{0.9}，模数可达 n² 量级），既非素数也超出 √x；
2. 对象：BV 控制的是 Λ/θ 的 AP 误差，不是 `μ(I(h))` 或 `λ(I(h))` 在二次值上的符号。

---

## 2. tk_FiniteQuadFibers / tk_RealPolyWeyl / "D4" 实读

### 2.1 tk_FiniteQuadFibers（`...\.arsenal_tmp\tk\tk_FiniteQuadFibers.lean`，1508 行，grep sorry=0）

它做的是**二次同余的精确根计数**，分三块：

1. **平方根计数（任意 n，CRT）**：`rootCard n a := #{x ∈ ZMod n : x² = a²}`（`:215-216`，注意右边是 `a²`）；`root_card_coprime_mul`（`:225-227`）对互素因子乘性；`root_card_odd_prime`（`:257-258`）：奇素数 p 上 `rootCard p a = if p ∣ a then 1 else 2`；`root_card_odd_squarefree`（`:362-363`）：奇平方自由 n 上 `rootCard n a = 2^{#{p ∣ n : p ∤ a}}`。
2. **p^k 上任意平方 D 的精确/一致计数**：`root_card_square_eq_zero`（`:534-535`）：`p^k ∣ a²` 时 `rootCard(p^k,a)=p^{k/2}`；`root_card_square_of_exact_valuation`（`:756-758`）：奇 p、`v_p(a)=j<k/2` 时恰 `2p^j` 个根；`card_zmod_squareRoots_le`（`:859-861`）：**任意 D ∈ ZMod(p^k)** 的 `x²=D` 根数 `≤ 2p^{k/2}`（含 2 幂情形由后续 `card_zmod_monic_quadratic_le` 以 `x(x+g)=1` 形式覆盖，`:907-910`）。
3. **结构性平方纤维能量**（`:109-208`）：`square_fiber_sum_by_signs` 把 `{y : y²=a²}` 上的求和按符号翻转展开；`square_pushforward_energy_le` 给平方纤维能量 `≤ 2^{card ι}·Σ w²`。

**对缺口的作用**：只提供 `|μ|` 展开 `Σ_{d²|I(h)} μ(d)` 所需的**根密度/根计数**（以及 2 进、非平方自由模数的处理素材）。**它不知道符号**：所有定理的结论都是基数或能量，没有一条对 `λ(I(h))` 或 μ 的符号加权和给出界。

### 2.2 tk_RealPolyWeyl（`...\.arsenal_tmp\tk\tk_RealPolyWeyl.lean`，168 行，grep sorry=0）

**精确陈述**（`weyl_sum_real_polynomial_bound`，`:159-166`）：设 `P ∈ ℝ[X]`，`deg P ≤ k`，`2 ≤ k`，`1 ≤ L`，整数区间 `Icc lo hi` 的基数 `≤ L`，`1 ≤ q`，`r` 与 `q` 互素，`|P.coeff k − r/q| ≤ 1/q²`，`1 ≤ T` 且 `∀ m ≤ L^{k-1}, τ(m) ≤ T`，则

```
‖Σ_{x ∈ Icc lo hi} e(P(x))‖^{2^{k-1}} ≤ weylRealBudget k L T q
```

其中（`:19-26`）

```
weylRealBudget k L T q
 = 2^{2^{k-1}} · k! · T^{k-2} · L^{2^{k-1}}
   · ( (k−1)/L + 2(1+log(k!·L^{k-1}))/q + 56·log(1+2q)/L
       + (2+28·log(1+2q))·q/(k!·L^k) )
```

**速率**：k=2 时指数为 2，`‖Σ‖² ≤ 8L²(1/L + 2(1+log 2L)/q + 56log(1+2q)/L + (2+28log(1+2q))q/(2L²))`。取最优 `q ~ L` 得 `|Σ| ≲ √(L log L)`（平方根级）；`q ~ √L` 得 `L^{3/4}·polylog`；`q=1` 时界已弱于平凡界。即：它是**货真价实的平方根级 Weyl**，但**只对 `e(P(x))` 相位**。

**"D4 实系数 Weyl 件"**：盘上**不存在**名为 D4 的 Lean 声明（全仓库 grep 只命中文件名 `TrajT1Hi_C_D4.lean` 之类与 `hlog_prod4` 误匹配；`ROUTE_VERDICT.md` 里的 "D4" 是路线图编号）。按功能对应，实系数 Weyl 件 = `tk_RealPolyWeyl` 本条，另有同型平行形式：
- `vv/fp_WeylInequality.lean:860-870` `norm_sum_stdExp_le_weylConst`：`|Σ_{j<N} e(P(j))| ≤ C_{d,ε} N^{1+ε}(1/q + 1/N + q/N^d)^{1/2^{d-1}}`；
- `vv/fp_WeylSumDifferencing.lean:116` `weyl_differencing_bound`、`:657` `exists_weyl_inequality`：同型（Weyl 差分 + 有理逼近）。
三者均为 0-sorry 文件本地清洁（grep），全部只作用于**多项式相位的指数和**。

**对缺口的作用**：可用来给 `I(h)` 模 `4uvd²` 的根类在区间上的均匀分布做误差项（Gauss 和/Weyl），**但吃不到 λ**。把 `λ(P(h))` 写成指数和需要 λ 的傅里叶展开；λ 的 Dirichlet 级数 `ζ(2s)/ζ(s)` 不提供任何可控短指数表示，这正是奇偶障碍本身。因此 Weyl 引擎在路线③中是**最不承重的一件**：它只能帮计数，不能帮符号。

---

## 3. 按 AMMO_GAP_CHECK §4 的正确换元组装

### 3.1 两个恒等式（先校准）

- **平方自由指示**：`|μ(m)| = Σ_{d²|m} μ(d)`（m=1, p, p² 逐验成立）。
- **λ 的正确展开**：`λ(m) = Σ_{d²|m} μ(m/d²) = Σ_{d|m, m/d 为平方} μ(d)`（AMMO §4 勘误；语料库已有 0-sorry 版本 `liouville_square_divisor_expansion`，`TwinPrimes/LiouvilleShiftTwoMoments.lean:472-475`，以及 `moebius_squareKernel_eq_liouville` `:464-465`）。
- 于是 **`μ(m) = λ(m)·|μ(m)|`**（非平方自由两边同为 0；平方自由时 `λ=μ`、`|μ|=1`）。

### 3.2 纤维内的精确形状

固定 `(u,v)`，纤维 `F = {h : 1 ≤ h ≤ H, v ∣ n−uh, h'=(n−uh)/v}`，指标

```
I(h) = uv + h·(n−uh)/v.
```

乘以 v 并配方：

```
v·I(h) = uv² + n h − u h²,
4u·v·I(h) = n² + 4u²v² − (2uh − n)².
```

故对任意 d：

```
d² ∣ I(h)  ⟺  (2uh − n)² ≡ Δ  (mod 4uv d²),    Δ := n² + 4u²v².
```

**这是路线③唯一真正对口的归约**：`d²|I(h)` 变成 `x² ≡ Δ (mod 4uvd²)`（`x = 2uh−n`），正好落在 `tk_FiniteQuadFibers` 的 `card_zmod_squareRoots_le` / `root_card_square_*` 的射程内（需工程扩展到合数模 `4uvd²`：2 进部分、v 部分、非首一/非互素首项；这是工程，不是新数学）。

### 3.3 组装链与实际卡点

```
S_uv := Σ_{h∈F} μ(I(h))
     = Σ_{h∈F} λ(I(h))·|μ(I(h))|
     = Σ_d μ(d) · T_d,        T_d := Σ_{h∈F, d²|I(h)} λ(I(h)).
```

- **计数件**：给定 d，`N_d := #{h∈F : d²|I(h)}` 可由 §3.2 的二次同余 + AP 条件精确数出（根类 × 区间长度），`tk_FiniteQuadFibers` 提供全部根计数素材。
- **符号件**：`T_d` 是 **λ 在二次值 `I(h)` 上、按二次同余类限制的和**。路线③的清单里**没有任何引擎处理它**：
  - `tk_FiniteQuadFibers`：无符号；
  - `tk_RealPolyWeyl`：只吃 `e(P(h))`；
  - `fp_BV`：Λ 的素模分布，Type-I，无 λ。
- **主项事实（关键否定证据）**：若把 λ 换成 1（即只做计数/Type-I），`Σ_d μ(d)N_d ≈ |F|·Σ_d μ(d)ρ(d²)/d² = c·|F|`，其中 `c>0`（平方自由密度方向；`Σ_{d²|m}μ(d)=|μ(m)|` 的均值是 `6/π²`）。**计数部分给出的是正密度主项，不是小量**。要压到预算内，必须由 `λ(I(h))` 的符号把这 `c|F|` 消掉。这是本缺口的全部困难，也正是三关矩阵"Type-I 盲/Selberg 违例"的结构原因。

**一句话**：路线③把问题**精确地**重写成了"λ 加权二次同余纤维和"，但随后没有任何引擎能估它。换元本身正确且（语料库）可复用；卡点在 λ。

---

## 4. 强横杆：缺 X_strong（现有机器组合 = 死）

设每 d 的理想 λ 相消为 `|T_d| ≤ √N_d`（随机模型/平方根级；`N_d ≈ |F|·ρ(d²)/d²`，`ρ(p²) ∈ {2,p}`，典型 `ρ(d²) ≈ 2^{ω(d)}`）。则

```
|S_uv| ≤ Σ_d √N_d ≈ √|F| · Σ_{d≤D} 2^{ω(d)/2}/d ≈ √|F| · C·(log D)^{√2},
D ≈ √(max I) ≈ n^{0.9}.
```

平方并对纤维求和（`Σ_uv |F| = |resonance| ≤ cardBound ≈ n·(log n)²/100`）：

```
fiberL2 ≤ (log n)^{2√2+O(1)} · |resonance| ≈ n·(log n)^{4.83}.
```

**即使 λ 部分按理想的"每 d 平方根"成立，路线③自己也还差 `(log n)^{2.83}`**（强横杆要 n·log²）。要补这层 polylog，必须利用 `μ(d)` 跨 d 的联合相消——而 `Σ_d μ(d)T_d` 经 `|μ|` 展开后正是原来的 `Σ_h μ(I(h))`，即缺口本体。**强横杆下路线③不构成归约，而是原地绕圈。**

再加两条独立否定：
1. **BV 无效**：`fp_BV` 是 Λ/素数模的 BV，Type-I 分布；三关 Type-I 盲模型违例（旧横杆 2.05–8.31×）。若只用 BV 型信息，无法区分 μ 与该模型，故不能推出缺口的界。
2. **Weyl 不对口**：Weyl 界的是 `e(P(h))`，λ(P(h)) 不是相位序列；把 λ 展成指数和需要 λ 的短傅里叶结构，而 λ 的 Dirichlet 级数 `ζ(2s)/ζ(s)` 无此结构（奇偶障碍）。

**强杆三态：缺 X_strong；按"三件套整机"口径 = 死。**
X_strong（精确）：每纤维 `|Σ_{h∈F} μ(I(h))| ≤ C·√|F|·(log n)^B`，**或**每 d `|T_d| ≤ C√N_d(log)^B` **加上**跨 d 联合消去（后者没有引擎）。常数注：尖锐求和给出 `ΣS² ≤ C²Σc = C²|resonance| ≤ C²·cardBound`，要 ≤ `n log² − cardBound` 只需 `C² ≤ nlog²/cardBound − 1`；该比值在 n≥1024 从 ~16.7 增至 ~100，故 C≈3 即够（详细常数簿记留给施工）。

---

## 5. 弱横杆重评（回应总控 2026-12-10 更新）

### 5.1 弱杆的完整装配（自检其充分性）

冻结题面：`∀ε>0 ∃N ∀n≥N (Even n → ‖F n‖ ≤ ε n)`。设 `|Σ μ| = |muSumUnweighted n|` 已由 platform 侧接到 `F`（本审计只看缺口侧）。由 `B12FiberL2` 的 0-sorry 结构：

```
fiberL2 = diag + off,        diag ≤ cardBound,
off = reflect + nc,          reflect ≥ 0, reflect ≤ cardBound（B12ReflectBudget.lean:543-545，0 sorry）
⇒ fiberL2 ≤ 2·cardBound + ncPart.
|Σμ|² ≤ M²·fiberL2（Cauchy–Schwarz，M² ≤ n^{1/5}）.
```

若 `ncPart ≤ C·n^{9/5}/log²(n+2)`（n ≥ N₀），则因 `2·cardBound = o(n^{9/5}/log²)`：

```
fiberL2 ≤ C'·n^{9/5}/log²  ⇒  |Σμ| ≤ √C'·n^{0.1}·n^{0.9}/log n = √C'·n/log n = o(n).
```

于是对任意 ε，取 N = max(N₀, 使 √C'/log n ≤ ε 的阈值)，冻结题面成立。**`ncPart = o(n^{9/5})` 甚至无速率版也够**（吸收进 N；无需 log²）。总控的"降 0.8 个指数"结论成立。

### 5.2 弱杆要求 λ 相消到什么强度（两种组合包络）

**(i) 尖锐包络（火花 B §1.3，本次已核验，见 §11.1）。** 记 `c_uv = |F_uv|`，`g = gcd(u,v)`，`H = n/M`。两方向 residue 计数给出

```
c_uv ≤ H·g/max(u,v) + 1 = H/max(a,b) + 1,   a = u/g, b = v/g；
且 g ∤ n ⇒ c_uv = 0（因 g | u,v 且 uh+vh'=n ⇒ g | n）。
```

于是

```
Σ_{u,v} c_uv² ≤ Σ_{g|n} Σ_{a,b≤M/g} (H/max(a,b)+1)²
  ≤ 2H²·τ(n)·(1+log M) + 4HM·τ(n) + ζ(2)M²
  = n^{9/5+o(1)}   （H² = n^{9/5+o(1)}，τ(n)=n^{o(1)}）
```

**(ii) 每 d 幂次相消 ⇒ 纤维幂次相消。** 设每 d 有 `|T_d| ≤ C·N_d^{1−δ'}·(log n)^B`（δ'>0，对 d 一致）。对与 `2Δ` 互素的平方自由 d 有 `ρ(d²)=2^{ω(d)}`；`p ∣ 2Δ` 的素数给局部因子 `(1+p^{−1+δ'})`，乘积 `≤ 2^{ω(Δ)} = n^{o(1)}`（`Δ ≤ n²+4n^{0.4}`）。故 `N_d ≈ |F|·2^{ω(d)}/d²`，于是

```
Σ_d N_d^{1−δ'} ≤ C_Δ·|F|^{1−δ'}·Σ_d 2^{ω(d)(1−δ')}/d^{2−2δ'}
             ≤ C''·|F|^{1−δ'}·n^{o(1)}   （δ'<1/2 时级数收敛）
⇒ S_uv² ≤ C'''·|F|^{2−2δ'}·n^{o(1)}·(log n)^{2B'}.
```

（这个 `n^{o(1)}` 对任意固定 δ'>0 都被后面的 `n^{−1.6δ'}` 吃掉，不影响结论。）

再对纤维求和（用 (i) 的尖锐形状）：

```
Σ_{u,v} c_uv^{2−2δ'} ≤ C_{δ'}·H^{2−2δ'}·M^{2δ'}·τ(n) + lower
                    = C_{δ'}·n^{9/5−1.6δ'}·τ(n) + lower.
```

要 `≤ n^{9/5}/log²`，只需 `τ(n) ≤ n^{1.6δ'}/(log n)^{O(1)}`。因 `τ(n)=n^{o(1)}`，**任意固定 δ'>0 都行**（对 n ≥ N₀(δ')）。例如 δ'=0.01。

**(iii) 对数级不够（关键）。** 若 `|T_d| ≤ N_d/(log n)^A`（现有语料库 λ 引擎的形态），则

```
ΣS² ≤ C'·(log n)^{−2A}·Σc² ≈ n^{9/5+o(1)}·(log n)^{−2A}.
```

要 `≤ n^{9/5}/log²` 需 `τ(n) ≤ (log n)^{2A−3}`。但沿高合数序列 `n_k = ∏_{j≤k} p_j`，`τ(n_k)=2^k` 而 `log n_k ≈ k log k`，故 `τ(n_k) ≈ exp((log 2+o(1))·log n_k/loglog n_k) ≫ (log n_k)^A` 对任意固定 A。**固定 A 的对数 saving 永远压不住 τ(n)**。若只压 τ(n) 个 `u=v=g` 例外纤维，所需 saving factor 约为 `1/(√τ(n)·log n)`，即 `exp(−(log2/2+o(1))·log n/loglog n)`；这比固定幂弱、比 polylog 强。任何固定幂 `n^{−δ}`（δ>0）当然够。

**(iv) 纯计数/Type-I 主项与对手。**
- 纯计数（|μ| 展开把 λ→1）给 `|S| ≈ c₀·c`（c₀=6/π² 方向正密度），`ΣS² ≈ n^{9/5+o(1)}`，比目标高 `τ(n)log³`——无任何相消。
- Type-I 盲模型（`typeI = (−1)^{Ω_{≤n^{0.2}}}`）：纤维和 ≈ `b·c`，`b ≈ 25/log²n`；`ΣS² ≈ 625·Σc²/log⁴ ≈ n^{9/5+o(1)}/log⁴`。与目标 `n^{9/5}/log²` 的比值 ≈ `625·τ(n)/log n`：对 τ(n) 小的 n 它通过，对高合数 n 违例。**所以弱杆下 Type-I 盲的排除是 τ(n)-依赖的，不再一刀切**（与总控第③条一致；同时修正本报告初稿按粗界推出的"n^{0.1}/log 违例"——那是错把 v′=1 纤维当成 c≈H，实际双侧 pinning 给 c≤H/max(a,b)）。
- `allplus`（|S|=c）：`ΣS²=Σc² ≈ n^{9/5+o(1)}`，比值 `τ(n)log³ ≥ log³ → ∞`，**始终被排除**。

### 5.3 两种基准对照（粗 n^{1.9} vs 尖锐 n^{9/5+o(1)}）

- 两个界**都真**，不矛盾：粗界 `Σc² ≤ 4n^{1.9}(1+0.1log n)²+2n^{1/5}` 不用可解性；尖锐界用 `g|n` 与双侧 pinning，是渐近更紧的包络（对任意 ε>0，`n^{9/5}τ(n) ≤ n^{9/5+ε}` 最终成立，故最终优于 `n^{1.9}`）。
- 但尖锐界**并非逐点更紧**：在 `τ(n) > n^{0.1}` 的中等 n（如 n=10^6，M=3，H=333333，τ=49 > n^{0.1}=3.98），粗界全套 `4n^{1.9}(1+0.1log n)²+2n^{1/5} ≈ 5.7×10^{12}`，尖锐包络全套 `2H²τ(1+log M)+4nτ+ζ(2)M² ≈ 2.3×10^{13}`，粗界反而小约 4×。所以有限 n 数值裁决若只测某几个 n，很可能"两者都成立"且看到粗界更小；这不是对尖锐界的否证。真正的问题是**渐近包络**与**能否压掉 τ(n)**。
- 对路线③的要求：一旦拿到每纤维幂次 saving `|S|≤c^{1−δ'}`（每 d 版 `|T_d|≤N_d^{1−δ'}`），用双侧 pinning 求和即得 `ΣS²≤C_{δ'}n^{9/5−1.6δ'}τ(n)`，故 **`δ'>0` 任意**即可——与"粗/尖锐平凡包络"的选择无关；两包络的差别只在无 saving 时的起点（`n^{1.9}` 对 `n^{9/5}τ(n)`）与 Type-I 对手的排除状态（见下）。**两种口径下，polylog saving 都不够**（因为 τ(n) 沿高合数 n 超过任意固定 log 幂）；都需要一个真正的（至少 `exp(−c·log n/loglog n)` 级、或固定幂）λ 相消输入。

**结论（修正）**：弱杆把"平方根"降成"任意正幂（δ>0；与粗/尖锐平凡包络的选择无关）"，并把 Type-I 盲模型的排除变为 τ(n)-依赖；但**没有**降成"对数级"。λ 的（超 polylog 的）符号相消仍是硬内核。

---

## 6. 缺件的精确陈述（新 sorry 靶）

### 6.1 弱杆最小充分件（推荐作为主靶）

**聚合形（最少假设，直接对缺口）**：

```lean
theorem ncPart_weak (n : ℕ) (hn : N₀ ≤ n) :
    ncPart n ≤ C * (n : ℝ) ^ (9/5 : ℝ) / (Real.log (n + 2)) ^ 2
-- 或定性版：∀ ε > 0, ∃ N, ∀ n ≥ N, ncPart n ≤ ε * (n : ℝ) ^ (9/5 : ℝ)
```

其中 `ncPart` 定义见 `B12ReflectBudget.lean:59-64`。弱杆下常数 C、阈值 N₀ 任意（最终吸收进 N）。

**纤维幂次形（可分解、可作为分析靶；强于聚合形）**：

```lean
theorem fiber_mu_sum_power_saving :
    ∃ (δ : ℝ) (C : ℝ) (B : ℝ) (N₀ : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ n ≥ N₀, ∀ u v : ℕ, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
        |muSumFiber n u v| ≤ C * ((uvFiber n u v).card : ℝ) ^ (1 - δ) *
          (Real.log (n + 2)) ^ B
```

（`muSumFiber` 见 `B12MuSum.lean:28`；`uvFiber` 见 `B12MuCross.lean:231-232`；`I(h)` 即 `resonanceIndex`，`B12MuCross.lean:20-21`。δ 的量词：任意正数即可（δ=0.01 足够）；粗/尖锐平凡包络的选择不改变此门槛，见 §5.3。）

### 6.2 路线③若要"自证"而需的 λ 引擎件（每 d 形式）

```lean
theorem fiber_lambda_square_fiber_power_saving :
    ∃ (δ : ℝ) (C : ℝ) (B : ℝ) (N₀ : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ n ≥ N₀, ∀ u v : ℕ, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      ∀ d : ℕ, 1 ≤ d →
        |∑ h ∈ (uvFiber n u v).filter (fun r => d^2 ∣ resonanceIndex r),
            (ArithmeticFunction.liouville (resonanceIndex r) : ℝ)|
          ≤ C * (((uvFiber n u v).filter (fun r => d^2 ∣ resonanceIndex r)).card : ℝ) ^ (1 - δ)
              * (Real.log (n + 2)) ^ B
```

（严格说还需 `|μ|` 的权重：`∑ λ(I(h))|μ(I(h))|` 或等价地 `∑_{d} μ(d)T_d`；上式是核心符号件。）

### 6.3 量词说明（正面回答总控）

- 冻结题面只需 `ncPart = o(n^{9/5})`；上述 §6.1 聚合形（带 log² 速率）充分。
- **不能**只假设"逐纤维 o(|F|)"：Σ 纤维不收敛；必须是**幂次** `N_d^{1−δ}`，`δ>0` 任意。polylog（固定 A 的 `(log)^{-A}`）不够，因压不住 `τ(n)`。
- `∃H₀` 门槛、常数 C、任意慢的 log 因子全部无害（吸收进最终 N）。
- **GRH 不可用**（总控已定）：本报告所列 λ 引擎中，`ChowlaTypicalLiouvilleCancellation` / `BinaryChowlaLiouville` / `LiouvilleRed3FactorDistribution` / `LiouvilleReflectedMoments` 均为 0-sorry 文件本地清洁、且**陈述里无 GRH**（已实读陈述；传递公理未复验）；相反，`binary_chowla_moebius_of_grh` 带 `DirichletGRH`，不可进链。**注意**：`LiouvilleReflectedMoments` 文件内部含显式 GRH 条件的中间引理（`d2_grouped_endpoint_connector (hGRH : GoldbachQuasiRh.q7f (1/2))`、`eventually_d2_reflected_rate (hGRH ...)`，`:34955,35011`），最终定理走的是 `tight_second_group` 路径；若将来引用，必须核对证明项是否绕开 GRH 分支。

---

## 7. 工程量估计与第一步施工计划

### 7.1 弱杆（推荐口径）

**(a) 若把 §6.1/§6.2 作为黑盒新 sorry**：
- 新文件（如 `B12FiberL2Weak.lean`），复用 `B12FiberL2` 的 0-sorry 分解、`B12ReflectBudget` 的 `reflectPart_le_cardBound_unax`、`muSum_abs_of_fiber_L2_10` 的 Cauchy–Schwarz 骨架；
- 需要补的纯工程：`cardBound = o(n^{9/5}/log²)`（`Mdiag n ≤ n^{0.1}` + rpow/log 估计）、`fiberL2 ≤ 2cardBound + ncPart`（逐项 `off = reflect+nc`，已有 0-sorry 拆分）、最终 `|Σμ| ≤ √C'·n/log n`；
- 估 **400–1000 行 Lean，1–2 周**（含 rpow 常数簿记；无新数学）。

**(b) 路线③若要自证计数半边（§3.2 的 `N_d`）**：
- 把 `tk_FiniteQuadFibers` 的根计数扩展到合数模 `4uvd²`：2 进部分（`card_zmod_monic_quadratic_le` 只覆盖 `x(x+g)=1` 形，需要一般 `x²=D` 的 2 进计数）、v 部分、非互素首项、CRT 合并、AP 条件（`h ≡ h₀ mod v/g`）与区间计数；
- 估 **1500–3000 行 Lean，1–2 月**；产出是根类计数 `N_d`（还含误差），**不含 λ**。
- 注意：这部分其实**不需要 Weyl**——确定同余类在区间内的整数计数是组合的；Weyl 只在需要"根类内均匀分布误差"时才用，且对 λ 无用。

**(c) λ 相消件（§6.2）**：研究级，无盘上引擎。外部最强件（OpenAI 007，`qq_inbox/handoffs/external_refs/openai_math_CONTENTS.md:166,175`）只给**仿射**二点 λλ 相关 `O(X/(log X)^c)`（对数级、非二次值）；语料库 λ 引擎是反射反角线/固定 `n²+1`/反射素数，全部对数级或 `ε/loglog` 级。**不建议把它当工程量项**，应作为"是否开新分析 sorry"的决策点。

### 7.2 强杆

计数半边 (b) + Weyl 均匀化 + 装配 ~**5000–8000 行**，且如 §4 所示即使全部成功仍差 `(log n)^{2.83}`。**不建议投入**。

### 7.3 第一步（建议本周内）

1. **冻结弱靶**：在新建文件里把 §6.1 聚合形（必要时加 §6.2 纤维幂次形）落成唯一命名 sorry，并写通 0-sorry 链到 `|Σμ| = o(n)`（§5.1）。这一步不依赖任何新数学，可立即做。
2. **落地尖锐组合界**（§11.1）：先补 `h'` 方向的 `uvFiber_card_le_residue` 镜像版，再做 gcd 重排与初等和；300–800 行、0-sorry 可期。它是弱杆的解析下界，也直接决定"粗 n^{1.9} vs 尖锐 n^{9/5+o(1)}"的裁决。
3. **数值核验 Type-I 盲模型与包络阶**：用现成 `core_enum` 骨架，(a) 测实际 `Σc²` 更贴近 `n^{1.9}` 还是 `n^{9/5}τ(n)`（即 τ(n) 因子是否真实出现）；(b) 把 `typeI` 序列（`(−1)^{Ω_{≤n^{0.2}}}`，见 `typ_scan.py:208`）代入纤维和，测 `fiberL2(typeI)` 是否 ≈ `625·Σc²/log⁴`。这决定 §5.2(iv)/§11.3 的定性判断。
4. **决策点**：是否把 §6.2 作为全链唯一新分析 sorry（并同时把 `fp_BV`/Weyl/二次计数从关键路径上撤下——它们不提供符号）。若采纳，路线③由"整机"降级为"计数素材 + 一个新的 λ 幂次相消 sorry"。
5. **不要**开工强杆装配。

---

## 8. 关键证据（文件:行号）

| 事实 | 证据 |
|---|---|
| 目标缺口原文 | `goldbach-work\lean\Conjectures\Goldbach\B12FiberL2.lean:847-850` |
| fiberL2Off / fiberL2 / muSumFiber 定义 | `B12FiberL2.lean:45-52`；`B12MuSum.lean:28,334`；`Mdiag` `B12Gate2.lean:40`；`resonance` `B12Gate2.lean:47-50`；`resonanceIndex` `B12MuCross.lean:20-21`；`uvFiber` `B12MuCross.lean:231-232` |
| 0-sorry 结构层 | `fiberL2_eq_diag_add_off` `B12FiberL2.lean:101`；`resonance_card_le_cardBound` `:646`；`reflectPart_le_cardBound_unax` `B12ReflectBudget.lean:543-545`；`fiberL2Off_eq_reflect_add_nc` `B12ReflectBudget.lean:78` |
| fp_BV：Λ/素数、素模、无条件、0-sorry | `...\.arsenal_tmp\vv\fp_BV.lean:40-46,57-59,722-727,828-834,953-961`；grep sorry=0 |
| tk_FiniteQuadFibers：根计数 0-sorry | `...\.arsenal_tmp\tk\tk_FiniteQuadFibers.lean:215-216,225-227,257-258,362-363,534-535,756-758,859-861,907-910` |
| tk_RealPolyWeyl：实系数 Weyl 精确陈述/速率 | `...\.arsenal_tmp\tk\tk_RealPolyWeyl.lean:19-26,159-166` |
| 平行 Weyl 件 | `vv\fp_WeylInequality.lean:860-870`；`vv\fp_WeylSumDifferencing.lean:116,657` |
| 无 "D4" 声明；D4 只是路线图编号 | 全仓库 grep；`ROUTE_VERDICT.md:41` |
| λ 的正确展开（0-sorry 语料库件） | `TwinPrimes\LiouvilleShiftTwoMoments.lean:464-465,472-475`（GitHub `CGandGameEngineLearner/goldbach-proofs@fb471cd6`，只读下载） |
| λ 反射反角线相消（0-sorry，对数级） | `Goldbach\ChowlaTypicalLiouvilleCancellation.lean:20357`；`BinaryChowlaLiouville.lean:209-218`（同上 commit） |
| n²+1 上 λ/μ 分布（0-sorry，d≤logX，X/loglog） | `QuadraticPrimes\LiouvilleRed3FactorDistribution.lean:20051` |
| 反射素数 X−p 上 λ/μ 分布（0-sorry 陈述，d≤logX） | `Goldbach\LiouvilleReflectedMoments.lean:35331`；内部 GRH 中间引理 `:34955,35011` |
| 外部最强 λ 结果：仿射二点 Chowla，对数级 | `qq_inbox\handoffs\external_refs\openai_math_CONTENTS.md:166,175` |
| 三关数据（旧横杆比值） | `research_local\b12\typ_prework\route1_shift_gates.json`；模型构造 `typ_scan.py:145-235`（`typeI` 在 `:208`，`selberg` 在 `:210`） |
| 弱杆装配所需 0-sorry Cauchy–Schwarz | `B12FiberL2.lean:870-872`（`muSum_abs_of_fiber_L2_10`），其中用到 `M² ≤ n^{1/5}` |
| 尖锐组合界（火花 B；本报告 §11.1 已核验） | `research_local\audit\sparks\SPARK_ENGINE_HUNT_20261210.md §1.3`（`g|n` 可解性 + 双侧 pinning，`Σc² ≤ n^{9/5+o(1)}`） |
| 粗组合界（火花 C；与本报告 §11.3 对照） | `research_local\audit\sparks\SPARK_BAR_RECHECK_20261210.md §0,§3`（`Σc² ≤ 4n^{19/10}(1+0.1log n)²+2n^{1/5}`） |
| 单侧纤维计数（0-sorry，尖锐界的已有半边） | `uvFiber_card_le_residue` `B12FiberL2.lean:162-163`（`card ≤ H/(v/gcd u v)+1`） |
| 重要上下文（见 §10） | `B12SecondaryVaughanMixed.lean:3652`（n^{255/256} 界）与 `:3862`（最终定理）；grep sorry=0、axiom=0 |

**门限/比值的标量核算**（python，未复跑大计算）：旧横杆各模型 `sumabs/budget`：
- n=4096：true 0.122，λ 0.375，Type-I 2.82，Selberg 3.10，allplus 11.1；
- n=16384：true 0.187，λ 0.548，Type-I 8.31，Selberg 8.23，allplus 32.6；
- n=65536：true 0.088，λ 0.272，Type-I 2.05，Selberg 5.15，allplus 20.6。
（与 `ROUTE_VERDICT.md` 的 2.05–8.31 / 3.10–8.23 / 0.27–0.55 一致。）

---

## 9. 三态结论表

| 口径 | 结论 | 缺件 | 现有引擎是否足够 |
|---|---|---|---|
| 原横杆 `≤ n·log² − cardBound`，n≥1024 | **缺 X_strong；整机口径 = 死** | 每纤维 μ 和平方根级；且每 d √ 经三角后仍缺 `(log)^{2.83}`，需跨 d 联合相消 | 否。BV 是 Λ/Type-I；Weyl 只吃 e(P)；二次计数只给正的 |μ| 密度 |
| 弱横杆 `ncPart ≤ C·n^{9/5}/log²`（或 `o(n^{9/5})`） | **缺 X_weak；三件套封闭组合=死** | 每纤维 μ 和幂次相消 `|F|^{1−δ}`，`δ>0` 任意（双侧 pinning 求和，与平凡包络选择无关）；每 d λ 版 `N_d^{1−δ}` 对 d 一致 | 否。语料库 λ 引擎全是**对数级**，压不住 `τ(n)`；固定 n²+1/反射件形状与模数范围不对 |
| 冻结题面 `∀ε∃N ‖F n‖ ≤ εn` | 若只问"缺口侧充分性"：弱杆足够（§5.1） | 同上 X_weak；但平台侧还需把 `|Σμ|=o(n)` 接回 F（本次未审） | — |

**总控问题的正面回答**：弱杆下路线③仍是 **缺 X**；缺的**不是**"定性 o(N) 的 λ 相消"，而是**任一 δ>0 的幂次 λ 相消**（量词：`∃δ>0 ∃C ∃B ∃N₀ ∀n≥N₀ ∀纤维 ∀d`，见 §6.2），且 polylog 级（固定 A）**不够**——必须压过 τ(n)。该门槛与"粗 n^{1.9}/尖锐 n^{9/5}τ(n)"平凡包络的选择无关（双侧 pinning 求和，§5.3）。`∃H₀`、常数、log 因子全部无害；GRH 绝对不可用。`fp_BV` 对此**零贡献**（Λ 的素模 BV，不含 λ 奇偶），这是必须向总控明示的结论。

---

## 10. 附：一条影响关键路径判断的上下文（超出本审问题，但重要）

盘上存在 `goldbach-work\lean\Conjectures\Goldbach\B12SecondaryVaughanMixed.lean`（3911 行，grep `sorry`=0、`axiom`=0、`native_decide`=0，imports Mathlib + 两个本地 Frontier 文件），其最终定理 `Conjectures.Goldbach.B12SecondaryVaughanMixed`（`:3862`）证明了一个与冻结题面**同型但系数窗体不同**的陈述：

- 它证明 `norm_F_le`（`:3652-3660`）：`‖F n‖ ≤ totalConstant · T^7 · logBudget n^7 · n^{255/256}`（n ≥ 65536），最终 `saving`（`:3848`）给出 `∀e>0 ∃N ∀n≥N ‖F n‖ ≤ e·n`；
- 其 `F` = `J(coeff L, coeff Λ) + J(coeff R, coeff L)`（`:3862` 尾部），而冻结的 `B12SecondaryVaughanBilateral.lean:37` 的 `F` = `J(coeff R, coeff R)`——**不是同一条**，Mixed 的证明不能直接搬运；
- 但它表明：同型双边 Vaughan 的圆法路线已有 **0-sorry（文件本地）完整实现**，强度 n^{255/256} 足以满足冻结题面的 ∀ε∃N。若冻结 Bilateral 只是系数窗变体，可能沿 Mixed 的证明骨架改造，而不必依赖 fiberL2/Chowla 缺口。**本次未编译、未复验传递依赖**，仅据陈述与 grep 报告；建议总控安排一次"Mixed → Bilateral 适配性"的专项核对。

（另一条同向证据：`vv\fp_ChowlaConjecture.lean` 与 `vv\fp_ChowlaSarnak.lean` 均为 **0 字节空文件**——harvest 中没有可直接调用的 Chowla 引擎。）

---

## 11. 总控补充基准重评（尖锐组合包络 n^{9/5+o(1)}）

本节回应总控 2026-12-10 晚补充：火花 B 的尖锐 `Σc² ≤ n^{1.8+o(1)}`、与火花 C 粗界 `n^{1.9}` 的矛盾、以及"路线③组件能否挤出 τ(n)log² 级节省"。

### 11.1 火花 B 尖锐界的核验（成立）与 Lean 落地

**陈述（精确化）**：令 `M = Mdiag n`，`H = n/M`，`c(u,v) = (uvFiber n u v).card`，`g = gcd(u,v)`。则
1. `c(u,v) ≤ H·g/max(u,v) + 1 = H/max(a,b)+1`（`a=u/g`, `b=v/g`）；
2. `g ∤ n ⇒ c(u,v) = 0`；
3. `Σ_{u,v} c(u,v)² ≤ 2H²·τ(n)·(1+log M) + 4HM·τ(n) + ζ(2)M² = n^{9/5+o(1)}`。

**推导核验**：
- (2)：`uh+vh'=n` 且 `g|u, g|v ⇒ g|n`。✓
- (1)：若 `g|n`，同余 `v | n−uh ⟺ (v/g) | (n/g−(u/g)h)`，`u/g` 模 `v/g` 可逆，解 `h` 为一个类 mod `v/g`，落 `[1,H]` 的个数 `≤ H/(v/g)+1 = Hg/v+1`。对称地，`h'` 满足 `u | n−vh'`，解为一个类 mod `u/g`，个数 `≤ Hg/u+1`。取 min 得 (1)。若 `g∤n`，`c=0 ≤ RHS`。✓
- (3)：以 `u=ga, v=gb`（`gcd(a,b)=1`，`a,b≤M/g`）重排，丢弃互素条件放大：
```
Σ_{u,v}c² ≤ Σ_{g|n,g≤M} Σ_{a,b≤M/g} (H/max(a,b)+1)²
           = Σ_{g|n} [ H²·Σ1/max² + 2H·Σ1/max + Σ1 ].
```
用 `Σ_{a,b≤K}1/max² ≤ 2(1+log K)`、`Σ1/max ≤ 2K`、`Σ1 = K²`（全部初等，`K=M/g`）：
```
≤ Σ_{g|n} [ 2H²(1+log M) + 4HM/g + M²/g² ]
≤ 2H²·τ(n)·(1+log M) + 4HM·τ(n) + ζ(2)M².
```
最后 `H² = (n/M)² ≤ 4n^{9/5}`（`M=⌊n^{1/10}⌋ ≥ n^{1/10}/2`）、`HM ≤ n`、`M² ≤ n^{1/5}`，得 `Σc² ≤ C·n^{9/5}·τ(n)·(1+log n)`。✓
**核验结论：推导成立。** 唯一要点：`g∤n ⇒ c=0` 必须用来把 g-求和限制到 `g|n`（否则 `Σ_{g≤M}` 会多出 `M ~ n^{0.1}` 因子，退化为粗界）。

**Lean 落地**：
- (1) 的第一方向已有 0-sorry 件：`uvFiber_card_le_residue`（`B12FiberL2.lean:162-163`）：`card ≤ (n/Mdiag n)/(v/gcd u v)+1`，即 `Hg/v+1`。第二方向（`h'` 版）有一个**省事技巧**：共振条件 `u·h+v·h'=n` 在换元 `(u,v,h,h') ↦ (v,u,h',h)` 下不变，故 `uvFiber n u v` 与该换元下的 `uvFiber n v u` 等势（`Finset.card_bij` 一条，约 50–150 行）；于是 `c(u,v) = c(v,u) ≤ H/(u/g)+1` 直接由同一条 0-sorry 引理对 `(v,u)` 使用得到。无需重写注入证明。
- gcd 重排（`u=ga, v=gb`，丢弃 `gcd(a,b)=1`）+ 三个初等和 + 除子界 `Σ_{g|n}1 ≤ τ(n)`、`Σ_{g|n}1/g ≤ τ(n)`、`Σ1/g² ≤ ζ(2)`：约 200–500 行 Finset/harmonic 操作；Mathlib 有 `harmonic_le_one_add_log`（`B12FiberL2` 的同型计数已用过）。
- **总估 300–800 行，1–2 周，纯 Mathlib、无新数学。** 建议与新 sorry 靶同步落地：它是弱杆的"可证下界"，也是数值裁决的解析对照。

### 11.2 若真实组合包络 = n^{9/5+o(1)}：路线③组件能否挤出 τ(n)log² 级节省？

目标 `n^{9/5}/log²`；尖锐包络 `E := Σc² ≤ C·n^{9/5}·τ(n)·log n`。所需**相对** saving 约
```
s_need ≈ (T/E)^{1/2} = 1/(τ(n)^{1/2}·log^{3/2} n)
```
（若只压 `τ(n)` 个 `u=v=g` 大纤维，`s_need ≈ 1/(τ(n)^{1/2}·log n)`）。逐件评估：

| 组件 | 能给的 saving | 对 τ(n)log² 缺口的贡献 |
|---|---|---|
| `fp_BV` | 无（Λ/素模 BV，对 μ(I(h)) 无接口；对象/模数/奇偶三重不匹配） | **0** |
| 二次同余计数 `tk_FiniteQuadFibers` | 精确根计数 + 正密度主项 `c₀·c` | **0**（相对 saving 0） |
| `tk_RealPolyWeyl` / Weyl 件 | 只界 `Σe(P(h))`，可改进根类区间误差 | **0**（对 μ/λ 符号无接口） |
| 纯 `|μ|` 展开（λ→1） | 无 | `ΣS²≈c₀²Σc²≈n^{9/5+o(1)}`，超目标 `τ(n)log³` |
| 假设每 d λ 对数 saving `(log n)^{-A}`（现有语料库形态） | `ΣS² ≲ n^{9/5}τ(n)/(log n)^{2A−1}` | 差 `τ(n)/(log n)^{2A−3}`；沿 `n_k=∏_{j≤k}p_j`，`τ(n_k)=2^k≈exp((log2+o(1))log n_k/loglog n_k)`，**任意固定 A 都不够** |
| 假设每 d λ 幂次 saving `N_d^{1−δ}`（任意 δ>0） | `ΣS² ≤ C·n^{9/5−1.6δ}·τ(n)·n^{o(1)}·polylog` | **够**（对 n≥N₀(δ)） |
| 更弱的例外纤维 saving | 只需 `u=v=g` 的 τ(n) 个纤维上 saving ≈ `1/(√τ(n)log n)` = `exp(−(log2/2+o(1))log n/loglog n)` | **够**；仍严格强于任何 polylog |

**答（带数）**：路线③三件套自身**挤不出** τ(n)log² 级节省——它们全是计数/相位件，没有任何一件对 μ/λ 符号给出界。所需的 `s_need ≈ 1/(τ(n)^{1/2}log^{3/2}n)` 必须来自一个**比 polylog 强**的 λ 相消输入（固定幂 `n^{−δ}` 任意 δ>0，或 `exp(−c·log n/loglog n)`, `c>log2/2`）。在该输入到位后，尖锐包络下任意小正幂即可闭合弱杆；缺该输入时，即便把计数件做到极致，聚合仍是 `n^{9/5+o(1)}`，超目标 `τ(n)log³`。

### 11.3 两个基准都评（不被矛盾卡住）

| 基准 | 可证包络（无 saving） | 与目标 `n^{9/5}/log²` 的差 | 一旦有每纤维幂次 saving |
|---|---|---|---|
| 粗（火花 C） | `Σc² ≤ 4n^{1.9}(1+0.1log n)²+2n^{1/5}` | `n^{0.1}·log²` | `Σc^{2−2δ} ≤ C_δ n^{9/5−1.6δ}`（`p<2` 用单侧界即同指数），故 **δ>0 任意** |
| 尖锐（火花 B，本审计已核验成立） | `Σc² ≤ C·n^{9/5}·τ(n)·log n` | `τ(n)·log³` | 同上：`δ>0` 任意（`τ(n)` 被 `n^{−1.6δ}` 吃掉） |

- 两界**都真**，不矛盾：粗界不用可解性；尖锐界用 `g|n` + 双侧 pinning，渐近更紧（∀ε>0，`n^{9/5}τ(n) ≤ n^{9/5+ε}` 最终成立，故最终优于 `n^{1.9}`）。
- 尖锐界**并非逐点更紧**：在 `τ(n) > n^{0.1}` 的中等 n（如 n=10^6，M=3，H=333333，τ=49 > n^{0.1}=3.98），粗界全套 ≈`5.7×10^{12}`，尖锐包络全套 ≈`2.3×10^{13}`，粗界更小约 4×。**数值裁决的预期**：在 10^6 量级，若测到的实际 `Σc²` 与两界都合，粗界很可能更小；这同时"证实"两者，不构成尖锐界的否证。真正该裁决的是：(a) 实际 `Σc²` 是否呈现 `τ(n)` 因子（即尖锐包络的阶）；(b) typeI 模型的纤维能量是否真为 `≈625·Σc²/log⁴`。
- **对路线③的结论不改**：两种基准下都缺同一个东西——一个**超 polylog** 的 λ 符号相消；两包络的差别只在无 saving 时的起点与 Type-I 对手状态，**不在所需 saving 的幂指数**（都是任意 δ>0；差别只在常数 `C_δ~1/(2δ)` 与 N₀）。`fp_BV` 在两种基准下贡献均为零。

### 11.4 修正后的推荐主靶（与 §6 一致）

- 纤维幂次靶：`∃δ>0 ∃C ∃B ∃N₀ ∀n≥N₀ ∀u,v: |Σ_{h∈F}μ(I(h))| ≤ C|F|^{1−δ}(log n)^B`（δ>0 任意；粗/尖锐包络选择不影响，见 §5.3）。
- 聚合充分形：`ncPart = o(n^{9/5})` 或 `ncPart ≤ C n^{9/5}/log²`。
- 新增可证工程件：§11.1 的尖锐组合界（300–800 行，0-sorry 可期），与弱靶同步落地。

