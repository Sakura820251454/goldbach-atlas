# SPARK_BAR_RECHECK · 缺口强度复审（把横杆降到最低）

日期：2026-12-10 · 任务：`L-goldbach-b12-secondary-vaughan-bilateral` 的 `fiberL2_offdiag_gap`
强度复审 · 只读 Lean，未改任何 Lean 文件；数值只解析既有 JSON（`core_enum_results_all.json`、
`route1_shift_gates.json`），未重跑大扫描。

**一句话结论**：冻结题面只要 `o(n)`，不需要任何显式指数。按当前 `Mdiag=n^{1/10}` 的
fiberL2 链反推，缺口的**精确最弱形态是 `fiberL2Off = o(n^{9/5})`（等价 `ncPart = o(n^{9/5})`）**，
例如 `ncPart n ≤ n^{7/4}log²(n+2)`；现有陈述 `n·log² − cardBound` 相对阈值形最弱
（`n^{9/5}/log²`）强 `n^{4/5}/log⁴`。
不依赖相消的可证界是 `|fiberL2Off| ≤ Σ card² ≤ 4n^{19/10}(1+0.1log n)² + 2n^{1/5}`
（指数 1.9，log²），所以**降杆把所需相消从 n^{0.9} 降到 n^{0.1}log⁴，但尚未进入可证范围**；
且这只在 `M=n^{1/10}` 的小盒模型成立。若缺口必须覆盖冻结链的长原子（`M≈bigStep=n^{127/256}`），
最弱指数变成 `129/128≈1.0078`，现有 `n^{1.0}` 已经几乎是最弱形态，**没有实质降杆空间**。

---

## 0. 交卷四件套（先行）

| 项 | 结果 |
|---|---|
| **最弱充分形态** | `M=n^{1/10}` 模型：`fiberL2Off n ≤ (n:ℝ)^{7/4}·log²(n+2)`（充分；精确边界 `o(n^{9/5})`，即任意指数 `<9/5`）。更干净的形式只压 `ncPart`：`ncPart n ≤ n^{7/4}log²`，因 `diag+reflect ≤ 2cardBound = O(n log² n)` 已被 0-sorry 证明、对 `o(n)` 无害。 |
| **反推表核心数字** | `‖F‖≤εn` → `|Σμ|=o(n)` → CS `|Σ|²≤M²·fiberL2`，`M²≤n^{1/5}` → `fiberL2=o(n^{9/5})` → `nc=o(n^{9/5})`。当前 `n^1.0`；最弱 `n^1.8`；可证 `n^1.9`（均乘 log²）。所需相消：当前 `n^0.9`，最弱 `n^0.1`，改善 `n^0.8`。 |
| **降杆后是否进入可证范围** | **否**。可证界 `n^{1.9}log²` 仍高出 `n^0.1log⁴`。但降杆后目标在渐近上不再排除 Type-I 盲模型（若其能量为 `O(n·polylog)`，则最终低于 `n^{9/5}/log²`；n=16384 处仍被阈值形违反 35×，但会被固定 `7/4·log²` 形放过），所以 Type-I/大筛路线**不再被对手测试先验排除**；全 +1 的能量 `~n^{1.9}` 渐近上仍违反任何指数 `<1.8` 的目标（可达 n 上因常数/log 可能要更大 n 才显现）。若真实盒子是 `bigStep`，连这点降杆也没有，固有缺口仍是 `n^{0.488~0.496}`。 |
| **最值得试的变体 + 第一步** | 变体：**nc-only + 固定指数 7/4（或 179/100）的松弛缺口**，并把 `fiberL2Off` 的预算减 `cardBound` 去掉（对角/反射已各自无害）。第一步（纯 Lean，半天内）：在 `B12ReflectBudget` 落 `ncPart_gap_weak : ncPart n ≤ n^{7/4}log²` 单条 sorry，0-sorry 化 `ncPart → fiberL2Off → fiberL2 → |Σμ| ≤ n^{39/40}log` 装配；同时把可证第二矩 `Σ card²` 形式化，锁死 `n^{0.1}log⁴` 差距。并行第一步（研究）：确认冻结链真正需要的 M（桥接未形式化，见 §1.3），若必须 `bigStep` 则放弃降杆、回到 `n^{0.488}` 长块。 |

---

## 1. 实读链与前提校准

### 1.1 冻结题面（唯一判据）

`D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12SecondaryVaughanBilateral.lean:38-39`：

```lean
∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
  ‖F n‖ ≤ e * (n : ℝ)
```

**没有显式指数，只要求 `o(n)`**。这一点是本次复审的全部杠杆：任何 `B(n)/n → 0` 的界都够，
包括 `n^{1−δ}`（任意 δ>0）、`n/log n`、`n^{9/5}/log²` 等。

### 1.2 当前 Lean 的关键路径 vs fiberL2 链（两套东西）

**冻结定理的当前形式化关键路径**（局部树实读）：

- `B12BilateralReduction.lean:23-38,55-102,123-146`：`F_bilat = G − F_mixed`；
  `F_mixed = o(n)` 由 `B12SecondaryVaughanMixed` 证；剩余 `G = J(band Λ)(band Λ)`。
- `B12BilateralShortStep.lean:418-420`：`G = shortLeftFull + fullShortRight − shortShortPair + longLongPair`；
  三个短块按 `B12TwoWaves`/`cost_sum_le` 路线的目标是 `≤ 4T log³·n^{127/128}`（`B12SecondaryVaughanMixed.lean:3418-3425`；局部树里这仍是 `G_o_of_fourBlocks` 的假设 h1–h3），
  `longLongPair` 是剩余缺口（`B12BilateralShortStep.lean:246-264`：粗预算 `n^{381/256}=n^{1.488}`，
  缺口 `n^{0.488}`）。
- `B12LongLaAudit.lean:20-24,38-56`：t-积分 Parseval 对角 `≲n^{3/2}`，差 `o(n)` 一条 `n^{1/2}`；
  共振窗测度 `n^{−1/128}`。

**fiberL2 链**（本次复审对象）：

- `B12Gate2.lean:40-50`：`Mdiag n = ⌊n^{1/10}⌋`；`resonance`：`u,v≤Mdiag`、`h,h'≤n/Mdiag`、`u·h+v·h'=n`。
- `B12FiberL2.lean:45-52`：`fiberL2Diag = Σ μ²`，`fiberL2Off = Σ_{r≠r' 同纤维} μμ`；
  `fiberL2 = diag + off`（`:101-141`，0 sorry）。
- `B12FiberL2.lean:155-156`：`cardBound n = n(1+log Mdiag n)² + Mdiag n²`。
- `B12FiberL2.lean:649-827`：`|resonance| ≤ cardBound`（0 sorry）。
- `B12FiberL2.lean:847-850`：**文件内唯一 sorry** `fiberL2_offdiag_gap`：
  `fiberL2Off n ≤ n·log²(n+2) − cardBound n`（n≥1024）。
- `B12FiberL2.lean:856-865`：`fiberL2 ≤ n·log²(n+2)`（由 diag≤cardBound + 缺口）。
- `B12FiberL2.lean:870-981`：CS 装配 `fiberL2 ≤ n^{1.0}log² ⇒ |Σμ| ≤ n^{0.6}log`（`M²≤n^{1/5}`）。
- `B12ReflectBudget.lean:50-64,78-174`：`fiberL2Off = reflectPart + ncPart`（0 sorry）；
  `reflectPart ≤ |resonance| ≤ cardBound`（`:384-501,543-545`，0 sorry）。
- `B12MuCross.lean:485-489`：`delta_budget : ∃δ≤0.08, 6/5+δ<3/2`；
  `B12MuCross.lean:522-554`：`mu_linear_bound`（④）与条件装配。
- `COORD_exec_order_20261208.md:446-472`（重预算 0.45·log² 双形）、
  `:538-544`（Vaughan L¹ 判死，ratio 1.14）、`:605-645`（fiberL2 数值/对手）、
  `:711-721`（缺口登记）、`:737-793`（路线裁决）。

### 1.3 前提校准（必须写明的桥接缺口）

1. **fiberL2 链与冻结 F 的桥在局部 Lean 树中不存在**。冻结关键路径用的是 `band`/`wave` 对象，
   fiberL2 链用的是 `resonance`/`uvFiber` 模型；两者之间没有“`longLongPair` 或 `F` 由
   `muSumUnweighted` 控制”的已证引理。因此下文的“最弱充分”是**相对接口**
   `下游消费 |Σμ| = o(n)`（或 `fiberL2 = o(n^{2−2m})`）而言的；若平台侧已有该桥，则直接适用；
   若没有，第一步应先补桥（见 §6）。
2. **盒子 M 的错位（以及 h 上限的错位）**：fiberL2 链写死 `Mdiag=n^{1/10}` 且
   `h,h'≤n/Mdiag`；冻结链的四块分解阈值是
   `bigStep=Ucut·⌊n^{111/256}⌋=n^{127/256}≈n^{0.496}`（`FrontierType2B2B3ShortStep.lean:23-35`）。
   短块步骤 `step≤bigStep`，长块 `step>bigStep`；fiberL2 的小盒只覆盖 `step≤n^{0.1}` 的一小片。
   更隐蔽的是：波展开的自然内变量范围是 `h≤n/step`，对 `step<M` 比 Lean 的 `h≤n/M` **更大**，
   所以 Lean `resonance` 是两个维度上都偏小的子盒。若缺口要服务长块/冻结链，M 必须抬到
   `bigStep`，且 h 上限要按 `n/u` 逐块处理（`COORD:302-306` 已登记 M 间隙）。
   这一步之差把最弱指数从 `9/5=1.8` 改成 `129/128≈1.008`，是本次复审最重要的分叉。
3. **数值尺度提醒**：`Mdiag=⌊n^{1/10}⌋` 在 `n≤10^6` 实际只有 2–3；`cardBound/n=(1+log M)²`
   在 `n=16384` 为 `2.87`（即 `cardBound=46973`），不是渐近的 `0.01log²n`。所有渐近表要按
   精确公式复核，不能只看指数。
4. **其他文件仍有旧线 sorry**（不在 `B12FiberL2` 文件内，也未在本次复审的冻结关键路径上）：
   `B12MuSum.hfib_analytic_gap`、`B12MuCross.mu_linear_bound`、`B12Gate2.variance_cross_term_le`、
   `B12HfibVaughan.fiberOffDiag_abs_le`。它们与 `fiberL2_offdiag_gap` 是同一族缺口的不同表述
   （点态/线性和/2 点相关），已被 L² 链取代或降为备胎；但“全案唯一 sorry”只在
   `B12FiberL2.lean` 文件口径下成立，不应误读为整个工作树只有一条 sorry。

---

## 2. 预算反推表（从 `‖F‖≤εn` 逐层往松推）

### 2.1 逐层反推（当前 `M=Mdiag n`，`M²≤n^{1/5}`）

| 层 | 现有事实/陈述 | 反推允许的最弱需求 | 余量/备注 |
|---|---|---|---|
| 0 冻结题面 | `‖F n‖ ≤ εn` eventually | 中间量只需 `= o(n)`；可用 `n^{1−δ}`、`n/log n`、`n^{9/5}/log²` | 无显式指数 |
| 1 下游接口（假设） | 下游把 `|Σμ|`（或加权版）接到 `F` | `|Σμ| = o(n)`；若有固定指数接口，则 `|Σμ| ≤ n^{1−δ}log^C`，δ>0 任意 | 桥未形式化，见 §1.3 |
| 2 CS 装配（已 0 sorry） | `|Σμ|² ≤ M²·fiberL2`，`M²≤n^{1/5}` | `fiberL2 = o(n^{9/5})`；等价的充分形：`fiberL2 ≤ n^{9/5}/log²` 或 `≤ n^{7/4}log²` | `muSum_abs_of_fiber_L2_10`，`B12FiberL2:899-949` |
| 3 对角 | `diag ≤ |resonance| ≤ cardBound = n(1+log M)²+M²`（0 sorry） | 对角无需处理：`M²·cardBound ≤ n^{6/5}log²`，开方 `n^{3/5}log = o(n)` | 对角不是瓶颈；`−cardBound` 减法可整体去掉 |
| 4 反射（对合） | `reflectPart ≤ |resonance| ≤ cardBound`（0 sorry） | 同上，`o(n)` 无害 | `B12ReflectBudget:543-545` |
| 5 硬核 nc | `fiberL2Off = reflect + nc` | **`ncPart = o(n^{9/5})`**（CS 路线内充要：diag+reflect=O(n log²)=o(n^{9/5})） | 反映射/对合只能拿掉 `reflect`，拿不掉 `nc` |
| 6 现有缺口 | `fiberL2Off ≤ n·log² − cardBound` | 等价强度约为 `nc ≤ n·log² − 2cardBound` | 指数 1.0；相对阈值形最弱（`n^{9/5}/log²`）强 `n^{0.8}/log⁴` |
| 7 可证（无相消） | `|fiberL2Off| ≤ Σ card² ≤ 2(n²/M)(1+log M)²+2M²` | 指数 1.9（`M=n^{1/10}`） | 需新引理（gcd²≤v·gcd），证明只差计数 |
| 8 差距 | 可证 1.9 vs 最弱 1.8 | **需真实相消 `n^{0.1}log⁴`** | 当前缺口需 `n^{0.9}`；降杆省 `n^{0.8}` |

### 2.2 精确边界（当前盒 `M=n^{1/10}`）

- CS：`(#fibers)=M²≤n^{1/5}`。若要求 `|Σμ| ≤ n^{1−δ}`，则
  `fiberL2 ≤ n^{2−2δ}/M²`；用 `M²≤n^{1/5}`，**充分条件为 `fiberL2 ≤ n^{9/5−2δ}`**。
  - `δ=0.4`（当前 `|Σ|≤n^{0.6}`）↔ `fiberL2≤n^1`；
  - `δ=0.1`（`|Σ|≤n^{0.9}`）↔ `fiberL2≤n^{8/5}`；
  - `δ=0.05`（`|Σ|≤n^{0.95}`）↔ `fiberL2≤n^{17/10}`；
  - `δ→0`（`|Σ|≤n^{1−o(1)}`）↔ **`fiberL2 = o(n^{9/5})`**。
- 形式 `fiberL2Off ≤ n^{1−δ}log^c`（不扣 cardBound）：
  - 充分 ⇔ `1−δ < 9/5`（严格，或 `=9/5` 时带 log 分母）；即 **δ > −4/5**。
  - δ≥0（任何正 saving）均够；δ 最大可放到 `−4/5`（开区间），即指数最大 `9/5=1.8`，不取等号。
  - **对数幂 c 任意固定**；最终 `|Σ|` 只带 `log^{c/2}`，被 `n^{ε}` 吃掉。等号 `9/5` 时需 `c<0`（log 分母）。
- `E_off_nc ≤ n^{1.2}`：充分 ⇔ `1.2 < 9/5`，**成立且远强于所需**。数值上
  `max_{n≥1024} |nc|/n^{1.2}=0.535`（`core_enum`，n=16384 尖峰），真指数拟合 `|nc|~n^{0.88}`。
  但 `n^{1.2}` 要求 `n^{0.7}` 相消（相对可证 1.9），并非更易；**最弱是 `γ<9/5`，不是 1.2**。
- 对数幂：`n^{7/4}log²` 的最终 `|Σ|` 指数 `1/10+7/8=39/40=0.975`；
  `n^{9/5}/log²` 的最终 `|Σ|` 为 `n/log`（另加对角 `n^{3/5}log`，两者都 `o(n)`）。

### 2.3 点态（hfib）链的对照

- 每纤维 `|S_uv| ≤ n^α log^c` ⇒ `|Σ| ≤ M²n^α log^c = n^{1/5+α}log^c`；
  `o(n)` ⇔ **`α < 4/5=0.8`**。当前 `α=0.45`；可放松到 `0.8`（省 `n^{0.35}`）。
- 0.50 预案：`M²·n^{0.50}=n^{0.70} < n`，**在 `o(n)` 目标下不断裂**；原“断裂”
  (`n^{0.70}>n^{0.65}`) 只是对自设 `0.65` kill 线而言。但 0.50 点态数值 2/61 违例，**陈述为假**，
  且若 `M=bigStep`，`M²n^{0.50}=n^{0.992+0.5}=n^{1.492}>n`，仍然断裂。点态链对长盒整体不可用。

### 2.4 一般盒 `M=n^m` 的精确表

由 `(#fibers)=M²=n^{2m}`、纤维长 `≤n/M=n^{1−m}`、`card ≤ (n/M)g/v+1`，
无相消第二矩 `E_triv ≤ 2n^{2−m}(1+m log n)²+2n^{2m}`（`m≤1/2` 时首项主导）。
（若按二进块 `[U,2U]` 计，`m=log_n U`、`#fibers≍U²`、纤维长 `n/U`，指数 `2−m` 不变；
全局盒 `[1,M]` 的差别只在常数与 log 幂，不影响表中指数。）

| m | M | 最弱 fiberL2 指数 `2−2m` | 可证指数 `2−m` | 差 `n^m` | 当前 `n^1.0` 是否够 | 点态 `α_max=1−2m` |
|---|---|---|---|---|---|---|
| 0.10 | `n^{1/10}` | **9/5 = 1.8** | 19/10 = 1.9 | `n^{0.1}` | 够（强 `n^{0.8}`） | 0.80 |
| 0.20 | `n^{1/5}` | 8/5 = 1.6 | 9/5 = 1.8 | `n^{0.2}` | 够（强 `n^{0.6}`） | 0.60 |
| 0.25 | `n^{1/4}` | 3/2 = 1.5 | 7/4 = 1.75 | `n^{0.25}` | 够（强 `n^{0.5}`） | 0.50 |
| 1/3 | `n^{1/3}` | **4/3 ≈ 1.333** | 5/3 ≈ 1.667 | `n^{1/3}` | 够（强 `n^{1/3}`） | 1/3 |
| 0.40 | `n^{2/5}` | 6/5 = 1.2 | 8/5 = 1.6 | `n^{0.4}` | 够（强 `n^{0.2}`） | 0.20 |
| 127/256 | `bigStep` | **129/128 ≈ 1.0078** | 385/256 ≈ 1.5039 | `n^{127/256}≈n^{0.496}` | 几乎恰好（强 `n^{1/128}`） | 1/128 ≈0.0078 |
| 1/2 | `n^{1/2}` | 1.0 | 3/2 | `n^{0.5}` | 边界；需 log 分母 | 0 |
| 0.60 | `n^{3/5}` | 0.8 | 1.2 | `n^{0.4}` | **不够** | 负 |

**读法**：`n^1.0` 这条横杆是为 `m≈1/2`（长原子阈值）设计的；`m` 每降 0.1，
最弱指数升 0.2，可证指数升 0.1，缺口 `n^m` 同步下降。降杆的极限收益取决于
**能证明到的最小盒子 M**，而不是指数写法本身。

---

## 3. 对照不依赖相消的可证界

### 3.1 一阶（L¹/计数）——已 0-sorry

`muSumUnweighted` 的绝对值和：

```
|Σ_{r∈resonance} μ(ι r)| ≤ |resonance| ≤ cardBound = n(1+log M)² + M².
```

Lean：`B12MuSum.muSum_abs_le_card` + `B12FiberL2.resonance_card_le_cardBound`。
量级 `n·polylog`（`M=n^{0.1}` 时 `≈n(1+0.1log n)²`），**不是 `o(n)`**，一阶路线本身不够。

### 3.2 二阶（能量）——可证但需补一条计数引理

```
|fiberL2Off| ≤ Σ_{u,v≤M} card(uvFiber)²
             ≤ 2(n/M)² · M · (1+log M)² + 2M²
             = 2 n^{2−m}(1+m log n)² + 2n^{2m}.
```

证明骨架（全部现成工具可套）：
`card ≤ (n/M)·g/v + 1`（`uvFiber_card_le_residue`）→
`g² ≤ v·g` → `Σ_u g(u,v) ≤ M·τ(v)`（`sum_gcd_le_mul_tau`）→
`Σ_v τ(v)/v ≤ (1+log M)²`（`tau_sum_le`）。
**这是当前工具箱能给到的最强无相消界**：`M=n^{1/10}` 时指数 `1.9`（带 `log²`）；
`M=bigStep` 时指数 `1.5039`；`M=n^{1/3}` 时 `1.667`。
（口径：按 Lean `resonance` 的 `h,h'≤n/M` 盒。自然长步纤维的 `h≤n/u`，按二进块 `u∈[U,2U]`
把上式 `M` 换成块尺度 `U`，指数规律 `2−log_n U` 不变。）

### 3.3 其余“无相消”口径

- **CS 直接开方**：`|Σ| ≤ M√(E_triv) = √2 n^{1+m/2}log`；`m=0.1` 为 `n^{1.05}log`，
  `m=0.496` 为 `n^{1.248}log`，**均 > n**，无 saving。
- **随机/Parseval 水平**：`E ≈ diag = O(n log² n)`；实测 `fiberL2/(n log²) ≤ 0.047`
  （n=16384 峰值；n≥10^5 段 0.0002–0.0073，`COORD:608`），且 `ΣS²/R` 常落 0.4–0.6。
  真值远低于任何可证计数界；**证明 `E=O(n polylog)` 恰是 2 点 Chowla 型输入**。
- **L¹ 移位路线**（route1 gates，`route1_shift_gates.json`）：
  真 μ `Σ|C_s|/budget = 0.09/0.19/0.088`（n=4096/16384/65536，5–11× 余量）；
  λ 0.27–0.55 通过；**Type-I 盲 2.05–8.31、u_ν 3.10–8.23、all-plus 11–33 全部违例**；
  P* 粗 μ 0.04–0.07 通过。⇒ 当前 `n·log²` 目标不是 Type-I/筛法可证。
- **Vaughan 四项 L¹**：n=16384 纤维 `s4≈8362`，既 > `n^{0.45}log²≈7420`（ratio 1.13），
  也 > 平凡 card `H=8192`。**L¹ 展开比平凡 `|S|≤card` 还差**，对点态和能量都无增益。
- **冻结 longLong 的 t-Parseval**：对角 `≲n^{3/2}`，差 `o(n)` 一条 `n^{1/2}`
  （`B12LongLaAudit:20-24`）；共振窗测度 `n^{−1/128}`。这正是长块固有缺口的来源。
- **对手三关**（`COORD:625-631`，n=16384，`fiberL2/(n log²)`）：
  真 μ 0.047；全 +1 65.2；λ 0.024；Type-I 盲 9.40；u_ν 16.47；nu_rough 0.00002。
  ⇒ 当前目标必须用 μ 的大素数奇偶/符号相消；**但注意，松弛到 `n^{9/5}/log²` 后，
  Type-I 盲的 `9.40 n log²` 在大 n 会低于 `n^{9/5}/log²`，它不再被排除**——
  这是“降杆可能进入新可证域”的唯一正面信号；全 +1 的 `~n^{1.9}` 仍会被排除。

---

## 4. 替代拆分复核（M 分配 / 对合 / nc / 0.50 / 未试分配）

### 4.1 `M=n^{1/10}` 预算分配

- 现状：`#fibers=M²≤n^{1/5}`；`cardBound=n(1+log M)²+M²`；`fiberL2≤n log²` 时
  `|Σ|≤n^{0.6}log`。对角/反射各只贡献 `n^{0.6}log` 级，**不是瓶颈**；
  瓶径是 `nc` 的 `n^1` 目标。
- 若保留 `M=n^{1/10}`，可把 `nc` 横杆放到 `n^{7/4}log²`（`|Σ|≤n^{0.975}log`）
  或极值 `n^{179/100}log²`（`|Σ|≤n^{0.995}log`）。这是**点态更松、渐近更松**的合法陈述。

### 4.2 对合配对（reflect/nc 拆分）

- `reflectPart`（同指标、不同 h，来自对合 `h↦n/u−h`）非负，且
  `reflectPart ≤ |resonance| ≤ cardBound`（0 sorry）。⇒ 对合半壁永久无害，可直接算进
  “对角级”预算；**真缺口只剩 `ncPart`**。
- 对合不能再消 `nc`：`nc` 是不同指标对，对合把同指标对配成 `2μ²`，对异指标对无配对结构。
  数值上 `E_off_pair`（=2N_reflect）远小于 `|E_off_nc|`（n=16384：3954 vs 61092;
  n=720720：118314 vs 501360），故拿掉 reflect 只是拿掉小头。

### 4.3 把 nc 挪进对角 / 吸收进更大 M

- **合并纤维 = 粗化**：把两个纤维并成一块，能量从 `S1²+S2²` 变 `(S1+S2)²`，多出 `2S1S2`；
  若 `S1S2<0` 看似有利，但无法逐对保证，且最坏情形（全 +1）能量变大。粗化只会恶化
  `Σ card²` 型可证界，不能把 `nc` 变成“对角”。
- **增大 M**：`#fibers` 与 `cardBound` 同时变大，最弱指数 `2−2m` 下降、可证指数 `2−m` 下降、
  缺口 `n^m` **线性变差**。若 M 从 `n^{0.1}` 抬到 `n^{0.496}`，缺口从 `n^{0.1}` 抬到 `n^{0.496}`。
  ⇒ 增大 M 只应由“必须覆盖的步骤上界”驱动，不能作为降杆手段。
- **减小 M / 分块**：把 `[1,M_max]` 按二进块拆开，每块用自身 `U_j` 的 `m_j`。总误差由最大块
  主导：`|Σ| ≤ Σ_j n^{m_j+1/2}log`，最大 `m_J` 决定指数。**要降杆，必须降低最大块的 M**；
  但最大块必须覆盖真实系数支撑，这是硬约束。

### 4.4 0.50 预案算术复核

- `M²·n^{0.50}`：
  - `M=n^{0.1}`：`n^{0.70} < n`，**在 o(n) 下不断裂**（原断裂只对 0.65 线）；
  - `M=bigStep=n^{0.496}`：`n^{1.492} > n`，**仍断裂**；
  - 且 0.50 点态本身 2/61 违例（假）。⇒ 0.50 的“算术死亡”是一个**条件于 M=bigStep 与
    自设 0.65 线**的结论；在 o(n)+小盒下不成立，但陈述为假使它无法使用。
- 真正该记的教训：**点态链的可用性随 M 急剧恶化**（`α_max=1−2m`），
  长盒只能走 L²/能量形。

### 4.5 未试过的分配（本次建议）

1. **按真实 B2cut 定盒**：冻结 `coeff` 的外除数 `a≤B2=n^{1/3}`。若桥接后确认 fiber 变量是
   `a`（而非 `step=a·k`），自然盒是 `M=n^{1/3}`：最弱指数 `4/3`、可证 `5/3`、缺口 `n^{1/3}`
   （比 bigStep 的 `n^{0.496}` 好）。第一步：把冻结 `coeff` 展开成 `band` 时核对“step”到底是
   `a` 还是 `a·k`；若是后者，盒必须是 `n` 级，fiberL2 链整体不适用（只能走短块+长块分离）。
2. **按 split 优化**：四块阈值 `bigStep` 是可调参数（`FrontierType2B2B3ShortStep.bigStep`）。
   短块代价 `~n^{2m}log³`（`cost_sum_le` 的 `127/128=2m` 规律），长块粗代价随 m 降低而上升
   （当前 `n^{381/256}`）。找到两者交点即可最小化总缺口；这是一个**纯数值/指数簿记**的
   半天任务，不需要新数学。
3. **nc-only + dyadic**：把缺口写成每块 `nc_j ≤ n^{2−2m_j−ε}log^{c}`，最大块定难度；
   这与“增大 M 变差”一致，但能把可证计数块（小 m）与硬块（大 m）分开，避免一刀切。

---

## 5. 最弱充分陈述（Lean 形建议）

**“最弱”的两种读法**（务必区分）：
- **渐近最弱**：`fiberL2Off = o(n^{9/5})`，即任何最终低于 `n^{1.8}` 的函数；阈值形
  `n^{9/5}/log²` 是代表。它不是对所有 n 都点态弱于现行 `n log²`：n=16384 时
  `3.87e7/94=4.11e5` 比现行 `1.54e6` **更紧 3.7×**；n=10^6 时 `6.31e10/191=3.31e8`
  比现行 `1.91e8` 才松 1.7×；交叉点约 n≈4×10^5，之后才体现 `n^{0.8}/log⁴` 的渐近松弛。
- **点态最松的固定指数形**：`fiberL2Off ≤ n^{179/100}log²`（或保守的 `n^{7/4}log²`），
  对 n≥1024 处处弱于现行 `n log²`（`n^{7/4}log²/(n log²)=n^{3/4}>1`），且仍满足
  `o(n^{9/5})`（`n^{7/4}log²/n^{9/5}=log²/n^{1/20}→0`）。Lean 施工建议用这一形。

### 5.1 推荐（nc-only，固定指数，点态更松）

放在 `B12ReflectBudget.lean`（已 import `B12FiberL2`/`B12FiberL2Struct`，`ncPart` 已定义，
拆分 0 sorry）：

```lean
/-- 唯一解析缺口（松弛形，M=Mdiag=n^{1/10}）：
    ncPart = o(n^{9/5})；此处取固定指数 7/4 < 9/5。 -/
theorem ncPart_gap_weak (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    ncPart n ≤ (n : ℝ) ^ (7 / 4 : ℝ) * (Real.log (n + 2)) ^ 2 := by
  sorry
```

装配（全部可 0 sorry）：

```lean
theorem fiberL2Off_le_of_ncPart_gap (n : ℕ) (hn : 1024 ≤ n)
    (h : ncPart n ≤ (n:ℝ)^(7/4) * (Real.log (n+2))^2) :
    fiberL2Off n ≤ B12FiberL2.cardBound n
      + (n:ℝ)^(7/4) * (Real.log (n+2))^2 := by
  -- fiberL2Off = reflectPart + ncPart；reflectPart ≤ cardBound（reflectPart_le_cardBound_unax）
  sorry

theorem muSum_abs_of_ncPart_gap (n : ℕ) (hn : 1024 ≤ n)
    (h : ncPart n ≤ (n:ℝ)^(7/4) * (Real.log (n+2))^2) :
    |B12MuSum.muSumUnweighted n| ≤ 3 * (n:ℝ)^(39/40 : ℝ) * Real.log (n + 2) := by
  -- fiberL2 = diag + off ≤ 2cardBound + n^{7/4}log²；
  -- M² ≤ n^{1/5}；CS：n^{1/5}·(2cardBound + n^{7/4}log²)
  --   ≤ Cn^{6/5}log² + n^{39/20}log²；开方 ≤ C n^{3/5}log + n^{39/40}log ≤ 3n^{39/40}log
  sorry
```

最终 `|Σμ| ≤ 3n^{0.975}log = o(n)`，满足冻结题面所需的任意小 ε（只要下游接口是线性的）。

### 5.2 备选（保留 `fiberL2Off` 名字，去掉 `−cardBound`）

```lean
theorem fiberL2_offdiag_gap_weak (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    fiberL2Off n ≤ (n : ℝ) ^ (7 / 4 : ℝ) * (Real.log (n + 2)) ^ 2 := by
  sorry
```

若想取到**精确边界**，把 `7/4` 换成任意 `<9/5` 的有理数（极大值 `179/100`）；
或写成阈值形：

```lean
theorem fiberL2_offdiag_gap_threshold (n : ℕ) (hn : 1024 ≤ n) :
    fiberL2Off n ≤ (n : ℝ) ^ (9 / 5 : ℝ) / (Real.log (n + 2)) ^ 2 := by
  sorry
```

（阈值形是 `o(n^{9/5})`，数学上最弱；但不是对所有 n 都点态弱于 `n log²`，Lean 里用固定指数更稳。）

### 5.3 若盒子必须抬到 `bigStep`（长原子域）

```lean
theorem fiberL2Off_bigStep_gap (n : ℕ) (hn : 65536 ≤ n) :
    fiberL2OffBig n ≤ (n : ℝ) ^ (129 / 128 - 1 / 1000 : ℝ)
      * (Real.log (n + 2)) ^ 2 := by
  sorry
```

最弱指数 `129/128≈1.0078`（`M=bigStep=Ucut·⌊n^{111/256}⌋`，`M²≤n^{127/128}`）；
现有 `n^1.0` 只强 `n^{1/128}`。**这条没有实质降杆空间**。

### 5.4 需要的 Lean 技术件（低风险）

1. `fiberL2Off = fiberL2OffLocal`（两个定义逐点 `if` 重排，`sum_congr` 可闭）。
2. `ncPart` 拆分已 0 sorry（`fiberL2Off_eq_reflect_add_nc`）。
3. `reflectPart_le_cardBound_unax` 已 0 sorry。
4. `fiberL2Diag_le_card` + `resonance_card_le_cardBound` 已 0 sorry。
5. CS 装配照抄 `muSum_abs_of_fiber_L2_10`，只改指数运算（`rpow_add`/`rpow_mul`）。

---

## 6. 判定与第一步

### 6.1 降杆是否进入可证范围

**分盒判定：**

- **`M=n^{1/10}`（当前 Lean 模型）**：
  - 横杆可从 `n^1.0` 降到任意 `<n^{1.8}`（最弱），所需相消从 `n^{0.9}` 降到 `n^{0.1}log⁴`，
    改善 `n^{0.8}`；
  - 可证无相消界是 `n^{1.9}log²`，**仍在目标之上 `n^{0.1}log⁴`**；
  - **判定：未进入可证范围**。但目标已弱到在渐近上不再排除 Type-I 盲模型（其 `9.40 n log²`
    在大 n 低于 `n^{9/5}/log²`），所以“Type-I/大筛不可证”的对手论据**失效**；
    全 +1 的能量 `~n^{1.9}` 渐近上仍被任何指数 `<1.8` 的目标排除（可达 n 上固定 7/4 形会先放过它）。
    这是一个“介于 Type-I 盲与全 +1 之间”的新命题，值得一试。
- **`M=bigStep`（长原子/冻结链相关域）**：
  - 最弱 `n^{129/128}`，现有 `n^1.0` 只差 `n^{1/128}`；
  - 可证 `n^{385/256}≈n^{1.504}`，缺口仍是 `n^{127/256}≈n^{0.496}`；
  - **判定：没有实质降杆；o(n) 目标改变不了固有 `n^{0.5}` 缺口**。
- **中间盒（`n^{1/4}`、`n^{1/3}`）**：缺口 `n^{1/4}`、`n^{1/3}`，取决于长块路线能容忍的 split；
  这是唯一可能“用分配换缺口”的方向。

### 6.2 第一步（可立即执行）

**Lean（半天内，先锁形态）**：
1. 在 `B12ReflectBudget.lean` 加 `ncPart_gap_weak`（单条 sorry，指数 7/4）。
2. 证 `fiberL2Off_le_of_ncPart_gap`、`muSum_abs_of_ncPart_gap`（0 sorry，照抄现有 CS 链）。
3. 保留原 `fiberL2_offdiag_gap` 强形不动（它另有自己的 sorry），新弱形独立成立即可，不破坏现有编译。
4. 把“无相消第二矩”形式化为 0-sorry 引理：

```lean
theorem fiberL2Off_le_card_sq (n : ℕ) (hn : 1024 ≤ n) :
    fiberL2Off n ≤ 4 * (n:ℝ)^(19/10) * (1 + Real.log (n:ℝ)/10)^2
      + 2 * (n:ℝ)^(1/5) := by
  -- uvFiber_card_le_residue + g²≤v·g + sum_gcd_le_mul_tau + tau_sum_le
  sorry
```

（这条一旦 0 sorry，就把“可证 vs 最弱”的差距钉死为 `n^{0.1}log⁴`，后续任何相消工作都有精确靶。）

**研究（并行，1–2 天）**：
1. 核桥：冻结 `coeff n lo hi (R n)` 展开到 `resonance` 时，step 是 `a` 还是 `a·k`；
   若是 `a`，自然盒 `M=B2=n^{1/3}`（缺口 `n^{1/3}`），fiberL2 链可救；
   若是 `a·k`，盒到 `n` 级，fiberL2 链只能覆盖短块，长块必须另走（回到 `n^{0.488}`）。
2. 算 split 优化：把四块阈值从 `bigStep` 往下调，重算短块 `n^{2m}log³` 与长块粗代价
   `≈n^{?}` 的交点；若交点 < `n^{0.496}`，则“未试分配”有真实收益。
3. 试 nc 的 Type-I/大筛能量界：目标只需 `n^{1.8−ε}`，比现有所有对手目标都松；
   用现有弹药中的 `FiniteLargeSieve`/`SelbergSharp`/`RealPolyWeyl` 组合，
   先做数值小规模探针（n≤65536）看能否得到 `nc ≤ n^{1.7}` 量级的无条件界。

### 6.3 诚实边界

- 本报告**没有证明**任何新定理；所有“最弱充分”都是相对现有装配的算术反推。
- fiberL2 链到冻结 F 的桥在局部树中缺失；“唯一缺口”是项目架构口径，不是机器核验的
  端到端事实（见 §1.3）。
- 所有数值来自既有 JSON/COORD，未独立复跑大扫描；`exp9` 的 T2 余量 ~48× 与
  `core_enum` 复算最小 ~23×（n=16384）略有出入，以精确数据文件为准。
- 降杆到 `n^{9/5}` 仍是开放数学：需要“μ 在二次指标纤维上的能量超过除数计数 `n^{0.1}`”
  这一新输入；它比完整 Chowla 弱得多，但不在现有工具链的已证范围内。

---

## 附录 A：关键公式与推导

**A.1 第二矩可证界（§3.2）**

```
card(uvFiber n u v) ≤ (n/M)·g/v + 1,  g = gcd(u,v),  H = n/M.
card² ≤ 2(Hg/v)² + 2.
Σ_{u≤M} g(u,v)² ≤ v Σ_{u≤M} g(u,v) ≤ v·M·τ(v)     (g≤v, sum_gcd_le_mul_tau)
⇒ Σ_{u,v} card² ≤ 2H²M Σ_v τ(v)/v + 2M²
                 ≤ 2H²M(1+log M)² + 2M²
                 = 2(n²/M)(1+log M)² + 2M².
M=⌊n^{1/10}⌋:  M²≤n^{1/5}, M≥n^{1/10}/2 ⇒ n²/M ≤ 2n^{19/10}.
```

**A.2 最弱指数（§2.2）**

```
|Σ|² ≤ M²·fiberL2 ≤ n^{1/5}·fiberL2.
|Σ| = o(n)  ⇔  fiberL2 = o(n^{9/5}).
同理，若 M=n^m：fiberL2 = o(n^{2−2m})。
```

**A.3 当前 vs 最弱 vs 可证（M=n^{1/10}）**

```
当前:  off ≤ n·log²              (e=1.0)   ⇒ |Σ| ≤ n^{0.6}log
最弱:  off ≤ n^{9/5}/log²        (e=1.8)   ⇒ |Σ| ≤ n/log
固定:  off ≤ n^{7/4}log²         (e=1.75)  ⇒ |Σ| ≤ n^{39/40}log
可证:  off ≤ 4n^{19/10}(1+0.1log n)²+2n^{1/5}  (e=1.9)
差距:  可证/最弱 = n^{1/10}·log⁴（渐近）；
       最弱/当前 = n^{4/5}/log⁴（渐近，即当前比阈值形最弱强 n^{4/5}/log⁴）；
       固定 7/4 形 vs 当前：弱 n^{3/4}（同 log 幂，处处成立，n≥1024）。
```

**A.4 0.50 复核**

```
M=n^{0.1}:      M²·n^{0.50} = n^{0.70} < n      (o(n) 下不断裂)
M=bigStep:      M²·n^{0.50} = n^{0.992+0.50}=n^{1.492} > n  (仍断裂)
点态 0.50 数值: 2/61 违例（假）
```

## 附录 B：`core_enum` 精确数据摘录（n≥1024）

| n | M | R=\|resonance\| | diag | fiberL2 | off | reflect(2N) | nc | 目标 n log² | cardBound | 预算 | off/预算 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1024 | 2 | 1024 | 501 | 535 | 34 | 254 | −220 | 49226 | 2940 | 46287 | 0.0007 |
| 4096 | 2 | 4096 | 1959 | 1133 | −826 | 958 | −1784 | 283416 | 11746 | 271670 | −0.003 |
| 16384 | 2 | 16384 | 7831 | 72877 | 65046 | 3954 | 61092 | 1542900 | 46973 | 1495927 | **0.043** |
| 65536 | 3 | 40051 | 17678 | 11866 | −5812 | 5420 | −11232 | 8060708 | 288641 | 7772067 | −0.0007 |
| 262144 | 3 | 160199 | 66196 | 151360 | 85164 | 16540 | 68624 | 40807161 | 1154537 | 39652625 | 0.0021 |
| 720720 | 3 | 680682 | 152100 | 771774 | 619674 | 118314 | 501360 | 131117981 | 3174185 | 127943796 | 0.0048 |
| 10^6 | 3 | 611111 | 245398 | 229676 | −15722 | 72334 | −88056 | 190868387 | 4404183 | 186464205 | −0.0001 |

- `fiberL2/(n log²)`：全样本 ≤0.047（n=16384 峰值）；`COORD:608` 另记 n≥10^5 段 0.0002–0.0073。
- `|nc|/n^{1.2}`：n≥1024 最大 0.535（n=16384）；拟合 `|nc|~n^{0.88}`。
- T2（off≤预算）最小余量 `~23×`（n=16384）；`B12FiberL2` 头注/`COORD` 记 ~48×（exp9 另一样本集）。

## 附录 C：实读文件与行号

- 冻结题面：`lean/Conjectures/Goldbach/B12SecondaryVaughanBilateral.lean:38-39`
- 缺口与装配：`B12FiberL2.lean:45-52,101-141,155-156,649-827,847-850,856-865,870-981`
- CS/纤维：`B12MuSum.lean:24-38,168-226,334-452`
- 反射/nc：`B12ReflectBudget.lean:50-64,78-174,384-501,543-545`
- Gate2：`B12Gate2.lean:20-50,79-122,124-195`
- ③④/δ：`B12MuCross.lean:312-449,485-554`
- 冻结归约：`B12BilateralReduction.lean:23-38,55-102,123-146`
- 四块/长块：`B12BilateralShortStep.lean:96-144,213-264,414-539`
- 短块预算：`B12SecondaryVaughanMixed.lean:3330-3425`
- t-Parseval 审计：`B12LongLaAudit.lean:20-56`
- 协调账：`research_local/audit/COORD_exec_order_20261208.md:446-472,538-544,574-577,605-645,671-736,757-811`
- 侦察：`research_local/b12/typ_prework/AMMO_GAP_CHECK.md`、`ROUTE_VERDICT.md`
- 数值：`research_local/b12/fiberL2_num/core_enum_results_all.json`、
  `research_local/b12/spark_numeric/exp9_fiberL2_scan.py`、
  `research_local/b12/typ_prework/route1_shift_gates.json`
