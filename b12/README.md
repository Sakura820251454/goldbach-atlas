# b12 主档案 — `L-goldbach-b12-secondary-vaughan-bilateral`

> **责任边界（先读）**
>
> 1. 这是**研究档案**，不是可提交的完成证明；本档案不声称证明 Goldbach 猜想。
> 2. 主链仍有**一条未证解析假设 `X_weak`**（每纤维 Möbius 和的幂次相消），
>    另有**三短块 SS/SL/FS 尚未形式化**（工程债），以及 `B12FiberL2` 链到
>    `B12Bilateral` 装配的**桥未建立**。
> 3. Lean 树中另有 **4 条旧强杆口径的显式 sorry**（`B12Gate2`、`B12MuCross`、
>    `B12MuSum`、`B12HfibVaughan` 各 1 条），不要把它们与 `X_weak` 混为一谈。
> 4. 本档案中的数字均为脚本/扫描输出（经验证据），不是形式化定理。
> 5. 归档已同步平台**修正版**（`trunc mangoldt`）；§1.3 保留历史笔误记录（旧快照才需改一词）。

- 归档日期：2026-12-10
- 原始工作树：`D:\AIproject\goldbach\goldbach-work\lean`（toolchain `leanprover/lean4:v4.36.0`）
- 归档范围：`b12/lean/`（25 文件）、`b12/numerics/`（81 文件）、`b12/reports/`（21 文件）
- 关键外部权威（**未入库**，含租约信息）：平台 `lease/gaps.json`、`.git/goldbach-lease.json`

---

## 1. 冻结题面摘要

### 1.1 记号

`n` 为偶数，`e > 0` 为误差参数。冻结文件 `B12SecondaryVaughanBilateral.lean` 中：

```text
U  = ⌊n^(1/16)⌋          B₁ = ⌊n^(1/4)⌋
B₂ = ⌊n^(1/3)⌋           B₃ = ⌊n^(2/3)⌋（定义但未进入 F）
H  = 256 · B₂ · (log₂(n+2))²
```

宽弧集合 `W_n`：存在 `q,a`，`1 ≤ q ≤ B₂`，`a ≤ q`，`gcd(a,q)=1`，

```text
|t − a/q| ≤ H / (q·n).
```

指数和与双线性积分：

```text
S_n(v,t) = Σ_{k ≤ n} v(k) · e(k·t)
J_n(u,v) = ∫₀¹ 1_{W_nᶜ}(t) · S_n(u,t) · S_n(v,t) · e(−n·t) dt
```

`μ` 为 Möbius 函数（实数化），`Λ` 为 von Mangoldt，`M = μ`、`zeta = ζ` 作为算术函数，
`trunc f D` 表示把 `f(k)` 在 `k > D` 处截为 0。Vaughan 分解：

```text
L n = trunc M (U n) · log
      − (trunc M (U n) · trunc Λ (U n)) · ζ
      + trunc Λ (U n)

R n = (M − trunc M (U n)) · (Λ − trunc Λ (U n)) · ζ
```

截断系数（`lo < a ≤ hi` 且 `U n < m/a`）：

```text
coeff n lo hi v m =
  Σ_{a | m, lo < a ≤ hi, U n < m/a}
    (Σ_{d | a, U n < d} μ(d)) · v(m/a)
```

冻结目标：

```text
F n = J_n( coeff n (U n) (B₁ n) (R n),
          coeff n (B₁ n) (B₂ n) (R n) )
```

### 1.2 目标陈述（逐字语义）

```text
∀ e : ℝ, 0 < e →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖F n‖ ≤ e · n
```

即：沿偶数 `n`，`F n = o(n)`。**没有显式指数、没有例外集、没有 GRH 槽位**；
任何 `o(n)` 界（包括 `n^(1−δ)`、`n/log n`、`n^(9/5)/log²` 等）都足以满足最终量词，
但弱横杆下的充分链需要额外的 `X_weak`（见 §3）。

### 1.3 本地文件笔误勘误（历史记录；归档已同步修正版）

**归档已同步平台修正版（`trunc mangoldt`）；历史笔误记录保留如下。**

2026-12-08 的本地快照中，`b12/lean/B12SecondaryVaughanBilateral.lean:36` 的 `R` 定义曾为：

```lean
(M - trunc M (U n)) * (mangoldt - trunc M (U n)) * zeta
```

其中**第二个 `trunc M` 是抄写笔误，应为 `trunc mangoldt`**：

```lean
(M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta
```

依据：

- 平台权威题面 `lease/gaps.json` / `.git/goldbach-lease.json`（本仓库因安全原因未收）；
- 社区 `B12SecondaryVaughanMixed.lean:3894` 的同一 `R` 定义；
- 若按字面笔误版，`n=2` 即破坏 `Λ = L + R` 的代数恒等式，12-08 的归约
  `F_bilat = G − F_mixed` 不适用；修正一词后完全吻合。

**2026-12-10 施工会话已按平台修正该文件并 `build exit 0`；本档案随后重新复制了修正版。
当前 `b12/lean/B12SecondaryVaughanBilateral.lean:36` 为 `trunc mangoldt`。**
下面保留历史笔误记录，仅用于说明旧快照与 12-08 归约的差异；续跑时无需再改此文件。

---

## 2. 证明链结构（文字版）

### 2.1 顶层归约：冻结目标 → `G = o(n)`

```text
冻结目标 F_bilat = J(R₁,R₂)                       [B12SecondaryVaughanBilateral.lean:3-40, sorry]
        │
        │ B12BilateralReduction.lean（0 sorry）
        │   F_bilat_eq : F_bilat = G − F_mixed       [:55]
        │   F_mixed_o  : F_mixed = o(n)              [:105]（调用社区 Mixed 模块）
        ▼
只需 G = o(n)，其中 G = J(band Λ)(band Λ)           [:123 B12SecondaryVaughanBilateral_of_G]
```

要点：**冻结目标不是 `longLongPair` 本身**。`F_bilat = G − F_mixed`，而 `F_mixed = o(n)`
由社区 `B12SecondaryVaughanMixed`（平台 `proved:true`）证明。Mixed 只把题面规约到
`G = o(n)`，并没有绕开 Chowla 型 μ 相消。

### 2.2 四块分解：`G = SL + FS − SS + LL`

`B12BilateralShortStep.lean`（0 sorry）：

```text
G n = shortLeftFull n + fullShortRight n − shortShortPair n + longLongPair n
      └── SL ──────┘   └── FS ────────┘   └── SS ──────┘   └── LL ─────┘
```

- `FourBlockDecomposition_exact`：`B12BilateralShortStep.lean:418`，**0 sorry**；
- `G_o_of_fourBlocks`：`B12BilateralShortStep.lean:486`，把
  `h1 : SS = o(n)`、`h2 : SL = o(n)`、`h3 : FS = o(n)`、`h4 : LL = o(n)`
  装成 `G = o(n)`；**h1–h3 仍是假设**，`h4` 是剩余主缺口。

配套结构：

- `B12DFourier.lean:92` `dCoeff_two_waves`：双波全和 = `Σ_{λ+μ=n}` 形式（0 sorry）；
- `B12StructureB.lean:68` `longLong_eq_d_sub_W`：补集恒等式
  `longLongPair n = d(n) − W(n)`（0 sorry）；
- `B12LongLaAudit.lean:20`：`t`-积分 Parseval 对角 `≲ n^{3/2}`，离 `o(n)` 差 `n^{1/2}`，
  形状过、预算不过。

### 2.3 并行的 fiberL2 链（与 Bilateral 装配**无桥**）

`B12FiberL2.lean` / `B12FiberL2Struct.lean` / `B12ReflectBudget.lean` 构成一条
独立的“弱横杆”链，目标是 `|Σμ| = o(n)`：

```text
X_weak（每纤维 μ 和幂次相消，§3）
   │  （待补：逐纤维 Cauchy–Schwarz + 求和）
   ▼
fiberL2Off ≤ n·log²(n+2) − cardBound          [B12FiberL2.lean:847, sorry:850]
   │  fiberL2 = fiberL2Diag + fiberL2Off
   ▼
fiberL2 ≤ n^1.0 · log²(n+2)                   [B12FiberL2.lean:856, 0 sorry]
   │  Cauchy–Schwarz，M² ≤ n^{0.2}
   ▼
|muSumUnweighted| ≤ n^{0.6} · log(n+2)        [B12FiberL2.lean:870, 0 sorry]
   │
   ▼
（缺桥）G / longLongPair = o(n)
```

结构层（对合/计数/CS）：

- `B12FiberL2Struct.lean`（0 sorry）：`collision_involution:51`、
  `uvFiber_index_injective_of_not_dvd:86`、`involution_index_eq:95`、
  `liouville_layer4:137`；
- `B12FiberL2.lean` 计数链（0 sorry）：
  `uvFiber_card_le_residue:162`、`sum_gcd_le_mul_tau:357`、`tau_sum_le:462`、
  `resonance_card_le_cardBound:649`、`fiberL2_eq_diag_add_off`、
  `fiberL2Diag_le_card`；
- `B12ReflectBudget.lean`（0 sorry）：`fiberL2Off = reflectPart + ncPart`、
  `reflectPart_eq_NreflectContrib:360`、`reflectPart_le_card:384`、
  `reflectPart_le_cardBound_unax:543`、`nreflect_budget_closed:536`。

**关键警示**：`B12FiberL2.lean` **不被任何 Bilateral 文件 import**。fiberL2 战役与
Bilateral 装配是两条平行线；即使 `X_weak` 与 `fiberL2_offdiag_gap` 全证，仍需新建
桥接文件（见 §7）。

### 2.4 条件 GRH / Perron 支线（不在无条件主链上）

- `B12BilateralGrh.lean`（0 sorry）：定义 `GRH:27`，给出
  `B12SecondaryVaughanBilateral_of_GRH:86` 与 `_full:100`；
- `B12LongPerron.lean`（0 sorry）：`perron_mu:75`、`zero_residue_bound:96`、
  `B12SecondaryVaughanBilateral_of_Perron:105`；依赖
  `RhZetaZeroSum.lean`（0 sorry：RH ⇒ 零点和的 `√x` 界）与 `RhSchoenfeldPsi`（vendor）。
- 该支线把 `longLong` 的相消归约到 `ContourShift` 假设，**不是无条件交付**；
  冻结题面无 GRH 槽位，因此 GRH 件只能作研究参照，不能进最终 submit 链。

---

## 3. 唯一解析缺口 `X_weak`

### 3.1 精确陈述

设 `Mdiag n = ⌊n^{1/10}⌋`，对 `1 ≤ u,v ≤ Mdiag n`，纤维

```text
F_uv = uvFiber n u v = { r = ((u,v),(h,h')) :
   1 ≤ h,h' ≤ n/Mdiag n,  u·h + v·h' = n }
I(r) = resonanceIndex r = u·v + h·h'
S_uv = Σ_{r ∈ F_uv} μ(I(r))
```

**`X_weak`（主链唯一命名的解析假设）**：

```text
∃ δ > 0, ∃ C ≥ 1, ∃ B, ∃ N₀,
  ∀ n ≥ N₀, ∀ u,v ∈ [1, Mdiag n],
    |S_uv| ≤ C · |F_uv|^(1−δ) · (log(n+2))^B
```

即：每纤维 μ 和要有**固定幂次** `|F|^(1−δ)`（δ 任意小但固定）的相消，外加固定
log 幂。`δ`、`C`、`B`、`N₀` 均可依赖彼此；关键是 `δ > 0`。

**每 `d` 的 λ 一致版（备选等价强度）**：

```text
∃ δ > 0, ∃ C ≥ 1, ∃ B, ∃ N₀,
  ∀ n ≥ N₀, ∀ u,v ∈ [1, Mdiag n], ∀ d,
    |Σ_{r ∈ F_uv, d² | I(r)} λ(I(r))|
      ≤ C · N_d^(1−δ) · (log(n+2))^B,
  其中 N_d = #{ r ∈ F_uv : d² | I(r) }
```

（`λ = μ * 1_□`，即 `λ(m) = Σ_{d²|m} μ(m/d²)`；注意 `Σ_{d²|m} μ(d) = |μ(m)|`，
不是 λ。）

### 3.2 为什么是这个强度

- 仅“定性 `o(|F|)`”或“polylog 相消”**不够**：`τ(n)` 可超过任意固定 log 幂，
  求和后无法吃掉除子因子；
- 固定幂 `n^{−δ}`（δ 任意小）或 `exp(−c·log n / log log n)` 级即可；
  **（2026-12-11 记账更正：此强度是就原 hfib 装配而言；若要推出 §3.3 的聚合目标
  `fiberL2_offdiag_gap`，需要 δ≈1/2，见 §3.3。）**
- 弱横杆把所需总相消从 `n^{0.9}` 降到约 `n^{0.1}·log⁴`，但**尚未进入可证范围**；
- 若真实盒子必须取 `bigStep = n^{127/256}`，则最弱指数变成 `129/128 ≈ 1.0078`，
  现有 `n^{1.0}` 几乎已是最弱，**没有实质降杆空间**——这是续跑前必须核对的接口账。

### 3.3 Lean 落点

当前 Lean 中的缺口不是逐字 `X_weak`，而是它的聚合预算形式：

```lean
-- b12/lean/B12FiberL2.lean:847
theorem fiberL2_offdiag_gap (n : ℕ) (hn : 1024 ≤ n) :
    fiberL2Off n ≤ n * (log (n+2))^2 − cardBound n := by
  sorry   -- 行 850
```

其中 `fiberL2Off = Σ_{u,v} Σ_{r≠r'} μ(I(r))μ(I(r'))`、
`cardBound = n·(1+log M)² + M²`。

**记账更正（2026-12-11，经独立复核）**：`X_weak` **只有在 δ≈1/2（近平方根）时才推出**
`fiberL2_offdiag_gap`。按 `|S_uv| ≤ C|F|^{1−δ}log^B` 有
`ΣS² ≤ log^{2B}·max|F|^{1−2δ}·Σ|F| ≍ n^{1.9−1.8δ} polylog`，
要 ≤ `n log²` 需 `δ ≥ 1/2 − O(loglog n/log n)`。
**δ 任意小的 X_weak 推不出聚合目标**——逐点路线因此等价于每纤维的近平方根相消
（Chowla 墙本体）；聚合目标应作为独立的二阶矩命题来打，不能靠弱的逐点界过渡。
（该更正同时写入 `research_local/audit/LL_VERDICT_20261211.md` §九。）

---

## 4. 文件与 sorry 台账

统计口径：`grep -nE "^[[:space:]]*sorry([[:space:]]|$)"`（只算 Lean 策略行，
不算注释/文档字符串中的 “sorry” 字样）。归档副本与源文件逐字节一致。

| 文件（`b12/lean/`） | 实际 sorry | 角色 / 备注 |
|---|---:|---|
| `B12BilateralReduction.lean` | 0 | `F_bilat = G − F_mixed`；`F_mixed_o`；题面 → `G=o(n)` |
| `B12BilateralShortStep.lean` | 0 | `FourBlockDecomposition_exact:418`；`G_o_of_fourBlocks:486` |
| `B12StructureB.lean` | 0 | `longLong_eq_d_sub_W:68`（补集恒等式） |
| `B12DFourier.lean` | 0 | `dCoeff_two_waves:92`、`wave_mode`、窗沿 |
| `B12FreqMult.lean` | 0 | Gate1：`mult_le_fpow_tau_sq:87`、`gate1_mult_explicit:119` |
| `B12Gate2.lean` | **1** | `unsigned_diag_bound:125` 0 sorry；旧强杆 `variance_cross_term_le:187`，sorry 在 `:195` |
| `B12MuCross.lean` | **1** | `mu_cross_eq_sq_sub:313`、`mu_diag_le:379` 0 sorry；旧强杆 `mu_linear_bound:522`，sorry 在 `:526` |
| `B12MuSum.lean` | **1** | 短纤维/双形装配 0 sorry；旧强杆 `hfib_analytic_gap:291`，sorry 在 `:295` |
| `B12HfibVaughan.lean` | **1** | Vaughan 四项、`reflect_involution:315` 0 sorry；旧强杆 `fiberOffDiag_abs_le:304`，sorry 在 `:306` |
| `B12FiberL2Struct.lean` | 0 | 碰撞对合、指标单射、λ 层恒等（数值发现的形式化） |
| `B12FiberL2.lean` | **1** | 对角/计数/CS 装配 0 sorry；**主缺口** `fiberL2_offdiag_gap:847`，sorry 在 `:850` |
| `B12ReflectBudget.lean` | 0 | `E_off = 2·N_reflect + nc`；reflect 预算闭合（COORD 记为“全 0 sorry”） |
| `B12BilateralGrh.lean` | 0 | GRH 条件归约（条件支线，不是无条件主链） |
| `B12LongPerron.lean` | 0 | Perron 展开 + 零点和（条件支线） |
| `B12LongLaAudit.lean` | 0 | L² 形状审计；结论“形状过、预算不过” |
| `B12SecondaryVaughanBilateral.lean` | **1** | **冻结目标本身**，sorry 在 `:40`；当前归档为修正版（§1.3 保留历史笔误记录） |
| `B12FiberL2Check.lean` | 0 | `#print axioms` 8 条 |
| `B12FiberL2StructCheck.lean` | 0 | `#print axioms` 5 条 |
| `B12Gate1Check.lean` | 0 | `#print axioms` 6 条 |
| `B12Gate2Check.lean` | 0 | `#print axioms` 7 条 |
| `B12MuCrossCheck.lean` | 0 | `#print axioms` 7 条 |
| `B12MuSumCheck.lean` | 0 | `#print axioms` 10 条 |
| `B12ReflectBudgetCheck.lean` | 0 | `#print axioms` 11 条 |
| `RhZetaZeroSum.lean` | 0 | RH ⇒ 零点和的 `√x` 界（条件支线依赖） |
| `M3SumSqSub.lean` | 0 | 平方减平方和恒等式（MuCross 辅助） |
| `vendor/B12SecondaryVaughanMixed.lean` | 0 | 社区已证 Mixed（Apache-2.0，见 `vendor/NOTICE.md`） |

**总账**：归档 Lean 树实际 sorry 策略行 **6 条** = 冻结目标 1 条 + 主链弱杆 1 条
（`B12FiberL2`）+ 旧强杆 4 条（Gate2/MuCross/MuSum/HfibVaughan）。此外有三短块
`h1–h3` 未形式化（见 §6）。不要把“6 条 sorry”误读为“6 个独立数学缺口”。

---

## 5. 量化数据（火花 D 为主）

以下全部是脚本/扫描输出，不是 Lean 定理。原始文件在
`b12/numerics/spark_numeric/`、`b12/numerics/fiberL2_num/`、
`b12/reports/sparks/SPARK_SHARP_COUNT_20261210.md`。

### 5.1 `Σcard² = n^{1.8+o(1)}`（火花 D 裁决 B 对）

精确分解（40+ 样本、n 到 `10^30`、M 到 1024，6 位精度）：

```text
Σ_{u,v} c_{u,v}² = H² · Σ_{g|n} S(M/g) + o(H²)
S(B) = Σ_{(a,b)=1, a,b≤B, a+b>B} (a+b−B)²/(a²b²) → S_∞ ≈ 0.1767
S(B) ≤ 1，H² ≤ 4n^{1.8}  ⇒  Σcard² ≤ 4τ(n)n^{1.8} + o(n^{1.8})
```

- 样本 `Σcard²` @ n=1024/4096/16384/65536/262144 =
  `3.9e5 / 6.3e6 / 1.0e8 / 3.3e8 / 5.3e9`；
- `Σcard²/n^{1.8}` 在 2^k（k=10..100）拟合指数 **1.808**；10^k（k=4..24）拟合
  **1.825**（除子数 `(ln n)²` 贡献，仍是 `n^{o(1)}`）；
- 全程没有稳定的 1.9 指数；C 的 `n^{1.9}` 是有效但不紧的上界。

### 5.2 真实 μ 的 `E2/Q2 ~ n^{−0.806}`

- `E2 = Σc²(真实 μ) = Σ_{u,v} S_uv²`（= Lean 的 `fiberL2`），`Q2 = Σcard²`（allplus）；
- 7 点全局拟合 `E2/Q2 ∝ n^{−0.806}`，接近随机模型 `n^{−0.8}`；
- `E2 ≈ 0.6R`（`R = Σc ~ n·polylog`），`Q2 ~ n^{1.8}·polylog`。

### 5.3 allplus 违例 `72–246×`

定义 `V = Σcard² / (n^{1.8}/ln²(n+2))`：

| n | V(allplus) |
|---:|---:|
| 1024 | 71.9× |
| 4096 | 136.9× |
| 16384 | **245.9×** |
| 65536 | 87.2× |
| 262144 | 145.6× |

- n=16384 的 `35×` 是 **Type-I 盲模型**（`9.40·n·ln²`）的违例，**不是 allplus**；
  allplus 实际为 245.9×；
- 弱横杆 `n^{1.8}/ln²` 与旧 `n·ln²` 的精确交叉点：`n = 332105`（`ln n ≈ 12.713`）。

### 5.4 弱横杆的最弱充分形态（火花 C）

- 小盒 `M = n^{1/10}` 下：`|Σ| = o(n)` ⇔ `fiberL2 = o(n^{9/5})` ⇔
  `ncPart = o(n^{9/5})`；Lean 可用点态形 `ncPart ≤ n^{7/4}·log²(n+2)`
  （任意 `< 9/5` 指数 + 固定 log 幂）；
- 现行 `n·log² − cardBound` 比阈值形强 `n^{4/5}/log⁴`；所需相消从 `n^{0.9}` 降到
  `n^{0.1}log⁴`；
- **仍不可证**：不依赖相消的可证界是 `Σcard²` 的 `n^{1.9}log²` 级；
- **接口警告**：若真实盒子必须取 `bigStep = n^{127/256}`，最弱指数变成 `129/128`，
  降杆无实质空间。

### 5.5 fiberL2 数值（exp9，n=1024…10⁶）

来源：`b12/numerics/fiberL2_num/core_enum_results_all.json`、`adversary_part*.json`、
`b12/numerics/spark_numeric/exp9_fiberL2_scan.py`、`exp9b_rough_stress.py`。

- T0 `fiberL2 ≤ n·log²`：**0 违例**，max ratio `0.047`；
- T1 `card ≤ cardBound`：0 违例，`card/cardB ≤ 0.35`；
- T2 `off ≤ 预算`：0 违例（off ~±10⁵ vs 预算 ≥10⁶）；
- T3 residue 计数：0 违例；
- 粗数 μ（全素因子 >20）压力测试 exp9b 亦 0 违例。

### 5.6 hfib 扫描与 L¹ 判死

- `hfib(0.35)` 裸指数：**10/11 违例 → 证伪**（典型 `|S|=262` vs 目标 29.8）；
- `hfibBound = n^{0.45}·log(n+2)`：exp8c 61 点稠密扫描 **0 违例**，
  max ratio `0.219`；
- Vaughan L¹ 逐项路线：数值 ratio `1.14`，丢项间符号相消，**原理性判死**。

### 5.7 其他路线判定（火花 A/B/E）

- **强杆**（`fiberL2Off ≤ n log² − cardBound`）：缺 `X_strong`；`fp_BV + 二次同余计数 +
  Weyl` 三件套封闭组合 = 死（无一件对 μ/λ 符号给界）；
- **新引擎狩猎**：corpus 无黑盒级、无条件、形状对口的 μ/λ 二次指标 2 点相消引擎；
  14 个经典候选均死于“形状/稀疏/逐点”三关，不是速率；
- **typ 二分**：字面参数在可达 n 上空虚（`B=1<3k`）；机器兼容版非典型侧超支
  `6.5–400×`，参数面饱和 → 判死；
- **GRH 件**：`binary_chowla_moebius_of_grh` 带 GRH、`∃H₀` 无显式值、单点反射和，
  与“n≥1024 逐点 + 固定差 + 二次指标纤维”三条全不符，**不可当 L-b 黑盒**。

---

## 6. 四块路线状态

```text
G = SL + FS − SS + LL
```

| 块 | Lean 定义 | 状态 | 路线判断 |
|---|---|---|---|
| **SL** | `shortLeftFull`（`B12BilateralShortStep.lean:147`） | 未证（`G_o_of_fourBlocks` 的 `h2`） | 短×长；Mixed 引擎只吃 `step ≤ bigStep` 的 Type-I 原子，**需新预算** |
| **FS** | `fullShortRight`（`:156`） | 未证（`h3`） | 短×长；同上，**需新预算** |
| **SS** | `shortShortPair`（`:127`） | 未证（`h1`） | 与 Mixed 短原子引擎同形，**轻改可期**（优先） |
| **LL** | `longLongPair`（`:137`） | 未证（`h4`） | 双边 ΛΛ 含长原子（`step > bigStep`），Mixed `norm_pair_le` 假设不满足；**即 Chowla 核 / `X_weak`** |

补充：

- `G_o_of_fourBlocks` 只把 h1–h4 装成 `G=o(n)`；**没有隐藏的恒等式假设**，但三短块
  本身未证；
- `B12SecondaryVaughanMixed:3390` 的 `cost_sum_le` 只是 `cornerCost` 总预算
  `≤ 4T log³·n^{127/128}`，**不是**三短块界；DRAFT 中“三短块已有界”的说法不实；
- `B12FiberL2` 与 `B12Bilateral` 两条线之间**无任何桥接引理**（`B12FiberL2` 不被任何
  Bilateral 文件 import）；这是与 `X_weak` 并列的**结构性工程缺口**。

---

## 7. 续跑指南（墙破后从哪接）

### 7.0 前置：确认冻结题面为修正版

归档文件 `b12/lean/B12SecondaryVaughanBilateral.lean:36` 已是平台修正版
（`trunc mangoldt`，2026-12-10 `build exit 0`），续跑时**无需再改**。
若你从 2026-12-08 的旧快照恢复，则先把第二个 `trunc M` 改为 `trunc mangoldt`（§1.3），
否则 `F_bilat = G − F_mixed` 与冻结题面字面不一致。

### 7.1 第一条 sorry：`X_weak ⇒ fiberL2_offdiag_gap`

1. 新建 `B12XWeak.lean`，把 §3.1 的 `X_weak`（或每 `d` λ 版）冻结为**唯一命名假设**；
2. 在 `B12FiberL2.lean` 内（或新文件）证明：
   `X_weak ⇒ fiberL2Off n ≤ n·log²(n+2) − cardBound n`；
   路线：逐纤维 `S_uv` 的 `|F_uv|^{1−δ}` 界 → 平方求和 → 吸收对角/reflect；
3. 用证明替换 `B12FiberL2.lean:850` 的 `sorry`；
4. 先跑 `B12FiberL2Check.lean` 确认 `fiberL2_le_n_log_sq`、
   `muSum_abs_of_fiber_L2_10` 的 `#print axioms` 回到标准三公理。

### 7.2 第二条：建 `B12FiberBridge.lean`（当前完全缺失）

需要把 `B12FiberL2` 的 `muSumUnweighted`（`B12MuSum` 定义）与
`B12Bilateral.G` / `longLongPair` 的 `B12TypeI.band` / `coeff` 定义对齐，证明：

```text
|Σμ| = o(n)  ⇒  longLongPair = o(n)（或直接 G = o(n)）
```

这是**定义对齐 + 求和重排**的工程，不是新数学；但不做这一步，fiberL2 的全部成果
无法进入冻结题面。建议新文件只 `import`，不改 `B12FiberL2`/`B12Bilateral*` 主文件。

### 7.3 第三、四、五条：三短块

- **SS 优先**：把 Mixed 的 `norm_single_le` / `cost_sum_le` 短原子引擎适配到
  `shortShortPair`；
- **SL / FS**：短×长，现有引擎不覆盖；需新预算（工程级，按 INBOX 纪律“不碰奇偶墙”）；
- 每证一块，就把 `G_o_of_fourBlocks` 的对应 `h1/h2/h3` 换成定理，最终得到无假设的
  `G = o(n)`。

### 7.4 旧强杆支线（可选，不与弱杆主线混用）

若决定走强杆，4 条显式 sorry 的落点：

| 文件:行 | 定理 | 含义 |
|---|---|---|
| `B12Gate2.lean:195` | `variance_cross_term_le` | 方差交叉项 ≤ `n^{6/5+ε}` |
| `B12MuCross.lean:526` | `mu_linear_bound` | `|muLinear| ≤ n^{3/5+δ/2}` |
| `B12MuSum.lean:295` | `hfib_analytic_gap` | 长纤维 `|S_uv| ≤ n^{0.45}log²` |
| `B12HfibVaughan.lean:306` | `fiberOffDiag_abs_le` | 非对角 `|O| ≤ n·log²` |

这 4 条对应旧 `n·log²` 强横杆；弱杆主线只需 `X_weak` + `fiberL2_offdiag_gap`。
两条线的量词/强度不同，不要在同一提交里混用。

### 7.5 验证命令

把档案副本还原到**临时** Lean 工作树（不要覆盖仍在推进的源工作树）：

```bash
# 假设临时目录 = D:/AIproject/goldbach/goldbach-work/lean
cp D:/AIproject/goldbach/goldbach-atlas/b12/lean/*.lean \
   D:/AIproject/goldbach/goldbach-work/lean/Conjectures/Goldbach/
cp D:/AIproject/goldbach/goldbach-atlas/vendor/*.lean \
   D:/AIproject/goldbach/goldbach-work/lean/Conjectures/Goldbach/

cd D:/AIproject/goldbach/goldbach-work/lean

# 主链依赖
lake build Conjectures.Goldbach.B12SecondaryVaughanMixed
lake build Conjectures.Goldbach.B12BilateralReduction Conjectures.Goldbach.B12BilateralShortStep
lake build Conjectures.Goldbach.B12StructureB Conjectures.Goldbach.B12BilateralGrh
lake build Conjectures.Goldbach.B12LongPerron Conjectures.Goldbach.B12LongLaAudit
lake build Conjectures.Goldbach.B12FiberL2 Conjectures.Goldbach.B12ReflectBudget

# 公理审计（Check 文件）
lake env lean Conjectures/Goldbach/B12FiberL2Check.lean
lake env lean Conjectures/Goldbach/B12FiberL2StructCheck.lean
lake env lean Conjectures/Goldbach/B12Gate1Check.lean
lake env lean Conjectures/Goldbach/B12Gate2Check.lean
lake env lean Conjectures/Goldbach/B12MuCrossCheck.lean
lake env lean Conjectures/Goldbach/B12MuSumCheck.lean
lake env lean Conjectures/Goldbach/B12ReflectBudgetCheck.lean
```

判据：0 条实际 `sorry`（除冻结目标/已声明缺口）且 `#print axioms` 仅
`[propext, Classical.choice, Quot.sound]`。

### 7.6 文件清单（续跑时对照）

- 冻结题面：`b12/lean/B12SecondaryVaughanBilateral.lean`
- 顶层归约：`b12/lean/B12BilateralReduction.lean`
- 四块分解：`b12/lean/B12BilateralShortStep.lean`
- 补集恒等式：`b12/lean/B12StructureB.lean`
- 对合/计数：`b12/lean/B12FiberL2Struct.lean`、`b12/lean/B12FiberL2.lean`
- reflect 预算：`b12/lean/B12ReflectBudget.lean`
- 旧强杆：`b12/lean/B12Gate2.lean`、`B12MuCross.lean`、`B12MuSum.lean`、
  `B12HfibVaughan.lean`
- 条件支线：`b12/lean/B12BilateralGrh.lean`、`B12LongPerron.lean`、
  `RhZetaZeroSum.lean`、`vendor/RhSchoenfeldPsi.lean`
- 社区 Mixed：`vendor/B12SecondaryVaughanMixed.lean`
- 数据/脚本：`b12/numerics/spark_numeric/`、`b12/numerics/fiberL2_num/`、
  `b12/numerics/typ_prework/`
- 报告：`b12/reports/`（含 14 份火花报告）

---

## 8. 档案清单与数据说明

### 8.1 `b12/lean/`（25 文件）

- 23 个 `B12*.lean`（含 7 个 `*Check.lean`）+ `RhZetaZeroSum.lean` + `M3SumSqSub.lean`；
- `B12SecondaryVaughanMixed.lean` 是社区模块，放在 `vendor/`（不进 `lean/` 避免重复与
  许可混淆）；`B12DFourier.lean.bak`、`Probe.lean` 等临时文件未收。

### 8.2 `b12/numerics/`（81 文件）

- `spark_numeric/`（46 文件）：exp1–exp9 脚本、results json、run log、
  `build_hfib_vaughan.py`、`vaughan_extract.lean`、三份 REPORT；
- `fiberL2_num/`（25 文件）：`core_enum.py`、`adversary_models.py`、
  `core_enum_results_all.json`、`shift_profile_results.json`、`verify_brute.py` 等；
  `ammo/` 收 **9 个 Lean 模块**（`tree_main.txt` 4.4 MB 树转储未收）；
- `typ_prework/`（10 文件）：`typ_scan.py`、`typ_sweep.py`、三份结果 json、两份 run log、
  `route1_shift_gates.json`、`ROUTE_VERDICT.md`、`AMMO_GAP_CHECK.md`。
  注意：该目录实际位于 `goldbach-work/research_local/b12/typ_prework/`；
  `research_local/b12/typ_prework/` 不存在。

### 8.3 `b12/reports/`（21 文件）

根目录 7 份：

| 文件 | 行数 | 内容 |
|---|---:|---|
| `COORD_exec_order_20261208.md` | 866 | 12-08～12-10 总控施工日志（含最终勘误与决策） |
| `FINAL_REPORT_20261210.md` | 58 | 2026-12-10 08:00 交付快照（0-sorry 结构层 + hfib 缺口定案） |
| `VERDICT_hfib_route.md` | 14 | hfib 路线终裁（fiberL2 主攻） |
| `INBOX_b12.md` | 112 | b12 作战文件通道（20:5X 工程线定稿） |
| `PROGRESS.md` | 116 | 12-08 起逐段施工记录（至 Gate2） |
| `AMMO_GAP_CHECK.md` | 347 | 路线①/L-b 弹药差距侦察（GRH 件不可用等） |
| `ROUTE_VERDICT.md` | 88 | typ 三路线裁决（路线①主攻、②备胎、③条件化） |

`sparks/` 14 份、合计 2908 行：`SPARK_R3_AUDIT`（458）、`SPARK_BAR_RECHECK`（497）、
`SPARK_ENGINE_HUNT`（562）、`SPARK_SHARP_COUNT`（450）、`SPARK_MIXED_ADAPT`（535），
以及 `SKEPTIC_VERDICT`、`PHYS_GEO_FINAL`、`CONSTRUCTOR_FINAL*`、`ANALOGY_FINAL`、
`DECISION_GATE1`、`DRAFT_discussion`、`WILD_*` 等终稿/过程稿。

### 8.4 未收内容（有意排除）

- 租约/令牌类：`report_lease.json`、`renew_*.out`、`report_renew*.log`、
  `renew_report_loop.py`、任何 token/lease 配置文件；
- 平台缓存/大转储：`verified-imports.json`、`gaps_new.json`、`ammo/tree_main.txt`、
  `__pycache__/`；
- 已按用户确认转入 `parked/` 的题库/工作树：`7aeb/`、`f6cbb/`、`umou/`、`poc_a/`、
  `bmor/`、`worktrees/`（只收关键小文件；大证书、构建产物、token/lease 文件未收，
  详见 `parked/README.md`）。

---

## 9. 许可与引用

- 我方 Lean/报告/脚本/数据：许可**待定**，见根 `NOTICE.md`；
- 社区模块：`vendor/NOTICE.md` 逐文件列出 Apache-2.0 出处与 credits；
- `b12/numerics/fiberL2_num/ammo/` 的 9 个模块是研究弹药（其中仅
  `SelbergSharpLargeSieve.lean` 文件头明确 Apache-2.0），再分发前请逐文件核对上游；
- 引用本档案时请保留“研究档案 / 含未证假设 `X_weak` / 数值为经验证据”的限定语。

---

## 10. 更新（2026-12-11）：三短块全部关闭（0-sorry）与 LL 线判死

**工程成果（均 0-sorry、标准三公理 [propext, Classical.choice, Quot.sound]、主树独立复验 RC=0）：**

- `b12/lean/B12ShortShortBudget.lean`（SS 块，234 行）：`shortShortPair_o` **无条件 o(n)**；KPI 纤维权引理 W=T²·logBudget。
- `b12/lean/B12ShortLongBudget.lean`（SL/FS 块，213 行）：`shortLeftFull_o` / `fullShortRight_o` **无条件 o(n)**；h2/h3 接入签名与 `G_o_of_fourBlocks` 逐字一致。
- `b12/lean/B12ArcTools.lean`（弧工具库，407 行 19 定理）：弧宽换元（折叠 + 显式 Jacobian δ=H/(qn) + 目标相位分解）与字符消失判据（本原 χ 尖锐二分 `arcCharProj q χ h = 0 ↔ ¬h.Coprime q`）——后者为**自建修正版**（某外部线索的字面版对本原 χ 为假命题，模 6 反例 τ=i√3）。
- 全案接线式：`G_o_of_GRH hGRH shortShortPair_o shortLeftFull_o fullShortRight_o hLong`——**hLong（LL）为唯一剩余假设**。

**LL 线终审：判死**（详见 `reports/LL_VERDICT_20261211.md`），三重独立证据：
1. **积窗无内生**：题面唯一形式约束 P≤n²/16（匹配部分），长积窗 [bigStep²,n] 是外加假设，层 C（小 gcd、大积）覆盖缺口数值确认（`numerics/spark_numeric/exp10_gcd_strata`：|C|/n≈0.10–0.20 不可忽略）；
2. **Wright II 不可直套**：Trilinear Kloosterman fractions II（arXiv:2608.27732）对象不同（三变量 Kloosterman vs 固定目标波积）、互素/次二进假设不满足，仅 Bézout 互反端点方法可借；
3. **BC=L2 且能量无节省**：Bettin–Chandee（arXiv:1502.00769，原文明示系数约定为 L2 范数）路线下自然分配 δ 账 n^{1.028} 不 o(n)；数值探针（`numerics/spark_numeric/exp11_l2_energy`）显示我方系数 ℓ² 能量无幂次节省（40/40 块红标、指数 +0.07 vs 所需 −0.07；外层 μ 与内层 μ 耦合≈0 不产生收益）。

结论：**BC 型 LL 路线（含讨论区 66maer 线索、Wright 近平衡窗方法）无自主路；LL = 奇偶墙本体**（μ/λ 双线性相消的 Chowla 精神实例）。b12 冻结题面因此**未证**：四块中 SS/SL/FS 三块已闭，LL 开放。

**配套档案**：`reports/` 下 SPARK_B12_LEAD_20261211（线索-缺口匹配）、LL_AUTONOMOUS_ROUTE（六引理骨架）、B12_LEAD_66maer_20261210（外部线索与信任修正）、WEBQ_ANSWER_20261211（外部咨询存档）、PROMPT_for_web_AI_LL_questions（七问模板）、STEP8_SS_REPORT / STEP8_SLF_REPORT / COORD_STEP8_20261211（工程记录）；数值探针脚本与结果在 `numerics/spark_numeric/exp10_*`、`exp11_*`。
