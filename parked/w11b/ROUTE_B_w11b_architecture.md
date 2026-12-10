# Route B：W11b/Taska94 证书架构与本区间算力量级

日期：2026-12-04 · 任务：`L-goldbach-cut-c445b93e5ccf44f59a402485`
区间：`[10^13, 10^14]` 单侧 `ψ(x)−x ≤ 0.94√x`

## 1. 官方核对结论（先于算力）

| 问题 | 结论 |
|------|------|
| 拆题拿分 | **不可**：`cuts_closed`，新拆题已暂停 |
| 改常数 | **不可**：冻结 `0.94`；行界只需 `mLo ≥ −94`（Büthe 已给 −80…−78） |
| RH 路线 | 库中无 RH 定理，冻结命题无 RH 假设，**不能交卷** |
| 已接受覆盖 | `[10^6,10^8]` Task729763；`[10^8,10^10]` Taska94d；`[5·10^9,10^11]` W11b+wrapper |
| 本区间 Leaf | **无** |

## 2. 已接受 Leaf 的真实架构（读源码结论）

### 2.1 核心类型（`ChebyshevRangeA94d` / Taska94d）

```lean
def RangeBoth (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x

def DualState (a qLo qHi : ℕ) : Prop :=
  qLo ≤ initialLo + 2 * gridScale * roughWeight a ∧
  initialHi + 2 * gridScale * roughWeight a ≤ qHi
-- 注意：DualState 约束的是 roughWeight（2388-rough 数对数和），不是 ψ 本身
```

### 2.2 roomCheck（整数形式，与 #7488 同款）

```lean
-- gridScale = 2^20 = 1048576, guardConstSq = (2*gridScale*47)^2
roomCheckUp a u:
  u ≤ 2*gridScale*a          -- 平凡：U ≤ a
  ∨ (50*(u − 2*gridScale*a))^2 ≤ a * guardConstSq
-- 语义：U := u/(2*gridScale) 满足 U − a ≤ 0.94√a
roomCheckLo b l:
  对偶：b − L ≤ 0.94√b
```

### 2.3 关键：细步宽度 = `span = O(√a)`，不是 196608

- `RangeBoth a (a+196608)` 由 `RangeBoth.comp` 拼接
- 每个 `roomCheck` 作用在宽度 `span` 的子步上
- `span * H = 196608`，`H = 65536 >> w`，故
  - `w=4` → `span=48`
  - `w=10` → `span=3072`
  - `w=12` → `span=12288`
- **可行性条件**：`span ≤ 0.94√a`（否则 `ψ(b) ≈ b > a+0.94√a`，roomCheck 不可能过）
- 数值核对：`a=10^8` 时 `0.94√a≈9400`，`span=3072` 可过；`a≥4.37·10^10` 时 `span=196608` 才可过

### 2.4 证明链

```
guard_stripW
  → runStripW_sound → stripWalk_sound → stripCell_sound
    → scanGuardAffineW_sound
      → guardCellOkRec_sound（roomCheckUp ∧ roomCheckLo = true）
        → room_both（私有）→ RangeBoth a b
  → RangeBoth.comp 聚合
```

`room_both` 上界半边（单侧只需这一半）：

```
ψ(x) ≤ ψ(b) ≤ U ≤ a + 0.94√a ≤ x + 0.94√x
```

## 3. 对 `[10^13,10^14]` 的算力量级

积分窗数（纯端点转移，宽度取满 `0.94√a`）：

```
N = ∫_{1e13}^{1e14} da / (0.94 √a)
  = (2/0.94) * (√(1e14) − √(1e13))
  ≈ 2.128 * (1e7 − 3.162e6)
  ≈ 1.45 × 10^7
```

约 **1450 万个细步**。对比 W11b `[5·10^10,10^11]`：

- 宽度 `5·10^10`，`a~5·10^10` 时 `0.94√a~2·10^5`，步数 ~ `2.5·10^5`
- Leaf 体积 ~2 MB
- 本区间步数约为 W11b 的 **~60–70 倍** → 同模式 Leaf 估 **~100 MB 量级** 或需更粗 span + 更强 running bound

若用 Taska94 的 `span≈3072` 细步：`9·10^13/3072 ≈ 3·10^10` 步 —— **不可行**。
必须在 `a≥10^13` 处把 `span` 推到 `~10^6–10^7`（仍 ≤ `0.94√a≈3·10^6`）。

**结论：纯仿写 W11b 可完成，但生成量比 [5e10,1e11] 大约一个数量级以上；先做短窗 POC 测单价，再决定是否铺满。**

## 4. 与 #7488 / PR7971 的关系

- #7488 短窗转移代数 = `roomCheck` 实数形式；已写入本题 `one_sided_of_endpoint` / `room_scaled_le`
- PR #7971 `PsiBetheReduction`：24 行 `DecadeCertified` → 全区间结论；**归约已备，行证书仍缺**
- 本题单侧，只需 `roomCheckUp` 半边，证书量约为双侧 Leaf 的一半（理论下界）

## 5. 建议执行序（不盲目堆算力）

1. **POC**：在 `[10^13, 10^13+10^6]` 生成一组 `roomCheckUp` 可过的细步证书，测
   - 单步生成时间
   - 单步 Lean 核验心跳/时间
   - 外推全区间体积
2. 若 POC 单价可接受 → 仿 W11b 生成器铺满四个 D12 块
3. 若不可接受 → 转 θ 路线（#7488 ruogudu：uniform ψ−θ 已证，剩 `θ(n)−n ≤ −0.074√n`）
4. 并行盯 PR #7971，合并后行界接口可直接对齐

## 6. 本题 Lean 现状

- 文件：`lean/Conjectures/Cuts/Taskc445b93e5ccf44f59a402485.lean`
- 已证：`RowBoundOne` 归约、`one_sided_of_row`、`of_row_bounds`、短窗转移、room 恒等
- **唯一 sorry**：`row_bounds_D12_covering`
- lease：`L-goldbach-cut-c445b93e5ccf44f59a402485`（保密，未推公开）


## 7. POC 结果（2026-12-04，`poc/room_poc.py`）

### 7.1 roomCheck 数学：通过
- 窗口 `[10^13, 10^13+2·10^7]`，`frac=0.1`：**68/68 room_approx 通过**
- 满宽 `frac=1.0` 边界（`w=⌊0.94√a⌋`）：`u_approx ≤ u_max`，**room 全过**，`slack_u≈1170`（a=1e13）

### 7.2 逐步证书路径：被 2 MiB 否决
| 量 | 值 |
|----|-----|
| 满宽步数 `[1e13,1e14]` | **≈ 1.45×10⁷** |
| Python 单步 Δψ | ~300 ms |
| 外推生成时间 | ~10³ 小时（未优化） |
| 逐步 raw/Lean 体积 | **~0.9 / ~1.75 GB** |
| 提交上限 | **2 MiB** |

**结论：禁止「每步一条证书」的存储方案。**

### 7.3 W11b 为何能塞进 2 MB（结构配比）
| 类别 | 字节 | 说明 |
|------|------|------|
| other（证明逻辑） | 929 KB | |
| set_option | 263 KB | 心跳/深度 |
| hex_data | 226 KB | 打包整数 |
| tree_data | 275 KB | 共享筛模式树 `gro`（~1043 leaf） |
| microbox | 169 KB | **仅 336 个** MicroBox |
| p_def | 47 KB | 264 个 PLift |
| step_thm | 60 KB | 高层 Step 组合 |

- 高层 `Step` 平均跨度 ~2.9×10⁸（不是每 0.94√a 一条）
- **范围相关数据 = seed + 稀疏 micro-box + Step 链**，不是 14.5M 条
- 模式树与 roughness（R=562）相关，**与上界 1e11/1e14 弱相关** → 可尝试复用

### 7.4 硬编码 top 限制
- Taska94 `abbrev top := 10001334288`（~1e10）
- W11b `abbrev top := 100000612368`（~1e11）
- **不能直接 import 后覆盖到 1e13–1e14**；需新 leaf 或改 top（改已合并模块不现实）

### 7.5 决策
| 路径 | 2 MiB | 算力/风险 | 判定 |
|------|-------|-----------|------|
| A. 逐步证书 | 否 | 生成可行但体积爆 | **淘汰** |
| B. 新 W11b 型 leaf（共享模式 + 稀疏 micro-box + 新 top） | 有望 | 需新 seed@1e13 + micro-box；**#6702 内核 18× 预算风险** | **主攻** |
| C. θ 路线（#7488） | 未知 | uniform ψ−θ 已证；需 `θ−n ≤ −0.074√n` 覆盖 | **并行备选** |

### 7.6 下一步（B 路径）
1. 复用 R=562 模式树思想，写 `top := 10^14` 的 leaf 骨架
2. 生成 `a=10^13` 处 seed（ψ 上下界）— 可用外部 LMO/Meissel 或 ruogudu 锚点
3. 沿 `span≤0.94√a` 链生成稀疏 MicroBox，测**实际**文件体积与单盒核验心跳
4. 若体积/心跳超标 → 转 C（θ）


## 8. 平台硬约束与社群实测（2026-12-04 补）

### 8.1 单文件 2 MiB 是硬顶
- `MAX_PROOF_BYTES = 2 MiB`，Stage-2 编译 ≤30 min，leanchecker ≤20 min，RAM ≤16 GiB，社区 import ≤16，无 `native_decide`
- **#7514**（正是本区间 ψ 上界）：锚点 `A=99,999,999,886,937` 尾部 **113,063** 单位的点式编码已占 **887,687 B = 42.3%** 额度；全区间点式必爆。分片核验问题 **尚无答复**
- **#7586 / Discussion #7303**：`[10^10,10^15]` 双侧 0.94√x 在单文件约束下 **不可行（差 4–9 个数量级）**；已验证最高只到 `10^11`（W11b）
- **#6794**：35 MiB 多模块研究证明 + `cuts_closed` → 无合规提交通道

### 8.2 孪生任务 d93fefa 的社群数据
同一数学内容（差一个永真的 `∧ 10^12 ≤ x1`）：
| | 我们 c445b93e | 孪生 d93fefa |
|--|--|--|
| 积分 | 2482 | 2534 |
| claims | 4（accepted 1, released 2） | **12（released 11, accepted 0）** |
| 状态 | working, active_claims=1 | working, **无人证出** |

→ 11 次 release = 社群已用脚投票：**常规路径极难**。

### 8.3 MicroBox 体积模型（`poc/microbox_size.py`）
| 编码 | 体积 | 判定 |
|------|------|------|
| A 每 DualGuard（w=3145728，2.86e7 步） | ~13 GB | FAIL 6617× |
| B 每 room 格（1.45e7） | ~7 GB | FAIL 3365× |
| C 稀疏每 K 步 + 归纳骨架 | K=10⁴ → **1.63 MiB** | **OK** |
| W11b 线性放大（336→604 盒） | 3.51 MiB | 略超 |

**唯一可能过 2 MiB 的是编码 C**：共享模式归纳 discharge 盒间空隙，仅存稀疏 MicroBox。
代价：空隙归纳 + seed@1e13 证书（#6706 同类，曾用 921 文件做 1e12 首格）。

### 8.4 π(10^13) 外部已核
`sympy.primepi(10^13) = 346065536839`（与已知值一致，321.9s）。
θ/ψ Abel 求和进行中（log-网格 primepi）。

### 8.5 更新后的路径判定
| 路径 | 判定 |
|------|------|
| 逐步/每格证书 | **死**（体积） |
| W11b 全量 unroll | **死**（体积） |
| 稀疏 MicroBox + 模式归纳（编码 C） | **唯一体积可行**；卡在 seed + 空隙归纳 + 内核时间 |
| 分片核验 #7514 | 等平台答复，不能当计划 |
| θ 路线 | 仍开；需 `θ−n≤−0.074√n` 覆盖，证书形态未知 |
| 孪生任务 11-release | 警告信号：勿无方案重蹈 release 循环 |

**决策：继续编码 C 的骨架与 seed 外推，但设定止损——若 seed 或空隙归纳两周内无实质进展，转 θ 或释放。**


## 9. Seed 瓶颈（Abel 不可行，2026-12-04）

### 9.1 实测
- 粗网格 Abel（79 点）：`θ ∈ [9.932e12, 1.006e13]`，误差带 **±6×10¹⁰**
- room 只允许 `ψ ≤ n+0.94√n`，slack **≈ 3×10⁶**
- **误差带是 room 的 2 万倍 → Abel 网格估计无法当 seed**

### 9.2 信息论下界（Abel via primepi）
`∫π/t` 的矩形误差 ≈ `π(n)·log r`。要总误差 ≤10⁶ 需 `log r ≤ 3×10⁻⁶`，
从 2 到 10¹³ 需 **~10⁷ 个 primepi 点** —— 不可行。
显式渐近界（Dusart 等）在 10¹³ 处仍是 `~10⁸` 量级 ≫ room。

### 9.3 Seed 的真实形态（对标 #6706）
#6706 在 `10¹²` 做到 `|ψ(10¹²)−10¹²| ≤ 5×10⁵`：
- Möbius 反演 + log-factorial（R=10⁶）
- 商分组 ~2×10⁶ 项 + 认证 Stirling/log
- 残差 12329 个素数幂 + 区间接缝（**921 个 Lean 文件** 的参考证明）

移植到 `10¹³`：同构但数字更大，**仍是多文件研究级工作**，不是一晚上的证书。

### 9.4 π(10¹³) 已有（外部）
`346065536839`（sympy 核实）。仅 π 不够 —— room 要的是 **ψ/θ 到 10⁶ 精度**。

### 9.5 对 Path B 的含义
| 组件 | 状态 |
|------|------|
| 体积（稀疏 K=10⁴） | 可过 2 MiB（模型） |
| roomCheck 数学 | POC 全过 |
| **seed@10¹³（10⁶ 精度）** | **当前硬瓶颈**；需 #6706 级反演，非 Abel |
| 盒间空隙归纳 | 未开始 |
| 内核时间 | #6702 警告 18× |

**下一步二选一（止损线）：**
1. **主攻 seed**：把 #6706 的 factorial 反演缩到单文件可行子集，先证一个 `10¹³` 附近的锚点；
2. **转 θ 路线**：评估 `θ−n ≤ −0.074√n` 的证书形态是否比 ψ-seed 更轻。


## 10. #6706 单文件化评估（2026-12-04）

来源：fork `qrg8khjq7f-byte/goldbach-proofs@fc622de2`，
`research/reference-proofs/buthe-psi-first-cell/`（921 Lean）。

### 10.1 它证明了什么
| 定理 | 内容 |
|------|------|
| `packed_endpoint` | `\|ψ(10¹²)−10¹²\| ≤ 500,000` |
| `packed_first_cell` | ∀t∈[10¹², 10¹²+4,194,304]：`−0.80 ≤ (t−ψ t)/√t ≤ 0.81` |

入口 `PackedEndpoint.lean` 仅 **527 B**（薄包装）：
`import RectBridge, RectCoverage, Dense7658565`。

### 10.2 体积构成（全目录 216.48 MiB / 921 文件）
| 类 | 文件数 | 体积 |
|----|--------|------|
| WordPart* | 61 | ~49 MiB（各 822 KB） |
| RectGroup*（RectCoverage 链） | 336 | 28.1 MiB |
| WideBlock* | 128 | （含在 other ~119 MiB） |
| NumericTables+Pages | 2 | 16.4 MiB |
| DataPart/NumBlock/MuPart | 30 | 12.7 MiB |
| Links* | 16 | 10.5 MiB |
| 其它（WideBlock/Diag/…） | ~502 | 119.5 MiB |

**单文件最大模块**：`NumericTables.lean` **8.59 MB** ——  alone 已超 2 MiB。

### 10.3 依赖形态（endpoint 闭包骨架）
```
PackedEndpoint (527B)
├─ RectBridge (2.8KB) → PackedArithmetic / SparseClosure / RectOps
├─ RectCoverage (44KB) → RectGroup000… (336×~85KB = 28MiB 数值行证书)
└─ Dense7658565 (593B) → WideBatch* / DenseCut → WordPart/WideBlock 数据
另：TableResult (33KB) → DataPart01…62 (12.7MiB)
数学核心 AnchorIdentity (3.6KB) 本身很小 —— 贵的是数值见证。
```

方法：R=10⁶ Möbius 反演 → 1,999,999 项 log-factorial → 等商分组 →
D(q) 表 + 12,329 素数幂残差 + 矩形双曲和（1024 lane）+ 32 段实数区间。

### 10.4 单文件化判定
| 指标 | 值 |
|------|-----|
| 现有源码 | **216.5 MiB** |
| 预算 | **2 MiB** |
| 需压缩比 | **108×** |
| 最大单模块 | 8.59 MiB（已超预算 4×） |
| 激进重编码乐观估计* | 仍 ~10–40 MiB（5–20× 超） |

\* 十进制→hex、去 Lean 语法开销、合并 WordPart：现实很难超过 8–15×，
因数据本体是 ~10⁵–10⁶ 量级大整数见证，信息熵下限仍在数 MB 级。

**结论：#6706 按现状不能单文件提交。**  
`cuts_closed` + 2 MiB + 无分片答复（#7514）→ **没有合规落地方案**。

### 10.5 对我们 seed 的含义
- 我们要的是 10¹³ 处 **~10⁶ 精度** 的 ψ 锚（room slack ~3×10⁶）；
- #6706 在 10¹² 做到 5×10⁵，**精度够用**，但载体 216 MiB；
- 把 A 从 10¹² 改到 10¹³ **不会变小**（项数同阶，整数更长）；
- **不能把「移植 #6706」当作单文件 seed 路线。**

### 10.6 修正后的选项
| 选项 | 判定 |
|------|------|
| A. #6706 单文件化 | **否**（108× 缺口，信息熵下限也超） |
| B. 分片核验 #7514 | 等平台，不可控 |
| C. 更轻的 seed（显式公式/零点表） | 数据量需单独评估；#7586 对 T~10⁸ 判死 |
| D. 转 θ 路线 | 证书形态未证伪，**待评估** |
| E. release 本 lease | 避免 d93fefa 式空转 |

**建议：停止把 #6706 当 seed 路径；下一步做 D（θ 路线可行性）或 E。**


**已公开**：否定结果报告 → [#7514 comment](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7514#issuecomment-7407945377)（2026-12-04）。
