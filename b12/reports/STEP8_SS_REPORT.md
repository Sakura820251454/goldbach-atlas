# STEP8-SS 阶段报告：`shortShortPair` 预算界（第一轮）

日期：2026-12-11（系统时钟）
性质：worktree 隔离施工；未改任何既有 Lean 文件；未联网；未调平台 API；未提交。
交付文件：`goldbach-work/.claude/worktrees/b12-ss-step8/lean/Conjectures/Goldbach/B12ShortShortBudget.lean`（**新文件，234 行**）
主树状态：`goldbach-work/lean/` **零改动**（编译用临时拷贝 `Step8SSTemp.lean` / `Step8SSAxiomsTemp.lean` 已删除，无 olean 残留）。

## 0. 一句话结论

**第一轮目标超额完成：SS 块主体关闭。** 纤维权重引理（KPI）与 `shortShortPair` 的定量界、`o(n)` 无条件界全部 0-sorry 落盘；六条定理 `#print axioms` 均为标准三公理（无 `sorryAx`）。SS 的 h1（`G_o_of_fourBlocks` 第一条假设）现已无条件可得，b12 剩余关键路径只余 SL/FS（短×长新预算）与 LL（66maer 决策门）。

## 1. 施工方式与环境

- `EnterWorktree` 对带 cwd 覆盖的子代理不可用（工具明确拒绝会改动父会话工作目录），改用等价的 `git worktree add -b worktree-b12-ss-step8 .claude/worktrees/b12-ss-step8 HEAD`（基于 `ea28ecca`），隔离目的相同。
- 仓库事实：`goldbach-work/lean/` 被 `.gitignore` 排除，worktree 内没有 Lean 源树与 `.lake`；故按任务书允许的降级方案：**worktree 写文件 → `cp` 到主树临时文件名 `Step8SSTemp.lean` → 主树 `lake env lean` 单文件编译 → 删除临时文件**。单文件模式不产 olean，`#print axioms` 通过在临时副本末尾追加命令、同次编译取得。
- 每次编译约 6 分钟（Mathlib/前沿模块 olean 载入占主导），本轮三次编译（探针名核、正文、axioms）共约 20 分钟墙钟。

## 2. 侦察结论（SS 的建模位置，含与模板的差异）

1. `shortShortPair` 定义：`B12BilateralShortStep.lean:127–134`（两条 `shortAtoms` 波和之积 × `phase(-n t)`，在 `(wide n B2cut Hcut)ᶜ` 上积分）。`shortAtoms = logItems n lo hi n` 按 `step ≤ bigStep` 切割（同文件 98–102）。四块恒等式与 h1 接口：同文件 418–420、486–496。
2. `norm_both_le`（`B12SecondaryVaughanMixed.lean:3602–3645`）的模板链是：`eq` 桥（`waves_integral_eq_pair`，Mixed:3558）→ `norm_pair_le`（Mixed:3330，双方 `step ∈ Icc 1 bigStep`、纤维权重和 ≤ W）→ `cost_sum_le`（Mixed:3386，`4T·log³·n^{127/128}`）。
3. **SS 的原子与 Mixed 的 `B12Actual.atoms` 不同**：Mixed 的 `atoms = logItems(…, S=Ucut) ⊔ items(…, shortFactor)`（多出 zeta/`shortFactor` 层，`fibre_bound` 因此要 `2T³·log`）；SS 的 lamWave 原子就是 `logItems n lo hi n`，权重为 `logWeight n (muN n) = lowMoebiusWeight(Ucut)·μ(s)·suffixLogIncrement`。
4. 因此 `B12TypeI.fibre_log_weight_le`（Mixed:1336）可直接取 `f = muN n, E = 1`（因为 `|μ|≤1`）。**火花 §6 期望的 `T³·logBudget` 实际可降到 `T²·logBudget`**——这是最终定量界比模板少两档 T（`T⁵` 而非 `T⁷`）的根源。
5. 另一个简化：`short_step_le` 直接给出 `step ≤ bigStep`（过滤条件），所以 SS 的 `norm_pair_le` 应用**不需要** `SBound`/`cap` 假设，`shortShortPair_o` 的无条件化也**不需要** `eventually_cover_bigStep`/`eventually_factor_steps`，只需 `eventually_width_bigStep` 与 `B12Scales.eventually_budget`。
6. 命名坑（已踩并绕开）：`DyadicMixedB3ShortStep.shortAtoms`（带 cap 参数的旧定义）与 `B12BilateralShort.shortAtoms` 同名，同时 `open` 两命名空间会产生 `Ambiguous term`；本文件全部显式限定为 `B12BilateralShort.shortAtoms`。下一轮写 SL/FS 时会再遇到。

## 3. 逐引理交付（全部 0-sorry，文件 `B12ShortShortBudget.lean`）

| # | 名称（行号） | 陈述 | 证明要点 |
|---|---|---|---|
| 1 | `ssWeight`（L29，def） | lamWave 原子权重 `logWeight n (muN n) i` | 命名/文档用 |
| 2 | `norm_muN_le_one`（L33） | `‖(muN n s : ℂ)‖ ≤ 1` | 分 `s ≤ n`；用 `ArithmeticFunction.abs_moebius_le_one` |
| 3 | **`short_fibre_log_weight_le`（L47）** | `Σ_{i ∈ shortAtoms n lo hi, step i.1 = u} ‖logWeight n (muN n) i‖ ≤ T²·logBudget n`（`0 < u ≤ bigStep n`、`T` 为除数上界） | `shortAtoms` 纤维 = `logItems n lo hi n` 纤维（`u ≤ bigStep` 使切割失效）；套 `B12TypeI.fibre_log_weight_le` 取 `f = muN n, E = 1` |
| 4 | `shortShortPair_eq_pair`（L80） | 积分定义 = `B12TwoWaves.pair`（两侧显式 `step / 后缀 j / upper` 与 `logWeight`） | `unfold shortShortPair` + `waves_integral_eq_pair` |
| 5 | **`norm_shortShortPair_le`（L93）** | `‖shortShortPair n‖ ≤ (4·K)·T⁵·logBudget⁵·n^{127/128}`（`65536 ≤ n`、`4·Hcut·bigStep ≤ n`、`1 ≤ T`、divisorBound） | 纤维权 `W1 = W2 = T²·logBudget`；`norm_pair_le` + `cost_sum_le`；`ring` 合成 |
| 6 | `norm_shortShortPair_le_T7`（L165） | `‖shortShortPair n‖ ≤ (4·K)·T⁷·logBudget⁵·n^{127/128}`（**火花 §6 目标形**） | 由 #5 单调放大 `T⁵ ≤ T⁷`（`T ≥ 1`） |
| 7 | **`shortShortPair_o`（L192）** | `∀ e>0, ∃N, ∀n≥N, Even n → ‖shortShortPair n‖ ≤ e·n`（evenness 未用） | #6 + `eventually_width_bigStep` + `B12Scales.eventually_budget (4K) e` + log/指数单调放大 |

目标核对：火花 §6 要求 `‖shortShortPair n‖ ≤ C·T⁷·log⁵·n^{127/128}` 或直接 `o(n)`——**两者都已给出**（C = 4K，K = `B12TwoWaves.K`）。

## 4. 编译与公理状态

- 命令：`cd goldbach-work/lean && lake env lean Conjectures/Goldbach/Step8SSTemp.lean`（临时拷贝自 worktree 交付文件）
- 结果：**exit 0，0 error，0 warning**（234 行全文；`sorry` 仅出现在文档注释 L7 的说明文字中，代码零 sorry）
- `#print axioms`（同文件追加命令后重编，exit 0）：

```
norm_muN_le_one              : [propext, Classical.choice, Quot.sound]
short_fibre_log_weight_le    : [propext, Classical.choice, Quot.sound]
shortShortPair_eq_pair       : [propext, Classical.choice, Quot.sound]
norm_shortShortPair_le       : [propext, Classical.choice, Quot.sound]
norm_shortShortPair_le_T7    : [propext, Classical.choice, Quot.sound]
shortShortPair_o             : [propext, Classical.choice, Quot.sound]
```

无 `sorryAx`、无额外公理。导入的 `B12BilateralShortStep` / Mixed 链本身为既有 0-sorry 模块。

## 5. SS 主体还差哪几步

**0 步。** SS 块所需的预算界（定量形 + `o(n)` 形）已经闭合，且 `shortShortPair_o` 的陈述与 `G_o_of_fourBlocks`（ShortStep:486）的 `h1`、`B12BilateralGrh.G_o_of_GRH` 的 `h1` 逐字一致，可直接接线。

唯一未做（且按纪律不应做）的是**把文件同步进主树**：`goldbach-work/lean/` 被 `.gitignore` 排除、主树要求零改动，故交付物只存在于 worktree。待总控批准后执行一行 `cp` 到 `goldbach-work/lean/Conjectures/Goldbach/B12ShortShortBudget.lean` 即可被主工程 import，并在 `G_o_of_fourBlocks` 调用处填 `B12ShortShortBudget.shortShortPair_o`。

## 6. 下一轮建议动作

1. **同步与接线（廉价）**：批准后复制文件进主树；在 `B12BilateralGrh` 或新装配文件里用 `shortShortPair_o` 替换 h1 假设（SL/FS/LL 仍留假设）。
2. **SL/FS 侦察（下一步主攻）**：`lamWave_split` 给出 `shortLeftFull = shortShortPair + (shortL × longR)`、`fullShortRight = shortShortPair + (longL × shortR)`（注意符号/顺序按定义核对）。SS 已闭意味着 SL/FS 的“短×短交叉项”已有界；剩余是**短×长**新预算。可先核对：短侧原子用本文 `short_fibre_log_weight_le`（W = T²·log），长侧无 `step ≤ bigStep` 约束，`norm_pair_le` 不适用；参考 `norm_single_le`（Mixed:3521，full Λ × short Lpart）的形态，但 SL/FS 的短侧是 lamWave 的 μ·log 原子而非 Lpart，需要同型的新纤维引理 + 短的预算。
3. **LL**：与 SS 独立；等 66maer 回复按动作 8 三选一（注意 exp10 探针已提示“小 gcd 且积 > n^{258/256}”层 C 不可忽略的缺口）。
4. **风险提示**：单文件编译约 6 分钟，迭代预算按此规划；写 SL/FS 时务必限定 `B12BilateralShort.shortAtoms`，否则与 `DyadicMixedB3ShortStep.shortAtoms` 歧义。

## 7. 卡点

无数学/工程卡点。两个已处置的工程约束记录在案：①子代理不能用 `EnterWorktree`（已用手工 `git worktree` 等价替代）；②`lean/` 为 gitignore 载荷目录，worktree 无源树与 `.lake`（已按任务书降级为“主树临时拷贝编译、编译后删除”，主树零残留）。

## 8. 文件清单

- 交付：`goldbach-work/.claude/worktrees/b12-ss-step8/lean/Conjectures/Goldbach/B12ShortShortBudget.lean`
- 台账：`research_local/audit/COORD_STEP8_20261211.md`（STEP8-SS-1 / STEP8-SS-2）
- 本报告：`research_local/audit/STEP8_SS_REPORT.md`
- 主树：无新增/修改（临时编译文件已删除）
