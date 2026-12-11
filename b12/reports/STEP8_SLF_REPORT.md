# STEP8-SLF 阶段报告：`shortLeftFull` / `fullShortRight` 预算界（SL+FS 合并一轮）

日期：2026-12-11（系统时钟）
性质：worktree 隔离施工；未改任何既有 Lean 源文件；未联网；未调平台 API；未提交。
交付文件：`goldbach-work/.claude/worktrees/b12-slf-step8/lean/Conjectures/Goldbach/B12ShortLongBudget.lean`（**新文件，213 行**）
主树状态：`goldbach-work/lean/` **源文件零改动**（临时编译文件 `Step8SLFTemp.lean` / `Step8SLFAxiomsTemp.lean` 已删除，无临时 olean 残留；唯一新增是既有 SS 源文件的构建缓存，见 §4）。

## 0. 一句话结论

**一轮完成，SL/FS 主体关闭。** 桥（SL/FS 各一）、通用单侧定量界、两条无条件 `o(n)` 全部 0-sorry 落盘；六条定理 `#print axioms` 均为标准三公理（无 `sorryAx`）。`G_o_of_fourBlocks` / `B12BilateralGrh.G_o_of_GRH` 的 h2/h3 现已无条件可得，陈述逐字一致，接线为一行。SL/FS 落地后 b12 剩余关键路径只余 LL（`hLong` / 66maer 决策门）。

## 1. 施工方式与环境

- `git worktree add -b worktree-b12-slf-step8 .claude/worktrees/b12-slf-step8 HEAD`（基于 `ea28ecca`）；worktree 内无 lean 源树（`lean/` 被 gitignore），故交付文件单独放置于 worktree 的 `lean/Conjectures/Goldbach/`。
- 主树编译采用 SS 轮同款降级方案：**worktree 写文件 → `cp` 到主树 `Step8SLFTemp.lean` → `lake env lean` → 通过后删除**。
- 前置缺口与处置：SS 文件虽已在主树，但只有源、无 olean（上轮是单文件校验），无法被 `import`。本轮先执行 `lake build Conjectures.Goldbach.B12ShortShortBudget`（**1m11s，其中该模块本体 21s**；Mathlib/前沿 olean 已全缓存），生成 SS olean 后新文件才可 import。
- 本文件单次编译 **22–24s**（import 全缓存），比 SS 轮的约 6 分钟/次快一个量级；本轮共 2 次正文编译 + 1 次 axioms 编译，均通过。
- 命名坑（SS 轮登记）：全部短侧原子/权重显式限定 `B12BilateralShort.shortAtoms` / `B12TypeI.step` / `B12TypeI.upper` / `B12TypeI.logWeight` / `B12BilateralShort.muN`，未触发 `DyadicMixedB3ShortStep.shortAtoms` 歧义。

## 2. 逐引理交付（全部 0-sorry，文件 `B12ShortLongBudget.lean`，213 行）

| # | 名称（行号） | 陈述 | 证明要点 |
|---|---|---|---|
| 1 | `band_eq_lowBandCoefficient`（L47） | `(fun m => ↑(band n lo hi vonMangoldt m)) = fun m => ↑(lowBandCoefficient (Ucut n) lo hi m)` | 两者定义逐字同构（同 divisor filter、同 `lowMoebiusWeight`、`Λ = vonMangoldt`），`funext m; simp only [band, lowBandCoefficient]` 关闭；与 `norm_single_le`（Mixed:3543–3553）的 `rfl` 先例同源 |
| 2 | **`shortLeftFull_eq_pair`（L56）** | `shortLeftFull n = B12FiniteWaves.pair n (B1cut n) (B2cut n) (shortAtoms n (Ucut n) (B1cut n)) (fun i => step i.1) (fun i => i.2) (fun i => upper n i.1) (fun i => logWeight n (muN n) i)` | `unfold` 两侧 → `congr 1` → `funext t`；`Dset` 上 `lamWave_eq`(symm) 把全长侧 `lamWave(B1,B2)` 换成 `plainPolynomial(band … vonMangoldt)`，再用 #1 换成引擎的 `lowBandCoefficient`，`ring` 交换 `短和 × 多项式` 顺序；`Dset` 外两侧 indicator 均为 0 |
| 3 | **`fullShortRight_eq_pair`（L76）** | `fullShortRight n = pair n (Ucut n) (B1cut n) (shortAtoms n (B1cut n) (B2cut n)) …` | 同 #2；乘积顺序天然吻合引擎（多项式在前），`rw [band_eq_lowBandCoefficient]` 后目标已 rfl，无需换序 |
| 4 | **`norm_cross_le`（L102）** | 通用定量界（见下） | 单侧引擎 `B12FiniteWaves.norm_pair_le` + `W = T²`；详见 §3 |
| 5 | **`shortLeftFull_o`（L175）** | `∀ e>0, ∃N, ∀n≥N, Even n → ‖shortLeftFull n‖ ≤ e·n` | SL 实例 `(lo,hi,lo',hi') = (B1cut,B2cut,Ucut,B1cut)`；`eventually_width_bigStep` + `eventually_cover_bigStep` + `eventually_budget totalConstantB`；`cut_order.1` / `B1cut_le_n'` / `le_rfl` 出水 |
| 6 | **`fullShortRight_o`（L195）** | 同形，换 `fullShortRight`（h3） | FS 实例 `(Ucut,B1cut,B1cut,B2cut)`；`le_rfl` / `cut_order.2` / `B2cut_le_n'`；同一预算事件 |

`norm_cross_le` 精确陈述：

```lean
theorem norm_cross_le (n lo hi lo' hi' : ℕ) (hn : 65536 ≤ n)
    (hiN : hi' ≤ n) (hL : Ucut n ≤ lo) (hB : hi ≤ B2cut n)
    (width : 4 * Hcut n * bigStep n ≤ n)
    (cover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n)
    {T : ℝ} (T1 : 1 ≤ T)
    (divisorBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖B12FiniteWaves.pair n lo hi (B12BilateralShort.shortAtoms n lo' hi')
        (fun i => B12TypeI.step i.1) (fun i => i.2) (fun i => B12TypeI.upper n i.1)
        (fun i => B12TypeI.logWeight n (B12BilateralShort.muN n) i)‖ ≤
      B12Generic.totalConstantB * T ^ 7 * DyadicMixedB4EnergyTail.logBudget n ^ 7 *
        (n : ℝ) ^ (255 / 256 : ℝ)
```

## 3. 引擎匹配与合成（与 scope 侦察的对照结论）

- 使用的是 **单侧**引擎 `B12FiniteWaves.norm_pair_le`（Mixed:874–929），不是 SS 用的对称引擎 `B12TwoWaves.norm_pair_le`。全长 Λ 带只以 band 多项式的逐点系数界 `abs_lowBandCoefficient_le` 进入预算，长原子**从不展开为波**，因此没有“短×长预算”新解析内容。
- 短侧三个字段：
  - `steps`：`B12BilateralShort.short_step_le`（切割条件无附加 cap）；
  - `ends`：`le_rfl`（`B12TypeI.upper n i = n / step i` 为定义，引擎的 `upper` 参数直接传 `fun i => upper n i.1`）；
  - `weights`：**直接复用** `B12ShortShortBudget.short_fibre_log_weight_le`（主树 SS 文件 L47），`W = T²`（无需任何新纤维权引理；`μ` 因子免费、无 zeta/shortFactor 第二层）。
- 合成链：引擎给 `‖pair‖ ≤ T² · totalConstantB · finalScaleB n T`；`finalScaleB n T = T⁴·logBudget⁷·n^(255/256)`，故 `= totalConstantB·T⁶·logBudget⁷·n^(255/256)`；`T ≥ 1` 放大到 `T⁷`，与 `B12Scales.eventually_budget` 的 `C·T⁷·logBudget⁷·n^(255/256)` 逐字对齐。
- 与 `norm_single_le`（Mixed:3521）相比：band 侧同形；短侧原子集更简单（`logItems` 截 `step ≤ bigStep`，无 `B12Actual` 的 zeta/shortFactor 层）；纤维权 `2T³` → `T²`；**不需要** `SBound`/`cap`；`cover` 条件首次需要（SS 的对称引擎不需要），由 `eventually_cover_bigStep` 无条件给出。

## 4. 编译与公理状态

- 命令：`cd goldbach-work/lean && lake env lean Conjectures/Goldbach/Step8SLFTemp.lean`
- 结果：**exit 0，0 error，0 warning**（213 行全文；`sorry` 仅出现在文档注释 L17 的 "all sorry-free" 说明文字中，代码零 sorry）
- `#print axioms`（同文件追加命令后重编，exit 0）：

```
band_eq_lowBandCoefficient   : [propext, Classical.choice, Quot.sound]
shortLeftFull_eq_pair        : [propext, Classical.choice, Quot.sound]
fullShortRight_eq_pair       : [propext, Classical.choice, Quot.sound]
norm_cross_le                : [propext, Classical.choice, Quot.sound]
shortLeftFull_o              : [propext, Classical.choice, Quot.sound]
fullShortRight_o             : [propext, Classical.choice, Quot.sound]
```

无 `sorryAx`、无额外公理。导入链（`B12ShortShortBudget → B12BilateralShortStep → B12BilateralReduction → B12SecondaryVaughanMixed`）本身为既有 0-sorry 模块。

- 构建缓存披露：为 import SS 引理，本轮 `lake build Conjectures.Goldbach.B12ShortShortBudget` 在 `.lake/build/lib/lean/Conjectures/Goldbach/` 生成了 `B12ShortShortBudget.{olean,ilean,trace,olean.hash,ilean.hash}`。这是**既有主树源文件**的构建产物，非新增源文件；`lean/` 下源代码零改动。临时文件 `Step8SLFTemp.lean` / `Step8SLFAxiomsTemp.lean` 及其可能的 olean 均无残留。

## 5. h2/h3 精确可接入签名（评估，未修改任何既有文件）

本轮**未改动** `B12BilateralGrh.lean`、`B12BilateralShortStep.lean` 或任何四块装配文件。交付后，接入处所需的三条假设签名如下（均已在主树/交付文件中无条件可得）：

```lean
-- 交付文件 B12ShortLongBudget（namespace B12ShortLongBudget）
B12ShortLongBudget.shortLeftFull_o :
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖B12BilateralShort.shortLeftFull n‖ ≤ e * (n : ℝ)

B12ShortLongBudget.fullShortRight_o :
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖B12BilateralShort.fullShortRight n‖ ≤ e * (n : ℝ)

-- 既有 B12ShortShortBudget（h1 的现成件）
B12ShortShortBudget.shortShortPair_o :
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖B12BilateralShort.shortShortPair n‖ ≤ e * (n : ℝ)
```

- 与 `G_o_of_fourBlocks`（`B12BilateralShortStep.lean:486–496`）的 h1/h2/h3（L487–492）**逐字一致**。
- 与 `B12BilateralGrh.G_o_of_GRH`（`B12BilateralGrh.lean:71–83`）的 h1/h2/h3（L73–78）**逐字一致**（该文件 `open B12BilateralShort`，故 `shortLeftFull`/`fullShortRight` 同名同义）。
- 接线形态（后续轮、非本轮）：`G_o_of_GRH hGRH B12ShortShortBudget.shortShortPair_o B12ShortLongBudget.shortLeftFull_o B12ShortLongBudget.fullShortRight_o hLong`；`G_o_of_fourBlocks` 同理。四块中仅 `longLongPair`（h4/`hLong`，LL / 66maer 决策门）仍为假设。

## 6. 主树部署清单（由总控执行）

1. `cp goldbach-work/.claude/worktrees/b12-slf-step8/lean/Conjectures/Goldbach/B12ShortLongBudget.lean goldbach-work/lean/Conjectures/Goldbach/`
2. 确认 SS olean 在（本轮已构建；如缺失则 `lake build Conjectures.Goldbach.B12ShortShortBudget`）
3. `cd goldbach-work/lean && lake env lean Conjectures/Goldbach/B12ShortLongBudget.lean` —— 预期 exit 0、0 error、0 warning（约 22–25s）
4. 可选正式构建：`lake build Conjectures.Goldbach.B12ShortLongBudget`
5. axioms 复核：文件末尾追加六条 `#print axioms`（名称如 §4），预期均为 `[propext, Classical.choice, Quot.sound]`
6. （后续轮）在 `B12BilateralGrh.lean` 增加 `import Conjectures.Goldbach.B12ShortLongBudget` / `B12ShortShortBudget`，按 §5 填 h1/h2/h3；LL 仍留假设。

## 7. 剩余建议与风险

- **无数学/工程卡点。** SL/FS 属接线级工程，侦察判词（Mixed 单侧引擎现成、无需新纤维权）被施工完全验证。
- 后续只有 LL（`longLongPair` 的 `o(n)`，即 `LongCancel`/66maer 决策门）与总装接线；SS/SL/FS 三块均已无条件关闭。
- 量化档位：SL/FS 得到 `totalConstantB·T⁷·logBudget⁷·n^(255/256)`（引擎原生 `T⁶`），比 SS 的 `4K·T⁷·logBudget⁵·n^(127/128)` 的指数档更弱但形状对齐 `eventually_budget`，`o(n)` 充分；若后续想要更紧的定量形，可保留 `norm_cross_le` 原样并另证 `T⁶` 版本（不必要）。
- 风险提示（留给后续轮）：①`cover` 条件在本块首次进入预算，接线 `o` 定理时不要漏 `eventually_cover_bigStep`；②`B12ShortShortBudget` 的 olean 是 import 前提，主树清理时勿删；③所有短侧名字须限定 `B12BilateralShort`/`B12TypeI`，否则 `DyadicMixedB3ShortStep.shortAtoms` 歧义（SS 轮已登记）。

## 8. 文件清单

- 交付：`goldbach-work/.claude/worktrees/b12-slf-step8/lean/Conjectures/Goldbach/B12ShortLongBudget.lean`（213 行，worktree 分支 `worktree-b12-slf-step8`，未提交）
- 台账：`research_local/audit/COORD_STEP8_20261211.md`（STEP8-SLF-1 / STEP8-SLF-2 / STEP8-SLF-3）
- 本报告：`research_local/audit/STEP8_SLF_REPORT.md`
- 主树：Lean 源文件无新增/修改；临时编译文件已删除；SS 构建缓存（`.lake`）已生成并披露
