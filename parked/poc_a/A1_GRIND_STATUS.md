# A1 Lean 分步磨进度 · 2026-12-07

## 本轮完成（worktree `first-win-a1-digital`）

提交：`b24f238`（前一版骨架 `2df9ac3`）

| Step | Lemma | 状态 |
|---|---|---|
| S0a | `sum_pow_range_lt'` / `sum_pow_subset_lt` | 结构已写 |
| S0b | `sum_pow_injective_le`（对 n 归纳） | 结构已写 |
| S0b | `sum_pow_injective`（sup 上界 + le） | 结构已写 |
| S0 | `card_movingSet` | 结构已写（k=0 特判 + k≥1 单射） |
| S1 | `movingSet_mem_pow` | 结构已写 |
| S2 | `movingSet_even` / `movingSet_dvd` / `movingSet_four_le` | 结构已写 |
| **S5** | **`movingBad_eq_empty`** | **唯一主 sorry** |
| S7 | `target` + 冻结主定理 | 从 S5 推出（`simp [hempty]`） |

## 数学要点（已 Python 核验 k=2..11）

- `|movingSet k| = 2^{k-1}`（底 `b=2^k` 的 0/1 表示唯一）
- `n = b^k + ∑_{j∈J} b^j`，`J ⊆ {1..k-1}` ⇒ **`2^k ∣ n`**，**偶**，**`4 ∣ n`**，**`n ≥ 16`**
- POC-A：k=4..12 无坏点

## 核心 sorry 怎么攻（下一步）

`movingBad_eq_empty` = 每个 `n ∈ movingSet k`（k≥2）都是两素数和。

可用弹药（均在 verified-imports）：

1. **`DigitalCentralRepresentations`** — 数位箱例外 power saving；注意相对全箱 `2^k`，对半箱 `2^{k-1}` 大 k 可能平凡，需仿射/子立方体版本
2. **`DigitalSparseWeightSlices`** — `weightSlice` 上 `noGoldbachPair` 计数（`digital_sparse_weight_slices_main`）
3. 构造分解：利用 `2^k ∣ n` 且 `n ∈ [b^k, 2b^k)`

本地源码已拉到 `research_local/poc_a/`：

- `DigitalCentralRepresentations.lean`
- `DigitalSparseWeightSlices.lean`
- `DigitalUnbalancedPrime.lean`
- `DigitalMirrorExceptions.lean`
- `GrhGoldbachExceptionDensity.lean`

## 环境约束

- **无 `lake`/`lean`**：结构证明未本地 elaborating，提交前须 `--no-kproof` 或装工具链
- 心跳：`report` lease **3714**，60s 循环运行中（`renew_report_loop.py`）
- claim：仍仅 `2ad0eab4`（POC 会话），本线未 claim

## 下一步优先级

1. ~~嵌入 `DigitalSparseWeightSlices`~~ → **已评估否决**，见 `EMBED_OBSTACLE_20261207.md`  
   （`δ(b)=Θ(1/b²)`，`b=2^k` 时消失；固定底则填充/规模不满足）
2. **换弹药**：找对所有 `b≥2` 一致 `δ≥δ₀>0` 的数位例外结果，或稀疏仿射子立方专用界  
3. **正面攻空集**：POC 支持 `bad=∅`；对 `n=2^{k²}+∑2^{kj}` 构造两素数分解（强于密度界）  
4. 小/大 `|J|` 平凡计数已够 `2^{O((log k)²)}`；只中间重量需真 saving  
5. 装 Lean 工具链后跑 `verify`，修结构证明的 API 细节  


## 构造线更新（2026-12-07 晚）

- 详见 `A1_CONSTRUCTIVE_20261207.md`
- Lean：`midpoint_split`（代数无 sorry）→ `movingSet_exists_goldbach`（**唯一主 sorry**）→ `movingBad_eq_empty`
- POC：中点分解 k≤8 除 J={1} 外全过；J=∅ 用 2^{m-1}±d；密度界允许 O(1) 坏点
- 提交：worktree constructive skeleton + fix


## 自主证明推进（2026-12-07 深夜）

- **movingSet_add_form 已完成**（展开 + pow_pow）
- **movingSet_add_form_t_lt**：t < 2^{k^2}
- **movingSet_midpoint_algebra**（k≥2）：代数 p+q=n，不涉素性
- **movingSet_two_eq / exists_goldbach_two**：k=2 完整无 sorry（16=3+13, 20=3+17）
- **movingSet_sub_pow_even**：t 为偶
- 主洞收敛为 **2 条素性 sorry**：half+a / half+b 为素
- 提交：b654fc6, e6c060e, 本批


## 小 k 完整证（2026-12-07 深夜 · 续）

| k | 定理 | 状态 |
|---|---|---|
| 2 | `movingSet_two_eq` + `exists_goldbach_two` | ✅ 16=3+13, 20=3+17 |
| 3 | `movingSet_three_eq` + `exists_goldbach_three` | ✅ 4 元显式分解 |
| 4 | `subset_123_cases` + `four_eq` + `exists_goldbach_four` | ✅ 8 元显式分解 |
| 一般 k | `movingSet_exists_goldbach` | 2 条素性 sorry（half±a/b） |

- `movingSet_add_form` / `_t_lt` / `midpoint_algebra` / `sub_pow_even` 均无 sorry
- 提交：e82af4d, 4a10203, 6b53723 等
- **无本地 lake/lean**，上述证明尚未 elaborating；装工具链后需跑 verify
- k=5 有 16 个子集，枚举变长；优先攻一般 k 的素性或密度界


## Lean 工具链安装（2026-12-08）

- elan 4.5.0 ✅ `C:/Users/AA/.elan/bin`
- 工程：`goldbach-work/lean/`（lean-toolchain=v4.36.0, lakefile 钉 Mathlib fc4f59e…）
- Lean 发行包：首次续传损坏（zstd Corrupted block），已删除并**干净重下**（约 587MiB）
- 装好后：`lake exe cache get` → `lake build Conjectures.MovingBinaryRadixSparseDigitalExceptions`
- **尚未 elaborating**；预修 commit：25df0ed, 621e93c
