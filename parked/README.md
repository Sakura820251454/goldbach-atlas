# parked — 碰壁题 / 已 release 题档案

> 本目录只做**素材归档**，不代表对这些题的最终数学判决。状态按本地最后记录（2026-12-04
> 至 2026-12-08）摘录；引用前请回到平台/讨论区核对最新状态。
>
> 归档原则：只复制原件，不改写题面；每题的“卡点”均为本地报告的原话摘要。

## 1. 已确认归档（3 题）

| 题名 | 状态 | 卡点一句话 | 素材目录 |
|---|---|---|---|
| **Route B W11b / `L-goldbach-cut-c445b93e5ccf44f59a402485`**：`[10^13,10^14]` 单侧 `ψ(x)−x ≤ 0.94√x` | **归档/放弃单文件路线**（本地 release 说明草稿 2026-12-05，reason `no_feasible_single_file_certificate`；平台 lease 状态待核） | roomCheck 数学本身可过（POC 68/68，满宽 `w=⌊0.94√a⌋`，slack≈1170 @ a=1e13），但纯仿写 W11b 需约 **1.45×10^7** 个细步；同类 W11b 证书目录 **216.48 MiB / 921 文件**，对 **2 MiB 单文件 + 8 MiB 整包**上限需 **108×** 压缩；#6706 单文件化信息熵下界也超 | [`w11b/`](w11b/)（12 文件） |
| **`L-goldbach-cut-2ad0eab4fc1ead57a1ac07f4`**：奇合数 `q∈[3,52]`，`gcd(a,q)=1`，`n∈(10^11,10^12]`，`|Σ_{k≤n,k≡a(q)} Λ(k) − n/φ(q)| ≤ 4√n` | **released/exhausted**（2026-12-08） | 路径 A 数学通但缺 `fd1bfeefe`（**19 claims / 0 accepted**）；路径 B 证书外推 **≥59 MiB** vs 8 MiB 整包；POC 230 类 × 3 个 n 全过（`ALL_OK`，MAX ratio **0.1824**，余量 5.5×）——命题数值宽松，堵点是**证书编码体量**，不是数学 | [`2ad0eab4/`](2ad0eab4/)（2 文件） |
| **TGT / 阈值拼接工具（Threshold-Gluing Toolkit）** | **工具文档；出处待核** | 文档称 Lean 实现已编译 `exit 0`（`research/red2/audit/ThresholdGluing.lean`），核心是 `audit_of_goldbach : Goldbach ⇒ audit`（即 audit 是 Goldbach 的真空推论）；但 Umou 审计称上游**查无** `ThresholdGluing.lean`，本地也无源码入库。**不能把“证 audit”当作证 Goldbach** | [`tgt/`](tgt/)（1 文件） |

### 1.1 Route B W11b 细节（避免误读）

- 文档：`w11b/ROUTE_B_w11b_architecture.md`（323 行，2026-12-04）。核心结论：
  `roomCheckUp/Lo` 的细步宽度 `span = O(√a)`（不是 196608）；`span·H=196608`，
  `w=10 → span=3072`；可行性条件 `span ≤ 0.94√a`；
- 本区间步数：`N = ∫_{1e13}^{1e14} da/(0.94√a) ≈ 2.128·(1e7−3.162e6) ≈ 1.45×10^7`；
- POC：`poc/room_poc.py`，窗口 `[1e13, 1e13+2e7]`，`frac=0.1` 时 **68/68**
  `room_approx` 通过；满宽 `frac=1.0` 时 `u_approx ≤ u_max`，`slack_u≈1170`；
- 同目录另有 θ 路线评估（`THETA_route_evaluation.md`）：`ψ−θ ∈ [1.001,1.014]√x`
  已内核核验，充分条件 `θ(x)−x ≤ −0.074√x`，但全十年 cover 与 ψ 路线同阶，
  **仍无合规载体**；
- Lean 现状：`w11b/Taskc445b93e5ccf44f59a402485.lean`（311 行），已证 `RowBoundOne`
  归约/短窗转移/room 恒等，唯一 sorry = `row_bounds_D12_covering`；
- 说明：该题素材不在 `research_local/`，实际位于
  `D:\AIproject\goldbach\archive_c445_20261205\`（`research/`、`poc/`、`backup_c445/`、
  `drafts/`）。本档案按“扫到什么收什么”收录。

### 1.2 2ad0eab4 细节

- 文档：`2ad0eab4/TASK_2ad0eab4_poc.md`（169 行）+ `2ad0eab4/COORD_reply_2ad0eab4.md`
  （release 回复，2026-12-08）；
- POC2 全类结果：B=8M 降内存版，125000 块，22167s，exit 0，`ALL_OK`；
  230 类 `(q,a)` × 3 个 n 全部通过 `|E| ≤ 4√n`；
  MAX ratio `0.1824`（worst: n=1e11+1, q=49, a=10, err=−2.307e5, φ=42）；
- 体积：同 step=393216 方案 589 MB；step∝√n @1e11 为 186 MB、@1e12 为 59 MB；
  2 MiB 单文件 / 8 MiB 整包上限 → 不可行；
- 父题 BMOR 不可用：`n/(840 log n)` 在 n=1e11 比 `4√n` 大 3.7×，n=1e12 大 10.8×。

### 1.3 TGT 细节

- 文档：`tgt/TOOL_ThresholdGluing.md`（111 行）。三个部件：
  `ExplicitBound P`、组合子（`and/weaken/enlarge/maxBound`）、主定理
  `audit_of_goldbach`；
- 文档自述“这是第二个工具，与 Umou 恒等式互补；Umou 判定上界型路线不可能，
  TGT 给出唯一可能闭合 audit 的装配形状”；
- 风险：Umou 审计（`research_local/umou_audit/AUDIT_REPORT_20261209.md`）明确写
  “ProbeTarget.lean/ThresholdGluing.lean 上游查无”；因此本档案只存文档，
  **不把 TGT 当作已验证工具**。若用户能提供原 Lean 文件，应补入并重新核对。

## 2. 待用户确认的候选（从 `research_local/` 扫描）

以下条目**未复制**进本仓库，仅列清单待用户拍板是否归档。判断依据是文件名/摘要，
未做独立数学复核。

| 题名/文档 | 状态（本地记录） | 卡点一句话 | 素材/来源 |
|---|---|---|---|
| `TASK_7aeb_bmor_q2mod4.md` — `q≡2 (mod 4)` 层 `[1e11,1e12]`，界 `4√n+log n` | 未归档（任务文档） | 高段 `odd_high` 无现成证书；905e/bffb 行证书只盖 `[8e9,1e10]`；9e11 宽，体积可能远超 2 MiB，需稀疏化或换路线 | `D:\AIproject\goldbach\research_local\TASK_7aeb_bmor_q2mod4.md` |
| `TASK_f6cbb_psi_lower.md` — ψ 下侧 `[1e14,1e19]`，`x−ψ(x) ≤ 0.94√x` | 未归档（任务文档） | 依赖 #7999 受信公理合入（合入后 15 行可交）；Bonn 段界 Lean 化与 c445 同型 2 MiB 问题；`1e16–1e19` 裕度仅 `0.012` | `D:\AIproject\goldbach\research_local\TASK_f6cbb_psi_lower.md` |
| `umou_audit/AUDIT_REPORT_20261209.md` — Umou 仓库真伪审计 | 审计完成，未归档 | 宣称层不可信（11 模块 5991 行中 5 模块 2426 行不存在）；代码层 6 模块 3565 行真、0 sorry；b12 效用“真但不对口”，Umou 不等式以假设字段存在未证 | `D:\AIproject\goldbach\research_local\umou_audit\` |
| `poc_a/` + `MovingBinaryRadixSparseDigitalExceptions.lean` — POC-A 首胜 A1 | **成功件，未归档** | 不是碰壁题；若需要“首胜 POC 档案”请用户确认 | `research_local/poc_a/`、`goldbach-work/lean/Conjectures/Goldbach/MovingBinaryRadixSparseDigitalExceptions.lean` |
| `bmor/` 任务族（Task905e/bffb/d919/5a10/c1e9 等） | 已完成低窗任务族，未归档 | 是 2ad0eab4/TASK_7aeb 的上游依赖，不是独立碰壁题 | `research_local/bmor/` |
| `mertens/`、`liouville/`、`proofmesh/`、`lean_work/` | 工作树/中间态，未归档 | 未发现明确的“碰壁题”结论；多为进行中或已完成但未整理 | `research_local/` 对应目录 |

> 未纳入的还有：`ERDOS_WHITELIST_*`、`FLASH_WHITELIST_*`、`FIRST_WIN_*`、
> `tasks20.json`、`gaps_new.json` 等选题/平台数据。它们不是题解素材，且部分体积大，
> 本次未收。

## 3. 目录索引

```text
parked/
├── README.md                  # 本文件
├── 2ad0eab4/
│   ├── TASK_2ad0eab4_poc.md       # 题面 + POC1/POC2 全记录（169 行）
│   └── COORD_reply_2ad0eab4.md    # release 回复（2026-12-08）
├── w11b/
│   ├── ROUTE_B_w11b_architecture.md   # 核心：W11b 架构 + 1.45e7 步 + 体积判定（323 行）
│   ├── REPORT_feasibility_c445b93e_draft.md
│   ├── THETA_route_evaluation.md      # θ 路线评估
│   ├── THETA_truth_bonn.txt           # Bonn ψ 真值表
│   ├── Taskc445b93e5ccf44f59a402485.lean  # 311 行，唯一 sorry row_bounds_D12_covering
│   ├── RELEASE_NOTE_c445.md
│   ├── SUBMIT_RUNBOOK.md
│   ├── Taskc445_thin_axiom_draft.lean
│   ├── room_poc.py                    # roomCheck POC：68/68
│   ├── microbox_size.py
│   ├── lehmer_pi.py
│   └── steps_1e13_2e7.tsv
└── tgt/
    └── TOOL_ThresholdGluing.md        # TGT 文档（111 行）
```
