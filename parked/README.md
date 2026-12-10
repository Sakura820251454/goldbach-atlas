# parked — 碰壁题 / 已 release 题 / 工作树档案

> 2026-12-10 追加：按用户确认“全加”，在原有 3 题基础上新增 6 类
> （7aeb / f6cbb / umou / poc_a / bmor / worktrees）。
>
> 本目录只做**素材归档**，不代表对这些题的最终数学判决。状态按本地最后记录
> （2026-12-04 至 2026-12-08）摘录；引用前请回到平台/讨论区核对最新状态。
> 归档原则：只复制原件，不改写题面；每题的“卡点”均为本地报告的原话摘要。

## 1. 总表（每题一行）

| # | 题名 | 状态 | 卡点一句话 | 素材目录 | 是否碰壁 |
|---:|---|---|---|---|---|
| 1 | **Route B W11b / `L-goldbach-cut-c445b93e5ccf44f59a402485`**：`[10^13,10^14]` 单侧 `ψ(x)−x ≤ 0.94√x` | 归档/放弃单文件路线（本地 release 说明草稿 2026-12-05；平台 lease 状态待核） | roomCheck 数学 POC 68/68 通过，但纯仿写 W11b 需 ~**1.45×10^7** 细步；同类证书目录 **216.48 MiB / 921 文件**，对 2 MiB 单文件 + 8 MiB 整包需 **108×** 压缩 | [`w11b/`](w11b/)（12 文件） | **碰壁**（合规载体） |
| 2 | **`L-goldbach-cut-2ad0eab4fc1ead57a1ac07f4`**：奇合数 `q∈[3,52]`，`n∈(10^11,10^12]`，AP Λ 误差 `≤4√n` | released/exhausted（2026-12-08） | 路径 A 缺 `fd1bfeefe`（**0 accepted**）；路径 B 证书外推 **≥59 MiB** vs 8 MiB 整包；POC 230 类 × 3n 全过（MAX ratio **0.1824**） | [`2ad0eab4/`](2ad0eab4/)（2 文件） | **碰壁**（证书体量） |
| 3 | **TGT / 阈值拼接工具**（Threshold-Gluing Toolkit） | 工具文档；出处待核 | 文档称 Lean 实现 `exit 0`，但 Umou 审计称上游**查无** `ThresholdGluing.lean`；`audit_of_goldbach` 只是“Goldbach ⇒ audit”的真空推论，不能当证 Goldbach | [`tgt/`](tgt/)（1 文件） | **碰壁/存疑**（出处） |
| 4 | **`L-goldbach-cut-7aebf8488cf942446345e284`**：`q≡2 (mod 4)` 层 `[1e11,1e12]`，`4√n+log n` | 未证、未提交（任务骨架 1 sorry） | 高窗奇模行证书只到 `[8e9,1e10]`；9e11 宽是低窗 ~450×，体积远超 2 MiB；需 905e 型网格扩展或零表输入 | [`7aeb/`](7aeb/)（9 文件） | **碰壁**（高窗行证书/体积） |
| 5 | **`L-goldbach-cut-f6cbb0302d163f2812cd76cc`**：ψ 下侧 `[10^14,10^19]`，`x−ψ(x) ≤ 0.94√x` | 未证、未提交（任务骨架 1 sorry + 公理草稿 0 sorry） | #7999 受信公理未合入；Bonn 段界 Lean 化撞 2 MiB；`1e16–1e19` 数值裕度仅 **0.012** | [`f6cbb/`](f6cbb/)（4 文件） | **碰壁**（公理/单文件载体） |
| 6 | **Umou 投影/RegB 形式化归约审计**（`L-goldbach-arc-minor-saving` / red2） | 审计完成；上游快照 commit `b49dff0` | 宣称层不可信（11 模块 5991 行中 5 模块 2426 行不存在）；代码层 6 模块 3565 行真、0 sorry；b12 不对口；Umou 不等式以假设字段存在未证 | [`umou/`](umou/)（3 文件；整仓未收） | **审计否证/不对口**（非直接碰壁） |
| 7 | **POC-A 首胜 A1**：`L-goldbach-moving-binary-radix-sparse-digital-exceptions` | POC 成功；Lean 主文件 2 条素性 sorry | `bad=0`（k=4..12，`unk=0`）；但“空集”等价于每个 n 的两素数分解 = Goldbach 型开放问题；密度嵌入障碍 `δ(b)=Θ(1/b²)` | [`poc_a/`](poc_a/)（55 文件） | **成功件（非碰壁）**；Lean 未闭合 |
| 8 | **BMOR 族**（Task905e/bffb/d919/5a10/c1e9 等低窗行证书 + 337d/6fbd/af958/23b8/9735/aed3 helpers） | 已接受低窗任务族 | 大证书 ~8 MB；是 2ad0eab4/7aeb 的上游依赖；7aeb 的碰壁点是“把行证书从 1e10 推到 1e12”，不是族内低窗证明 | [`bmor/`](bmor/)（1 文件，指针） | **非独立碰壁题**（依赖指针） |
| 9 | **工作树快照**：mertens / liouville / proofmesh / lean_work | 混合状态（研究/配置/单文件） | 只收 README/索引/关键小文件；大证书、`.olean`、`.pkl`、`.bak`、lease/token 文件一律不收 | [`worktrees/`](worktrees/)（21 文件） | **目录级归档**（非单题） |

## 2. 原有 3 题细节

### 2.1 Route B W11b（roomCheck 路线）

- 文档：`w11b/ROUTE_B_w11b_architecture.md`（323 行，2026-12-04）。核心：
  `roomCheckUp/Lo` 细步宽度 `span = O(√a)`（不是 196608）；`span·H=196608`；
  可行性条件 `span ≤ 0.94√a`；本区间步数
  `N = ∫_{1e13}^{1e14} da/(0.94√a) ≈ 1.45×10^7`。
- POC：`poc/room_poc.py`，窗口 `[1e13,1e13+2e7]`，`frac=0.1` 时 **68/68**
  `room_approx` 通过；满宽 `frac=1.0` 时 `u_approx ≤ u_max`，`slack_u≈1170`。
- 体积判定：同类 W11b 证书目录 **216.48 MiB / 921 文件**（最大单模块
  `NumericTables.lean` 8.59 MB）；对 2 MiB 单文件上限需 **108×** 压缩；
  #6706 单文件化信息熵下界也超。
- Lean 现状：`w11b/Taskc445b93e5ccf44f59a402485.lean`（311 行），唯一 sorry =
  `row_bounds_D12_covering`；`RELEASE_NOTE_c445.md` 为本地 release 说明草稿。
- 来源更正：该题素材不在 `research_local/`，实际在
  `D:\AIproject\goldbach\archive_c445_20261205\`（`research/`、`poc/`、`backup_c445/`、
  `drafts/`）；本档案按“扫到什么收什么”收录 12 件。

### 2.2 2ad0eab4（POC 包）

- 文档：`2ad0eab4/TASK_2ad0eab4_poc.md`（169 行）+ `COORD_reply_2ad0eab4.md`
  （release 回复，2026-12-08）。
- POC2 全类：B=8M 降内存版，125000 块，22167s，exit 0，`ALL_OK`；
  230 类 `(q,a)` × 3 个 n 全部通过；MAX ratio `0.1824`（worst: n=1e11+1, q=49, a=10,
  err=−2.307e5, φ=42）。
- 体积：同 step=393216 方案 589 MB；step∝√n @1e11 为 186 MB、@1e12 为 59 MB；
  2 MiB / 8 MiB 上限 → 不可行。
- 父题 BMOR：`n/(840 log n)` 在 n=1e11 比 `4√n` 大 3.7×，n=1e12 大 10.8×。

### 2.3 TGT（阈值拼接工具）

- 文档：`tgt/TOOL_ThresholdGluing.md`（111 行）。部件：`ExplicitBound P`、
  组合子（`and/weaken/enlarge/maxBound`）、主定理 `audit_of_goldbach`。
- 风险：Umou 审计明确写 “`ProbeTarget.lean`/`ThresholdGluing.lean` 上游查无”；
  本档案只存文档，不把 TGT 当作已验证工具。若用户能提供原 Lean 文件，应补入并复核。

## 3. 新增 6 类要点

### 3.1 7aeb（BMOR q≡2 mod 4）

- 题面：`q≡2 (mod 4)` 层、`[1e11,1e12]`、`|ψ(n;q,a)−n/φ(q)| ≤ 4√n+log n`。
- 归约：`q=2m`，用 `Task337d615f` 的 `|S(2m)−S(m)|≤log n`；`φ(2m)=φ(m)`；
  只剩奇模 `m≤52` 的高窗 `4√n`。
- 卡点：高窗行证书缺失；`905e/bffb` 只盖 `[8e9,1e10]`。详见 `7aeb/README.md`。

### 3.2 f6cbb（ψ 下侧）

- 题面：`[1e14,1e19]`，`x−ψ(x) ≤ 0.94√x`；Bonn 数值全覆盖，
  `[1e16,1e19]` 裕度仅 0.012。
- 路径：#7999 公理合入后 15 行草稿可交；否则 Bonn 段界 Lean 化撞 2 MiB。
- 详见 `f6cbb/README.md`。

### 3.3 umou（审计否证）

- 三档：宣称层不可信（缺失 2426 行）；代码层 6 模块 3565 行真、0 sorry；
  b12 效用“真但不对口”，Umou 不等式以假设字段存在未证。
- 整仓（含 PDF/docs）未复制；上游 commit `b49dff0`。详见 `umou/README.md`。

### 3.4 poc_a（POC-A 成功件）

- `bad=0`（k=4..12，`unk=0`）；k=13/14 仅少量 unk；主 Lean 文件 854 行，
  2 条素性 sorry。
- 主文件只 import Mathlib；`poc_a/` 其余 Lean 依赖外部 Goldbach 模块，未随档。
- 排除 `renew_report_loop.py`、`report_renew.log`（安全）。详见 `poc_a/README.md`。

### 3.5 bmor（依赖指针）

- 只放索引，不复制 ~8 MB 行证书；大件路径与角色见 `bmor/README.md`。
- 明确：**非独立碰壁题**，是 2ad0eab4/7aeb 的上游低窗依赖。

### 3.6 worktrees（工作树快照）

- mertens：TASK 文档 2 + 桥接 Lean 5 + 小任务 Lean 5 + 构建脚本 4（16 文件）；
- liouville：2 个关键小桥接件；
- proofmesh：**只写安全说明**，`token` 与 `meta.json` 均未收；
- lean_work：唯一文件是 f6cbb 骨架，已转存 `../f6cbb/`。
- 详见 `worktrees/README.md`。

## 4. 目录索引

```text
parked/
├── README.md                  # 本文件（9 项总表）
├── 2ad0eab4/ (2)              TASK_2ad0eab4_poc.md + COORD_reply_2ad0eab4.md
├── w11b/ (12)                 W11b 架构、c445 Lean、POC 脚本、release 草稿
├── tgt/ (1)                   TOOL_ThresholdGluing.md
├── 7aeb/ (9)                  TASK 文档 + 7 个相关小 Lean + README
├── f6cbb/ (4)                 TASK 文档 + 公理草稿 + 任务骨架 + README
├── umou/ (3)                  AUDIT_REPORT + 上游 README + 本档案 README
├── poc_a/ (55)                主 Lean + 10 个 poc_a Lean + 5 md + 3 json/sh + 35 日志 + README
├── bmor/ (1)                  依赖指针 README（大件未收）
└── worktrees/ (21)            README + mertens 16 + liouville 2 + proofmesh 1 + lean_work 1
```

## 5. 安全说明

- 未复制任何 `token`、`report_lease.json`、`goldbach-lease-*.json`、
  `report_renew*.log`、`renew_*.out` 文件；
- `poc_a/renew_report_loop.py`、`poc_a/report_renew.log`、
  `proofmesh/token`、`proofmesh/meta.json`、
  `mertens/goldbach-lease-b0825-released.json` 均有意排除；
- 文档中可以出现 `token`/`lease` 字样（用于说明），但**不得有凭据值**；
  建库扫描结果见根 `README.md` 与最终交付报告。
