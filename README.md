# goldbach-atlas — Goldbach 攻坚档案库

> 本地只读归档 · 建立于 2026-12-10 · **无 git remote，禁止推送**
>
> 性质：**研究档案（research archive），不是可提交的完成证明**。b12 主档案保留一条
> 未证假设 `X_weak`，并明确标注若干未形式化的工程块与旧线 sorry。

## 这是什么

goldbach-atlas 把 2026-12-04 至 2026-12-10 期间 Goldbach 攻坚中**值得续跑**的成果、
数据、脚本、报告与碰壁题素材集中到一个本地 git 仓库，便于：

1. 冻结当前最好状态（0-sorry 结构层 + 精确缺口陈述 + 数值证据）；
2. 墙破后从明确的 sorry/文件位置继续，而不是从聊天记录里翻找；
3. 把已经判死或卡在合规载体上的题归档到 `parked/`，避免重复投入。

**本仓库不声称证明 Goldbach 猜想，也不声称 b12 冻结题面已证。** 详见
[`b12/README.md`](b12/README.md) 第 0 节与第 9 节。

## 目录总览

```text
goldbach-atlas/
├── README.md                  # 本文件：总览、续跑入口、安全边界
├── NOTICE.md                  # 许可与归属（我方许可待定；社区模块 Apache-2.0）
├── b12/                       # 主档案：L-goldbach-b12-secondary-vaughan-bilateral
│   ├── README.md              # 冻结题面、笔误勘误、证明链、X_weak、数据、续跑指南
│   ├── lean/                  # 25 个 Lean 文件（B12*.lean + Check + RhZetaZeroSum/M3SumSqSub）
│   ├── numerics/              # 火花数值与 fiberL2/typ 数据
│   │   ├── spark_numeric/     # 46 个文件（exp1–exp9 脚本/json/log）
│   │   ├── fiberL2_num/       # 25 个文件；ammo/ 含 9 个社区 Lean 模块
│   │   └── typ_prework/       # 10 个文件（typ_scan/typ_sweep + ROUTE_VERDICT + AMMO_GAP_CHECK）
│   └── reports/               # 21 个文件（COORD/FINAL/VERDICT/INBOX/PROGRESS + 14 份火花报告）
├── parked/                    # 碰壁题档案（只存档，不表示最终数学结论）
│   ├── README.md              # 已确认 3 题 + 待用户确认候选
│   ├── 2ad0eab4/              # AP Λ 高窗 POC（2 个文件）
│   ├── w11b/                  # Route B W11b/c445 单侧 ψ 证书（12 个文件）
│   └── tgt/                   # 阈值拼接工具 TGT 文档（1 个文件）
├── tools/                     # goldbach_official.py（平台 CLI，1 个文件）
└── vendor/                    # 17 个社区 Apache-2.0 模块 + NOTICE.md
```

素材文件合计 **160 个**（不含本仓库新增的说明/忽略文件），约 **7.7 MB**。
所有 Lean/数据/报告均从原路径**逐字节复制**（已用 `cmp`/sha256 核对，未改原件）。

## b12 一句话状态

冻结题面 `B12SecondaryVaughanBilateral` 已化到 `G = o(n)`（`F_bilat = G − F_mixed`，
`F_mixed = o(n)` 由社区 Mixed 模块证明）。结构层（四块分解、补集恒等式、碰撞对合、
计数链、Cauchy–Schwarz 装配）为 **0 sorry**；主链唯一解析缺口是 **`X_weak`**
（每纤维 Möbius 和的幂次相消）。`G = SL + FS − SS + LL` 中三短块尚未形式化
（SS 轻改可期；SL/FS 需新预算），`LL` 即 Chowla 核，也就是 `X_weak`。
`B12FiberL2` 链与 `B12Bilateral` 装配之间**没有 Lean 桥**。

关键数字：`Σcard² = n^{1.8+o(1)}`（`≤ 4τ(n)n^{1.8}`）；真实 μ 的 `E2/Q2 ~ n^{−0.806}`；
allplus 对弱横杆 `n^{1.8}/ln²` 的违例为 **72–246×**（n=1024…262144）；交叉点
`n = 332105`。详见 [`b12/README.md`](b12/README.md) 第 5 节。

## parked 一句话

- **Route B W11b / c445**：`[10^13,10^14]` 单侧 `ψ(x)−x ≤ 0.94√x`。roomCheck 数学 POC
  68/68 通过，但纯仿写 W11b 需约 `1.45×10^7` 细步；同类 W11b 证书目录 216.48 MiB /
  921 文件，对 2 MiB 单文件上限需 108× 压缩 → **无合规单文件载体**；本地 release
  说明草稿日期 2026-12-05，平台 lease 状态以平台为准。
- **2ad0eab4**：奇合数模 `q∈[3,52]`、`n∈(10^11,10^12]` 的 AP Λ 误差 `≤4√n`。
  POC 230 类 × 3 个 n 全过（MAX ratio 0.1824），但路径 A 缺 `fd1bfeefe`（0 accepted），
  路径 B 证书 ≥59 MiB vs 8 MiB 整包上限 → **exhausted**，已 release。
- **TGT 阈值拼接工具**：文档称 Lean 实现编译 exit 0，但 Umou 审计称上游查无
  `ThresholdGluing.lean`；本地无源码入库，**出处待核**。

其余从 `research_local/` 扫到的候选（TASK_7aeb、TASK_f6cbb、Umou 审计等）列在
[`parked/README.md`](parked/README.md) 的“待用户确认”表，未擅自归档。

## 未来续跑入口

1. **先读** [`b12/README.md`](b12/README.md)：冻结题面、笔误勘误、X_weak 精确陈述、
   文件/sorry 台账、四块状态、验证命令。
2. **续跑顺序**（摘要；细节见 b12/README 第 7 节）：
   - 修本地冻结文件 `B12SecondaryVaughanBilateral.lean:36` 的一词笔误
     （第二个 `trunc M` → `trunc mangoldt`，以平台与 Mixed:3894 为准）；
   - 冻结 `X_weak`，证明 `X_weak ⇒ B12FiberL2.fiberL2_offdiag_gap`；
   - 新建 `B12FiberBridge.lean`，把 fiberL2 链接到 `B12Bilateral.G`/`longLongPair`
     （当前无任何 import 桥）；
   - 依次收三短块：SS 优先（Mixed 短原子引擎轻改），SL/FS 需新预算；
   - 每件 0-sorry 落盘并跑 `#print axioms`（标准三公理）。
3. **验证环境**：`goldbach-work/lean`，toolchain `leanprover/lean4:v4.36.0`；
   命令见 b12/README 第 7.3 节。档案副本是 2026-12-10 快照，验证时请用临时副本，
   不要覆盖仍在推进的工作树。

## 安全与许可边界

- **无密钥/令牌/租约凭据入库**：建库后已按任务指定的敏感词模式（以 sk 开头的密钥、
  租约 token、认证 token 三类）全仓扫描，**0 命中**；另按 43 字符 token / Bearer
  模式精扫，命中的均为 Lean 标识符与 commit hash，不是凭据。`report_lease.json`、
  `renew_*.out`、`report_renew*.log` 等均未复制。
- **无远端**：本仓库仅本地 `git init` + initial commit；未 `git remote add`，未 push。
- **许可**：我方 Lean 文件、报告、脚本、数据的许可**待定**（见 `NOTICE.md`）；
  社区模块按 Apache-2.0 归置并在 `vendor/NOTICE.md` 逐文件列出出处与 credits。
  引用/再分发前请先核对上游许可与文件头。
- **引用纪律**：档案中的数值结论是经验扫描/脚本输出，不是形式化定理；引用时请连同
  “经验/未证”标注一起引用。
