# goldbach-atlas — Goldbach 攻坚档案库

> 本地研究归档 · 建立于 2026-12-10 · 本会话**未添加 remote、未 push**；
> 当前工作区存在**外部配置**的 `origin`（由总控添加，推送由总控执行）。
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
├── parked/                    # 碰壁题/成功件/工作树档案（只存档，不表示最终数学结论）
│   ├── README.md              # 9 项总表：题名/状态/卡点/素材/是否碰壁
│   ├── 2ad0eab4/ (2)          # AP Λ 高窗 POC
│   ├── w11b/ (12)             # Route B W11b/c445 单侧 ψ 证书
│   ├── tgt/ (1)               # 阈值拼接工具 TGT 文档
│   ├── 7aeb/ (9)              # BMOR q≡2 mod 4 高窗层
│   ├── f6cbb/ (4)             # ψ 下侧 [1e14,1e19]
│   ├── umou/ (3)              # Umou 形式化归约审计
│   ├── poc_a/ (55)            # POC-A 首胜 A1（moving binary radix）
│   ├── bmor/ (1)              # BMOR 族依赖指针（大件未收）
│   └── worktrees/ (21)        # mertens/liouville/proofmesh/lean_work 关键小文件
├── tools/                     # goldbach_official.py（平台 CLI，1 个文件）
└── vendor/                    # 17 个社区 Apache-2.0 模块 + NOTICE.md
```

素材文件合计 **245 个**（不含 15 个说明/忽略文件；tracked 总数 260），
工作树约 **13 MB**（另加 `.git` 对象）。所有 Lean/数据/报告均从原路径**逐字节复制**
（已用 `cmp`/sha256 核对，未改原件）。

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

- **7aeb**：BMOR `q≡2 (mod 4)` 层 `[1e11,1e12]`、`4√n+log n`。高窗奇模行证书只到
  `[8e9,1e10]`，9e11 宽 vs 2 MiB → **碰壁（高窗证书/体积）**。
- **f6cbb**：ψ 下侧 `[1e14,1e19]`、`0.94√x`。#7999 公理未合入；Bonn 段界 Lean 化撞
  2 MiB；`1e16–1e19` 数值裕度仅 0.012 → **碰壁（公理/载体）**。
- **umou**：Umou 投影/RegB 形式化归约审计。宣称层缺 5/11 模块 2426 行；代码层
  6 模块 3565 行真、0 sorry；b12 不对口，Umou 不等式未证 → **审计否证/不对口**。
- **poc_a**：POC-A 首胜 A1 `bad=0`（k=4..12，`unk=0`）；Lean 仍有 2 条素性 sorry，
  “空集”等价于 Goldbach 型开放问题 → **成功件（非碰壁），Lean 未闭合**。
- **bmor**：BMOR 族低窗行证书依赖指针（~8 MB 大件未收）→ **非独立碰壁题**。
- **worktrees**：mertens/liouville/proofmesh/lean_work 只收关键小文件；
  `proofmesh/token` 等凭据文件一律未收 → **目录级归档（非单题）**。

九类均已按用户确认“全加”归档；逐项状态/卡点/素材与排除理由见
[`parked/README.md`](parked/README.md)。

## 未来续跑入口

1. **先读** [`b12/README.md`](b12/README.md)：冻结题面、笔误勘误、X_weak 精确陈述、
   文件/sorry 台账、四块状态、验证命令。
2. **续跑顺序**（摘要；细节见 b12/README 第 7 节）：
   - 确认冻结文件 `B12SecondaryVaughanBilateral.lean:36` 为 `trunc mangoldt`
     （归档已同步平台修正版；仅 2026-12-08 旧快照才需改一词）；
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
- **remote 状态**：本会话未执行 `git remote add`、未 push；当前工作区已有**外部配置**的
  `origin`（`https://github.com/Sakura820251454/goldbach-atlas.git`），由总控用于后续推送。
  若需严格无远端，请删除该 remote。
- **许可**：我方 Lean 文件、报告、脚本、数据的许可**待定**（见 `NOTICE.md`）；
  社区模块按 Apache-2.0 归置并在 `vendor/NOTICE.md` 逐文件列出出处与 credits。
  引用/再分发前请先核对上游许可与文件头。
- **引用纪律**：档案中的数值结论是经验扫描/脚本输出，不是形式化定理；引用时请连同
  “经验/未证”标注一起引用。
