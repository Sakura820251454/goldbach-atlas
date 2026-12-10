# worktrees — mertens / liouville / proofmesh / lean_work 工作树档案

本目录是**目录级归档**，不是单题档案。收录原则：只收 README/索引/关键小文件；
不收构建产物（`.olean`、`.pkl`、`.bak`）、大体积行证书、PDF/HTML 数据、租约/令牌文件。
每个子目录的取舍如下。

## 1. 总表

| 子目录 | 收录 | 未收 | 理由 |
|---|---|---|---|
| `mertens/` | TASK 文档 2、桥接 Lean 5、小任务 Lean 5、构建脚本 4（16 文件） | 16 MB 大证书、`.bak`、`bklng.html`、`chain_blocks.pkl`、lease JSON | 只保留可读的链结构与构建逻辑 |
| `liouville/` | `RoughFifthBridge.lean`、`RoughFifthSquareError.lean`（2 文件） | Red* shadow 3 件、`RoughFifthMass.lean`（2 MB） | 小桥接件是关键；大件回源读取 |
| `proofmesh/` | 本目录 `README.md`（1 文件） | `token`（46 B）、`meta.json` | **安全原因**：token 是凭据；meta 含 `token_path`/member_id，不收 |
| `lean_work/` | 本目录 `README.md`（指针） | 唯一文件已转存 `../f6cbb/` | 该文件就是 f6cbb 任务骨架，不重复收 |

## 2. mertens/（16 文件）

源目录 `D:\AIproject\goldbach\research_local\mertens\`（42 文件、16 MB）。

**收录**：

- `TASK_b0825e66.md`（2.1 KB）：`ψ(x)` on `(1e12,1e15]`，Büthe 2018 行界；
- `TASK_mertens_tail_js32.md`（2.3 KB）：Mertens 尾项 4 条文献 sorry 的归约；
- `ExplicitPsiSubTheta.lean`（6.0 KB）、`GBButheFixedLog.lean`（10.1 KB）、
  `MertensAbelBridge.lean`（10.7 KB）、`Wu04FullPsiLower.lean`（6.4 KB）、
  `ZetaTruncatedExplicitPsi.lean`（43.9 KB）：ψ/θ/Abel/显式公式桥接；
- `Task0591a6...lean`、`Task242c61...lean`、`Task6a8e...lean`、`Taskc98e...lean`、
  `Taskdb37...lean`：小任务/引理骨架（共 ~26 KB）；
- `assemble_tail.py`、`build_chain.py`、`patch_lower.py`、`patch_lower2.py`：
  链组装/补丁脚本（共 ~27 KB）。

**未收**：`Task15e4927.lean`（0.48 MB）、`Task205278...lean`（2.0 MB）、
`Task647b...lean`（0.93 MB）、`Task7009...lean`（1.0 MB）、`Task7beeddf...lean`
（2.0 MB）、`Task9517ac57.lean`（1.2 MB）、`Taska94d...lean`（1.5 MB）、
`Taskeceaf...lean`（0.34 MB）、`RhSchoenfeldPsi.lean`（0.74 MB，已在 `vendor/`）、
`MertensMidRange*`/`MertensSmallRangeCert` 等证书、`.bak`、`bklng.html`（1.8 MB）、
`chain_blocks.pkl`、`goldbach-lease-b0825-released.json`。

## 3. liouville/（2 文件）

源目录 `research_local/liouville/`（6 文件、2.4 MB）。

**收录**：`RoughFifthBridge.lean`（5.5 KB：`minFac^Ω ≤ m` 等）、
`RoughFifthSquareError.lean`（4.0 KB：尾项平方和估计）。

**未收**：`RedARoughFactorFiberShadow.lean`（116 KB）、
`RedTeamAGeometryProgressionShadow.lean`（215 KB）、
`RedTeamALiouvilleFamilyShadow.lean`（99 KB）、`RoughFifthMass.lean`（2.0 MB）。
这些是红队 shadow/质量证书，需要时回源目录读取。

## 4. proofmesh/（1 文件）

源目录 `research_local/proofmesh/` 只有 `meta.json`（3.9 KB）与 `token`（46 B）。
**两者都不收**：`token` 是明文凭据；`meta.json` 含 `token_path` 与 member_id，
属敏感配置。本目录仅用本 README 记录安全处理，不保存任何配置副本。
（需要的公开信息：backend `lean` 2.12.0、role `prover`、tier `U`；不在此展开。）

## 5. lean_work/（指针）

源目录 `research_local/lean_work/` 只有
`Conjectures/Cuts/Taskf6cbb0302d163f2812cd76cc.lean`（217 B，1 sorry）。
它就是 f6cbb 的平台任务骨架，已转存到 [`../f6cbb/`](../f6cbb/)；本目录不重复收。

## 6. 安全与边界

- 未复制任何 `token`、`report_lease.json`、`goldbach-lease-*.json`、
  `report_renew*.log`、`renew_*.out`、`.olean`、`.pkl`、`.bak`；
- 本目录是工作树快照，不代表这些题已证或已 release；状态以各 TASK 文档为准；
- 需要完整工作树时，按上方源路径回读；本档案只保留索引与关键小文件。
