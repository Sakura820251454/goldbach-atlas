# NOTICE — 归属与许可

本文件覆盖 **goldbach-atlas 仓库根目录**的归属说明。社区模块的逐文件 credits 见
[`vendor/NOTICE.md`](vendor/NOTICE.md)。

## 1. 我方文件

除 `vendor/` 与明确标注为社区的 Lean 模块外，本仓库中的以下内容为我方（Goldbach 攻坚
项目）产出：

- `b12/lean/` 下的 `B12*.lean`、`RhZetaZeroSum.lean`、`M3SumSqSub.lean` 及 Check 文件；
- `b12/numerics/` 下的火花脚本、json、log 与文本数据；
- `b12/reports/` 下的协调记录、终稿、火花报告与路线裁决；
- `parked/` 下的任务文档/POC 脚本/证书架构说明（其中可能包含来源于平台的题面文本）；
- `tools/goldbach_official.py`（平台 CLI 的本地副本；含运行时读取/校验 token 的代码，
  但**不含任何实际 token/密钥值**）。

**许可状态：待定（license TBD）。** 在项目负责人明确许可之前，不授予任何再分发或商业
使用许可。引用本档案中的结论时，请同时引用其“研究档案/未证假设”标注。

## 2. parked/ 中的第三方素材与平台文本

`parked/` 是素材转储，可能含第三方 Lean 代码、平台题面或上游文档；逐文件许可按文件头：

- `poc_a/DigitalSparseWeightSlices.lean` 文件头注明改编自 James Cumberbatch,
  *Digitally Restricted Sets and the Goldbach Conjecture: An Exceptional Set Result*,
  arXiv:2402.07921v1（**CC BY 4.0**）；`poc_a/` 其余 Lean 文件许可见各自文件头；
- `worktrees/mertens/GBButheFixedLog.lean` 注明改编自 bz7777777 的 Apache-2.0 贡献；
  `Wu04FullPsiLower.lean` 依赖的 Wu04 模块**未随档**；
- `umou/UMOU_REPO_README.md` 与 `AUDIT_REPORT_20261209.md` 是审计/上游文档；
  上游完整仓库未复制（快照 commit `b49dff0`）；
- `TASK_*.md` 是平台题面/任务文档，其使用条款随平台；本档案只做研究存档。

本档案**不**对这些第三方文件重新授权；再分发前请回到上游核对具体许可证与 commit。

## 3. 社区/上游模块（Apache-2.0）

`vendor/` 下的 17 个 Lean 模块来自 goldbach-proofs / OpenAI math / 上游作者贡献，
文件头自带 credits 的按原文照录于 `vendor/NOTICE.md`。这些文件按 **Apache License 2.0**
归置；具体出处、commit、作者与版权行见逐文件表。

特别注意：

- `vendor/B12SecondaryVaughanMixed.lean` 是 b12 主链依赖的**社区已证模块**（平台
  catalogue `proved:true`，hash `e94cc427…`），不是本项目的未完成工件；
- `vendor/RhSchoenfeldPsi.lean` 含 Andrew V. Sutherland、James Sundstrom、
  Stefan Kebekus、Matteo Cipollina 的版权行，按 Apache-2.0 使用；
- `vendor/B22ExtendedExteriorReduction.lean` 的文件头**未给出明确许可证行**，且其
  `import Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f` 未随档收录；本仓库仅作研究
  存档，未将其作为可编译交付，许可与依赖待上游确认。

## 4. b12/numerics 中的社区“弹药”模块

`b12/numerics/fiberL2_num/ammo/` 含 9 个 Lean 模块（AnalyticLargeSieve、
ChowlaHadicFiberEquidistribution、ChowlaReflectedTypeICancellation、
ChowlaTypicalLiouvilleCancellation、ChowlaTypicalMoebiusCancellation、FiniteLargeSieve、
RoughFifthBridge、SelbergSharpLargeSieve、Type2PrimeFibreGram）。

这些模块是研究阶段收集的社区/上游弹药，其中仅 `SelbergSharpLargeSieve.lean` 的文件头
明确写出 Apache-2.0 与 muxkin / wzhxzkk / OpenAI 出处；其余文件头未逐字给出许可证行。
本仓库将其作为**研究存档**保留，不重新包装为独立库；再分发前请逐文件核对上游许可。

## 5. 无担保与安全

- 本档案按“原样”提供，不附带任何明示或暗示担保；数值结论是脚本/扫描输出，不是形式化
  定理。
- 本仓库不含平台租约、令牌、密钥或登录凭据；建库扫描结果见根 `README.md` 的
  “安全与许可边界”。
- 本会话未执行 `git remote add` 或 `git push`；当前工作区存在**外部配置**的 `origin`
  （由总控添加，推送由总控执行）。若需严格无远端，请删除该 remote。
