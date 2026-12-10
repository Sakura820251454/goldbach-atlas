# umou — Umou 投影/RegB 形式化归约审计

## 审计对象

上游仓库：`research_local/umou_audit/goldbach-umou-formal/`（完整仓库**未**复制进本档案）。
本地快照 commit：`b49dff03188665a5129a1384eb11f1d15eafea10`
（`feat(goldbach): complete 6-module Umou RegB formal reduction & Group 1 (C01-C06) dispersion proofs`）。

## 三档判定（`AUDIT_REPORT_20261209.md` 要点）

1. **宣称层 → 不可信**：宣称 11 模块 5991 行，实际 5 模块 2426 行不存在
   （3565+2426=5991 精确吻合 = 缺件被计入宣称）；“Parseval 墙/9190 倍/+0.0991”
   在 Lean 中零对应；README 88 定理 vs 实际 114；“公理审计完成”无产物；
   PDF 自身 10 模块 5499 行不自洽。
2. **代码层 → 真**：6 模块 3565 行全部 `lean -o` exit 0（Mathlib `fc4f59e5` +
   Lean 4.36.0），0 sorry；17 个关键定理仅标准三公理（独立复核）；证明体为真推导。
3. **b12 效用 → 真但不对口为主**：题型同族不同题（单侧全平方 vs 双侧 Vaughan 块）；
   **Umou 不等式本身以假设字段存在、未证**——不可引用“次弧地板已证”。可搬元素：
   Farey 覆盖/Dirichlet 逼近（P1:56）、mod-q Plancherel+Bessel（P3:151/238）、
   gcd 计数 `M²/G₀`（G1:307）、UZP 投影思想（P1:450）、条件归约拆题纪律。

典型壳例：`Pipeline4:480 weil_typeI_exponent_saving` 名为 Weil 界实为 3 行 `linarith`；
`bridgeAlpha_arc_minor_saving` 把 `o(n)` 剥离与次弧地板作假设字段。

## 收录文件（3 个）

| 文件 | 大小 | 作用 |
|---|---:|---|
| `AUDIT_REPORT_20261209.md` | 1.3 KB | 总控转录的三档判定全文 |
| `UMOU_REPO_README.md` | 2.6 KB | 上游 README（宣称 6 模块/3565 行/88 定理等，供对照） |
| `README.md` | 本文件 | 审计要点、版本、外部引用说明 |

## 外部引用与边界

- 完整仓库（含 6 个 Lean 模块、PDF、docs）在
  `D:\AIproject\goldbach\research_local\umou_audit\goldbach-umou-formal\`；
  本档案**不复制**，避免把 3,565 行代码与 PDF 大件带入。
- 审计报告的原始全文在会话中，本地只有总控转录版；引用结论时请以转录版为准并注明。
- 上游引用核查：`gaps.json` 靶 ID/上游文件真实；`ProbeTarget.lean`/`ThresholdGluing.lean`
  在上游**查无**（与 `parked/tgt/` 的出处存疑互相印证）。
- 安全：未复制上游 `.git/`、`lake-manifest.json`、PDF 等；无 token/lease 文件。

## 结论

**审计否证/路线不对口**：代码层可作工具与思路来源，但“Umou 次弧地板已证”不可引用；
b12 不能直接嫁接。是否把 Umou 整仓作为外部依赖，由用户决定。
