# vendor/NOTICE — 社区/上游模块的归属与许可

本目录的 17 个 `.lean` 文件均为**逐字节复制**（已用 sha256/`cmp` 与源文件核对，未修改），
来自 goldbach-proofs / OpenAI math / 上游作者贡献，按 **Apache License 2.0** 归置。
每行的“出处/credits”优先照录文件头；文件头未逐字给出版权行的，明确标注“文件头未注明”。

> 这些文件不是本项目原创，也不构成本项目对它们的再许可。再分发/修改前请回到上游核对
> 具体 commit 与许可证文本。

## 1. 逐文件表

| # | 文件 | 文件头出处 / credits（照录或摘录） | 许可/备注 |
|---:|---|---|---|
| 1 | `B12SecondaryVaughanMixed.lean` | `Source credits, Apache-2.0:` mtrya `FrontierType2B2B3ShortStep` main `9b47a07a8`；`FrontierType2B2B4`/`FrontierType2B3B4` same revision；muxkin geometric estimates PR 2468 `3d9be84b446f4e30f46b52e1c83dc7e49e4535d9`；DFQDZZ Ramanujan identities PR 316 `e4ab24712555ae8c2c926adf19d368a9fb392c35`；`B13BilateralVaughanReduction` exact convolution/Abel identities；`BlueType2B2B3RootStep` divisor/log envelopes | Apache-2.0 |
| 2 | `B13BilateralVaughanReduction.lean` | 文件头：“Part of the circle-method framework is adapted from goldbach-proofs #2489 (xuanyou-li, `653f53ba55eea5e3ce3bd067ece0d7e30e37cba2`) and #2468 (`3d9be84b446f4e30f46b52e1c83dc7e49e4535d9`). The latter draws on openai/math GeometricCharacterBound (`3344da59991ed94f9ba711217b29c1d760badfa6`). Some arithmetic and character estimates draw on kimihiro64/bombieri-vinogradov (`7a1748306e026825ed6a5555516cc2f28989b2ac`). These sources are under Apache-2.0.” | Apache-2.0 |
| 3 | `FrontierType2B2B3ShortStep.lean` | 文件内 `:1746`：“Adapted from goldbach-proofs PR #2468, revision `3d9be84b446f4e30f46b52e1c83dc7e49e4535d9` (Apache-2.0).” | Apache-2.0 |
| 4 | `FrontierType2B2B4.lean` | 文件头：“Original mixed-band proof by xuanyou-li, goldbach-proofs PR 2489, revision `653f53ba55eea5e3ce3bd067ece0d7e30e37cba2`, Apache-2.0. Modified for the transition band…” | Apache-2.0 |
| 5 | `RhSchoenfeldPsi.lean` | 文件头：“Adapted from Andrew V. Sutherland, Schoenfeld's bound for psi, revision `0e52d7b1`. Analytic preliminaries from the Prime Number Theorem And project, revision `a4fb6989`. Zero symmetry argument from RHPrimeError, revision `c55887da`. … Copyright 2026 Andrew V. Sutherland. Copyright (c) 2024 James Sundstrom. All rights reserved. Copyright (c) 2025 Stefan Kebekus. All rights reserved. Copyright (c) 2026 Matteo Cipollina. All rights reserved. Licensed under the Apache License, Version 2.0.” | Apache-2.0 |
| 6 | `B11DeepNearCofactors.lean` | 文件头说明“Public inputs are identified below”；`:182` 引 `Type2ClosePairDivisorMass`（Apache-2.0）；`:785` 引 `B13BilateralVaughanReduction`（Apache-2.0）的 arc geometry | 按 Apache-2.0 归置；文件头未逐字给顶层版权行 |
| 7 | `B22ExtendedExteriorReduction.lean` | 文件头无许可证/版权行；`import Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f` | **许可待上游确认**；依赖的 Cuts 文件未随档收录，本文件不能单独编译；仅研究存档 |
| 8 | `BlueType2B2B3RootStep.lean` | 文件头：短步模块的 fibre weights/splitting/smoothing/primitive replacement 与 four-block/tail lemmas 改编自前两个模块，“both carry their own source notes, Apache-2.0”；`:2937` 引 PR #2468 `3d9be84b…`（Apache-2.0） | Apache-2.0 |
| 9 | `BlueType2B2LargePrimeCap.lean` | 文件头：“The large sieve estimate and the original power bookkeeping are due to the authors of `Type2MovingDiagonalMoment`. Here each logarithm uses an exponent of 1/192.” | 文件头未逐字给许可证行；按 Apache-2.0 归置，待上游确认 |
| 10 | `BlueType2B2NearPrimeArcCancellation.lean` | 文件头描述 near-prime arc cancellation 方法，无 credits/许可证行 | 文件头未注明；按 Apache-2.0 归置，待上游确认 |
| 11 | `FrontierType2B1B1BilinearExpansion.lean` | 文件仅含定理陈述与证明，无 credits/许可证行 | 文件头未注明；按 Frontier 系列 Apache-2.0 归置，待上游确认 |
| 12 | `FrontierType2B1B4.lean` | 多处：“Adapted from goldbach-proofs PR #2468, revision `3d9be84b446f4e30f46b52e1c83dc7e49e4535d9` (Apache-2.0)”；kimihiro64/bombieri-vinogradov `7a1748306e026825ed6a5555516cc2f28989b2ac` (Apache-2.0) | Apache-2.0 |
| 13 | `FrontierType2B3B4.lean` | 文件头：B1×B4 argument by xuanyou-li（PR #2489, `653f53ba…`, Apache-2.0）；`:26` 引 PR #2468 `3d9be84b…` (Apache-2.0) | Apache-2.0 |
| 14 | `FrontierType2MatrixBridge.lean` | 文件仅含定理陈述与证明，无 credits/许可证行 | 文件头未注明；按 Frontier 系列 Apache-2.0 归置，待上游确认 |
| 15 | `Type2ClosePairDivisorMass.lean` | 文件头：“The dependency is Y-nuclear's Apache-2.0 contribution in goldbach-proofs PR 3253, commit `35c37addd4a46ffcef40c7c4b91ae538d24a86db`. We use its finite Fourier coefficient formula, divisor estimate, and masked prime-power reduction.” | Apache-2.0 |
| 16 | `Type2FixedTargetReciprocalError.lean` | `:19` “from goldbach-proofs #2492 (`27164850faea517a013e2c44c55f834e86db01be`), adapted there from xuanyou-li's #2489, Apache-2.0”；`:325` Clrs17 #138 `5ab2bcbb94ec2a8224686cc2cf35f1736f882a64` (Apache-2.0) | Apache-2.0 |
| 17 | `Type2MovingDiagonalMoment.lean` | 文件头：“The analytic estimates through 'diagonal_moment' are by 34245621, released with the Apache-2.0 catalogue proposal #2834. … https://github.com/34245621/goldbach-proofs/blob/4f7a6da273db9318568610b397f5349d56f7add1/lean/Conjectures/Goldbach/Type2MovingDiagonalMoment.lean” | Apache-2.0 |

## 2. 版本与来源说明

- 文件 1–5 取**Lean 工作树**版本（`goldbach-work/lean/Conjectures/Goldbach/`）；
  文件 6–17 取自 `research_local/b12/`；
- 所有同名重复副本（含文件 3、4、5、1）经 sha256 核对**完全一致**；
- 所有文件均未修改；`B12SecondaryVaughanMixed.lean` 的平台 catalogue hash 为
  `e94cc427865b1a1b0d5f1054375e0af26890aacf691124308f47c54f670123eb`。

## 3. 依赖备注

- 主链需要的 vendor 闭包：`B12SecondaryVaughanMixed` →
  `FrontierType2B2B4`、`FrontierType2B2B3ShortStep`；另有
  `B12StructureB → FrontierType2B2B4`、`B12Gate2/FreqMult → FrontierType2B2B3ShortStep`、
  `B12LongPerron → RhSchoenfeldPsi`。这些均可在 Mathlib + 本目录内闭合。
- `B22ExtendedExteriorReduction.lean` 依赖的 `Conjectures.Cuts.Taskec8ca83430e2a9ce530c235f`
  在本地 Lean 树中不存在，**未收录**；该文件仅作研究档案保留。
