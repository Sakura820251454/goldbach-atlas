# b12 progress 2026-12-08 (session after claim)

## Done
- claim b12 @ branch `goldbach/L-goldbach-b12-secondary-vaughan-bilateral/a54ac294` (825 pts)
- heartbeat `bnriooz9s` running (lease working)
- deps built: FrontierType2B2B4 (415KB), FrontierType2B2B3ShortStep, B12SecondaryVaughanMixed (0 sorry)
- **Algebraic reduction COMPILED** `lean/Conjectures/Goldbach/B12BilateralReduction.lean`
  - `F_bilat = G - F_mixed` pointwise (`F_bilat_eq`)
  - `B12SecondaryVaughanBilateral_of_G` : G=o(n) ⇒ residual–residual o(n)
  - axioms = [propext, Classical.choice, Quot.sound]
- **Shortstep skeleton COMPILED** `lean/Conjectures/Goldbach/B12BilateralShortStep.lean`
  - `LamAtom`, `leftAtoms`/`rightAtoms`, `shortAtoms`/`longAtoms`
  - `bandWave_eq` (band_polynomial bridge for Λ)
  - `shortShortPair`, `longLongPair`, `shortLeftFull`, `fullShortRight`
  - short/long partition lemmas
- Read #8617 + comments (QXingYShu audit; han088693 near/far D=n^(23/32))

## Remaining gap
1. Wire inclusion–exclusion: G = shortLeft + fullShort − shortShort + longLong
2. Bound short pieces via B12FiniteWaves / B12TwoWaves
3. **longLongPair = o(n)** — hard; needs Σ_g μ(g)e(gθ) cancellation; same as b23

## Pitfalls (#8617)
- B12FiniteWaves.pair `L B` are deep-side band ranges, not atom windows
- Mathlib `add_le_add_right` is left-add in this pin
- do not raise maxHeartbeats for whnf on ⌊n^α⌋ mismatches

## Update (later same day)
- `B12BilateralShortStep.lean` **COMPILED** (0 sorry):
  - `muN_log_eq_vonMangoldt`: μ_n * log = Λ on 1..n
  - `lamWave_eq`: plainPolynomial(band Λ) = log-suffix wave sum (S = n)
  - short/long atom split at bigStep; `shortShortPair`, `longLongPair`,
    `shortLeftFull`, `fullShortRight` defined
- next: inclusion–exclusion identity for G, then bounds on short blocks

## STEP3 (peer order: attack longLongPair)
- **含斥**：`lamWave_split`, `lamWave_mul_four` ✅
- **G 桥**：`G_eq_lamWave_integral` ✅
- **条件端到端**：`G_o_of_fourBlocks` ✅
  （FourBlockDecomposition + 三短块 o(n) + longLong o(n) ⇒ G o(n)）
- **定量负结果**：
  - B12TwoWaves.norm_pair_le 假设 step ∈ Icc 1 bigStep，长原子不满足
  - 直接角费用：n^(381/256) ≈ n^1.488（缺 n^0.488）
  - 逐原子 L²：≈ n²（缺 n）
  - 需 Möbius 指数和相消 = b23 `dℓ > cap` 同源
- 下一步（若继续）：装 FourBlockDecomposition 恒等式（积分线性+indicator ring）
  或攻 b23 的 far-frequency signed sum

## STEP3a (user order: wire four-block identity) ✅
- `FourBlockDecomposition_exact` 已证：G = SL + FS − SS + LL
- `G_o_of_fourBlocks` 收紧：不再需要 hdec 假设
- 依赖：integrand_four、lamWave_split、G_eq_lamWave_integral、积分可加性
- 唯一开口：`longLongPair = o(n)`（及三短块界）

## STEP3b/c 另辟蹊径（用户：常规不行就换路）
- **K-C Cor 2.8**：形态对（ν=μ_rough, β polylog, G_c）但缺 A_N mark-family 平均 → 不可直接套
- **GRH**：#8551 无条件可用；FrontierGrh* 先例；RhZetaZeroSum √x 相消已入库编译
- 推荐：① GRH-条件 longLong 归约 ② 近/远 D=n^{23/32} ③ K-C A_N 重写（最长）

## STEP3d GRH 条件归约（另辟蹊径①）
- `B12BilateralGrh.lean` 已编译：
  * GRH 假设 + LongCancel + 三短块 → `B12SecondaryVaughanBilateral_of_GRH_full`
  * `RhZetaZeroSum` 入库并 `zero_sum_under_RH`
  * 预算 `sqrt_closing_budget`：δ≥1/2 补 n^{0.488}
- 下一步：把 LongCancel 从假设降到「Perron 展开 + RhZetaZeroSum」的推论（真正攻坚点）

## STEP3e Perron 展开（用户指定）
- `B12LongPerron.lean` 编译通过 0 sorry：
  * `perron_mu` 有限 μ 和 = ∫ LSeries μ（=1/ζ）
  * `zero_residue_bound` = RhZetaZeroSum
  * `ContourShift` 假设封装轮廓移动
- 依赖已建：RhSchoenfeldPsi（742KB）+ RhZetaZeroSum + B12BilateralGrh
- 链：GRH + ContourShift + 三短块 + LongCancel ⇒ 冻结双侧
- 下一刀：证 ContourShift，或 ContourShift+zero_residue ⇒ LongCancel

## STEP4a-c（火花终局施工）
- ① L² 审计：形状过、预算不过（R3 关闭）→ B12LongLaAudit
- ② 共振窗：宽 1/n、测度 n^{-1/128}、分母至 n^{0.496}（幅值未算）
- ⑦ **补集恒等式已证**：longLongPair = d(n) − W(n)（B12StructureB）
- 数值：signed d(n)~n^{-0.34}；W 半边弧积分预览 o(n) 阳性
- 下一步：①②③ 补集恒等式深化（d(n) 显式傅立叶和）→ ⑥ 对角二阶矩

## 通宵（STEP5）
- STEP5a PASS：OAI Vaughan L¹ 系数无 u/s 缠死（六条 Lean 依据）
- STEP5b：wave_mode、window_edges、dCoeff_two_modes 编译绿
- 双波全和 dCoeff_two_waves 未闭（sum 交换序问题）
- 建议：先补双波全和（半天）再 ⑥；或直攻 ⑥ 二阶矩

## STEP6a（2026-12-09）
- dCoeff_two_waves **已闭**：双波全和 = ∑_{λ+μ=n} 形式，B12DFourier 编译绿 0 sorry
- phase_neg_mode 桥接 phase↔mode 负频
- 下一步（总控时序）：日0 三静态门（#6767/#7167 编号、OAI Vaughan 书面裁决、K1 能量比）→ Gate1 甲路线重数引理
- ⑥ 路线已裁决为甲（b23 除数重数/μ-方差），见 DECISION_GATE1_20261209.md

## 日0 三静态门（STEP6b，2026-12-09）
- gateA：#6767 = 窗内机理（cap-energy/厚化对角带）；#7167 = 有理推移 GRH 界（非甲本体）→ 防攻错墙 ✅
- gateB：OAI Vaughan L¹ fibre 系数 = STEP5a-PASS 引用，可用 ✅
- gateC：R ~ n^{0.60−1.20} = n^{−0.60} < n^{−0.4} → 放行 ✅
- 下一步：Gate1 重数引理 mult(f)≤f^ε·τ^C(f)（FrontierType2B2B3ShortStep τ-零件）

## Gate1 快半（STEP6c，2026-12-09）
- B12FreqMult.lean 编译绿 0 sorry
- 组合层：mult ≤ τ ≤ τ²；软形态 mult ≤ f^ε·τ² 已证
- 下一步：解析层装配 + 慢半（b23 #7431 带符号交叉项）

## Gate1 判据交付（STEP6c-Gate1，2026-12-09）
- `gate1_mult_explicit`：mult ≤ f^ε·τ²（ε,C=2 显式；range+u>G 对齐 STEP5a）
- 0 sorry；#print axioms = 标准三公理；零新 import
- 引用优先：fibre_weight_le count / abs_shortCoeff_le τ² 形态
- 下一步：Gate2 无符号对角界 + 方差交叉项

## Gate2（STEP6d，2026-12-09）
- ① unsigned_diag_bound：n^{6/5+ε}，0 sorry，标准三公理
- ② variance_cross_term_le：显式 sorry（域+指数写死）
- Kill 1.2<1.5 已证；B12Gate2.lean 编译绿
- 下一步：攻② 交叉项（参考 #7429 Type2SignedPrimeArcs / Umou UZP 投影）
