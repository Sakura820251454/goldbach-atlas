# 路线裁决书 · fiberL2_offdiag_gap 主攻方向（STEP7-C1）

日期：2026-12-10 · 依据：typ_scan / typ_sweep / route1_shift_gates 三批数值（已验收）
数据文件：本目录 `typ_scan_results.json` / `typ_sweep_results.json` / `typ_sweep_smallc.json` / `route1_shift_gates.json`

---

## 1. 三路线裁决

### 路线① 移位重排 + 线性 Chowla + energy L² —— **主攻（选定）**

一句话理由：组装三件全 verified 0-sorry（`offdiag_sum_rearrange_by_shift` 精确重排 /
`binary_chowla_moebius_of_grh` GRH 底座 / `energy_le_of_correlation` PR7429），且我方三关
数值显示其目标式对真 μ 有 **5–11× 余量**（route1_shift_gates：Σ_s|C_s| / budget =
0.09 / 0.19 / 0.088 @ n=4096/16384/65536，即 11×/5.3×/11× 余量），新引理数最少。

三关读数（同文件）：
- 真 μ：ratio_abs = 0.09–0.19 ✓（预算内，5–11× 余量）
- Type-I 盲：2.05–8.31 ✗ 违例 → 该式**非 Type-I 可证**，必须用 μ 大素数奇偶
- u_ν/selberg：3.10–8.23 ✗ 违例 → 非单侧选择子可证
- allplus：11–33 ✗ → 非组合平凡式（防假命题通过：真 μ 过、盲模型挂）
- P* 粗 μ：0.04–0.07 ✓ 通过 → 无 P* 漏洞
- λ：0.27–0.55 ✓ 通过 → **输入强度到 λ 级 2 点相消即够**（与 STEP7-B1 判定合流）

倾向但未开工，理由是"符号相消是唯一活口"这一判读与本路线一致：①的每 shift 中段必须调
真 μ 相消件（线性 Chowla GRH），不是计数件。

### 路线② 除数格 D3 三角相消（TriangularMobiusCancellationKit）—— **半天快审，暂不主攻**

一句话理由：红旗先行——数值上 **E_off_nc ≠ 0**（core_enum：n=16384 +61092、
n=500000 −292708），"μ·μ 二点 + 二次核 ⟹ 非对角严格为 0"必不直接覆盖我们的量；
kit 的 0-sorry 恒等式（signedFull_linear_eq_zero / squarefree_mobius_triangle_eq）
作用在"固定方自由 m,q 的除数格 + halfCut 边界"上，与我们"二次指标 I(h) 沿 h 扫"
是不同形状，**桥（二次指标→除数格）未建且方向存疑**（若桥成立则 E_off_nc≡0，与实测矛盾
⇒ 桥必有余项，余项才是本体）。先花半天读精确假设，若余项恰好因子化成可界 1 点和则升级。

### 路线③ λ 换元 + 二次同余计数 + Mirsky–Prachar/BV —— **备胎（保留不弃）**

一句话理由：工具链全 ready（tk_FiniteQuadFibers `root_card_*` 数二次同余解 0-sorry、
fp_BV 无条件 BV 0-sorry、tk_RealPolyWeyl `weyl_sum_real_polynomial_bound` 直接吃 I(h)
二次式、D4 实系数 Weyl 对口），但工程量最大（BV+二次同余计数+λ 层装配是长线）；
另有一处**恒等式勘误待核**：λ(m)=Σ_{d²|m}μ(d) 实为 |μ(m)|（n=p 时得 1 ≠ λ(p)=−1），
换元表述先校准再开工。当①的中段引理确认攻不动时切换。

---

## 2. 主攻路线① 第一步施工计划

**目标**：`B12HfibVaughan.fiberOffDiag_abs_le`（唯一解析 sorry）经 shift 重排分解，
中段每 shift 调已证线性 Chowla，L² 用 energy_le 收口。

1. **改哪条 sorry**：不直接改 fiberOffDiag_abs_le 本体；先在新文件
   `B12OffdiagShift.lean`（自建，不碰 B12FiberL2/B12ReflectBudget 主文件）落两条 0-sorry
   结构引理，再把 fiberOffDiag_abs_le 改为条件桥（假设每 shift 界 ⇒ 主式）。
2. **写哪条引理（按序）**：
   - L-a `offdiag_fiber_rearrange`：纤维内 E_off = 2·Σ_s C_s 的重排——注意
     `offdiag_sum_rearrange_by_shift` 要求全区间 Icc 1 N 形，我们的 h 集是
     {h : v | n−uh, h'≤hmax} 的**子集**，需写纤维版（K=0 延拓或子集重排，纯组合，半天）。
   - L-b `shift_correlation_bound`（**唯一真新引理/主靶**）：|C_s| ≤ g(s) 形的每 shift 界，
     输入 = 线性 Chowla 已证件（GRH 条件）。
   - L-c 装配：Σ_s g(s) ≤ n·log² 用 energy_le_of_correlation 或直接三角和。
3. **需要什么输入**：
   - 深读 `ChowlaHadicFiberEquidistribution`（ammo/ 已有）+ `vc_MomentTransfer`
     （.arsenal_tmp/vv/）——"增长指标破坏固定位移局部化"墙的现成机器，核对能否把
     我们的 I(h)=uv+h(n−uh)/v 二次指标塞进他们的行列式点计数骨架。
   - 核对 `binary_chowla_moebius_of_grh` 量词：GRH + H≥H₀ 渐近 + 反射 H−n 形 vs
     我们逐点 n≥1024 + 固定差 s 形——差距清单第一天出。
   - K(m,m+s) 纤维权重 → AP 指示和 → `abel_summation_shifted_correlation` 移交
     （该件是 ΛΛ 版，μμ 版需核可否移植）。

## 3. 待验证点清单（≤5）

1. **量词落差**：binary_chowla 是 GRH+H≥H₀+反射 H−n；我们逐点 n≥1024+固定差。
   H₀ 有效值？反射形能否换固定差形？（决定①中段是"直接调"还是"再做一层换形"）
2. **二次指标塞入 H-adic**：ChowlaHadicFiberEquidistribution 的 relates/determinantCondition
   骨架是否覆盖 I(h) 的二次相位（STEP7-B2 已记"整库不存在二次 Type I/II"，需实读确认）。
3. **路线② 精确假设**：signedFull_product_eq_zero / squarefree_mobius_triangle_eq 的
   hypotheses 下，我们量的非零余项落在哪、是否因子化可界（半天，决定②升/降）。
4. **λ 换元勘误**：λ(m)=Σ_{d²|m}μ(d) 应为 |μ(m)|；路线③正确换元是哪个
   （μ = λ * 某积性核？）——影响③可行性表述。
5. **typ 侧残值**：字面 typ 空虚（B=1<3k，需 n≥e^256）已判死；若①走通，
   typ 二分仅作非典型侧 λ 级收口的备选（C2 三关 lam✓ typeI✗），不再作主攻。

---

**裁决一行**：主攻①（符号相消唯一活口，5–11× 余量 + 全 verified 底座）；②半天快审
定升/降；③备胎。typ 二分字面版判死、机器兼容版平凡收口不成立（超支 6.5–400×，参数面
饱和）——非典型侧若需收口走 λ 级新引理，不走平凡计数。
