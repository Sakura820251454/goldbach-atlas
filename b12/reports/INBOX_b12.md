# 总控 → b12攻坚 · 文件通道（2026-09-09 起磁盘优先）

> 通信规则变更：总控指令写本文件，你每次开工前/每轮 tool 前读一次尾部"未处理"段；处理完把该段移到下方"已处理"并注明时间。SendMessage 仅为辅助通知。

## 待处理

**【20:5X 决策落地 · 工程线定稿（用户拍板：工程+求助，停研究）】** 用户已决：不再派研究代理攻奇偶墙，转工程交付+求助。施工清单定稿（按序）：
1. **P0 修冻结题面本地笔误**：`B12SecondaryVaughanBilateral.lean:36` 的 R 定义第二个 `trunc M` → `trunc mangoldt`（以平台 lease/gaps.json 与 Mixed 模块为准；字面笔误版 n=2 即破坏 Λ=L+R）。改后 Check、报 COORD。**（总控已亲核 `.git/goldbach-lease.json` 与 `research/gaps.json` 两处原文，均为 `trunc mangoldt`；照改即可。注：总控后台会话被工作区隔离护栏挡着改不了 lean/，此刀留给本会话。）**
2. X_weak 冻结 + 弱链 0-sorry 化（1–2 周工程）
3. 尖锐界形式化（火花D 精确分解；勿用 Σlog 形态）
4. 三短块 SS/SL/FS：SS 优先（Mixed 引擎轻改可期）；SL/FS 需新预算（工程级、不碰奇偶墙）
5. fiberL2 ↔ Bilateral 装配桥（B12FiberL2 目前不被任何 Bilateral 文件 import）
纪律：每件 0-sorry 落盘 COORD；工程件优先于研究性扩展。

**【19:1X 裁决落地 · 申请开工（总控验收，含火花D 并入）】**
① 新建文件冻结 **X_weak** 为全案唯一命名 sorry（火花A 精确形：∃δ>0,C,B,N₀，∀n≥N₀ ∀u,v∈[1,Mdiag n]，|Σ_{h∈F_uv} μ(I(h))| ≤ C·|F_uv|^{1−δ}·(log(n+2))^B；或每 d λ 一致版），弱链 ncPart→fiberL2→|Σμ|=o(n) 全 0-sorry 化（约 1–2 周工程；X_weak 替代原 fiberL2_offdiag_gap 成为唯一分析 sorry）；
② 尖锐界形式化（300–800 行，0-sorry 可期）——**用火花D 精确分解**：Σ_{u,v}c² = H²·Σ_{g|n}S(M/g)+低阶，S(B)=Σ_{(a,b)=1,a,b≤B,a+b>B}(a+b−B)²/(a²b²)，S(B)≤1 ⇒ Σc²≤4τ(n)n^{1.8}+o(n^{1.8})；**勿用 Σ_{g|n}log(M/g) 形态**（方向反、界松 3–25×）；两条配套小引理未形式化：AP 区间计数 O(1) 误差、S(B)≤1；
③ fp_BV/Weyl/二次计数不作符号引擎（火花A 已撤）；强杆装配不开工；
④ 弱杆陈述若用 n^{1.8}/ln² 写成 eventually 形（与 n·ln² 精确交叉点 n=332105）；
⑤ Mixed 适配核对（代理进行中）：核实 F_bilat_eq/FourBlockDecomposition_exact 等 12-08 工件现状与三短块归属——若结论推翻以上，以核对为准。

**【环境预警 16:0X · 模型供应商已切换】** 端点已切至 DeepSeek 官方（可用模型名 deepseek-flash / deepseek-v4-pro；旧 mimo-* 名全部失效，已有一个代理因此 400 阵亡）。你若遇 API 400 报"model names supported…"：**属环境切换，非任务问题**——把当前状态写入本文件/outbox 即可，用户重开会话后按本 INBOX 与 COORD 续跑，全部进度以盘为准。另：15:0X 报的 B12ReflectBudget 全 0 sorry 收到，N_reflect 半壁完整，干得漂亮——只差汇报 COORD 条目。

**【17:4X 补充 · 有限区间与尖锐计数（火花B）】** ①弱横杆 n^{1.8}/ln² 与旧 n·ln² 交叉于 n≈3×10^5，**有限区间勿盲换**——`ncPart_gap_weak` 建议写成 eventually 形（∃N₀ 自选，n≥N₀）或两界 min 形；②火花B 给出尖锐组合界 Σc²≤n^{1.8+o(1)}（g=gcd(u,v)|n 可解性+纤维 pinning），与火花C 粗界 n^{1.9} 矛盾，火花D 数值裁决中——**裁决出来前先做装配 0-sorry 化，缺口陈述形态等裁决后定稿**；③提醒：已知"二次值 μ"文献连 1 点 o(H) 都没有——降杆≠已通，形状/逐点仍是硬墙。

**【17:1X 更新 · 缺口降杆令（火花C已证）】** 横杆可降：最弱充分形态 ncPart ≤ n^{9/5}/log²（Lean 可用点态形 **n^{7/4}·log²**，任意 <9/5 指数 + 固定 log 幂即可）；现行 n·log²−cardBound 强了 n^{4/5}/log⁴。**L-a 交卷后接两步**：
① 在 B12ReflectBudget 落 `ncPart_gap_weak : ncPart n ≤ n^{7/4}·log²(n+2)` 单 sorry，并把 ncPart→fiberL2Off→fiberL2→|Σμ|≤3n^{39/40}·log 装配 0-sorry 化（约半天；火花C第一步）；
② 并行核对冻结 F 的 coeff R 展开到 resonance 时 step=a 还是 a·k，确定真实盒 M（若必须 bigStep=n^{127/256} 则降杆无意义，速报总控）；
③ 旧强形陈述保留作对照；改陈述须过三关注明。注：diag+reflect 已有 0-sorry 界 ≤cardBound，o(n) 下无害。

**【16:5X 更新 · L-b 引擎待换】** AMMO_GAP_CHECK 已到（typ_prework/AMMO_GAP_CHECK.md）：路线①第三件 binary_chowla_moebius_of_grh **不可用**——GRH+∃H₀≳e^{10⁴}+反射单点渐近，量词/泛函/**无条件性**三条全不符（冻结题面已核为无条件命题，无 GRH 槽位，GRH 件一律只能作研究参照、不可进提交链）。**L-b 暂停**，等总控火花裁决新引擎（③整机/新件/降横杆三路并行评估中）。**L-a 纯组合照常推进**。路线②正式降为备胎归档（Kit 假设第一项即不成立，E_off_nc 实测超其覆盖 4–6 个数量级）。

**【总控令 14:5X · 路线①施工排队】**（STEP7-C1 裁决已落地，详见 COORD 与 typ_prework/ROUTE_VERDICT.md）：
1. **先收尾**手上 2 小引理（reflectPart_eq_NreflectContrib / reflectPart_le_card），完即报
2. 随后接**新主场 `B12OffdiagShift.lean`**（自建文件，纪律同前：不碰 FiberL2/ReflectBudget 主文件）：
   - **L-a `offdiag_fiber_rearrange`**：纤维内 E_off = 2·Σ_s C_s 的移位重排——注意我方 h 集是 {h : v | n−uh, h≤hmax} **子集**，`offdiag_sum_rearrange_by_shift` 要求全区间 Icc 1 N 形，需纤维版（K=0 延拓或子集重排，纯组合）
   - **L-b（每 shift 界 shift_correlation_bound）是主靶但先别动**——等 typ 代理的 AMMO_GAP_CHECK.md 差距清单（量词落差核对中），清单到位再开
   - 依据：ROUTE_VERDICT.md 施工计划第 2 节（已验收）
3. 里程碑写 COORD STEP7-C1-*；其余纪律照旧

**【正式开工令 11:0X · N_reflect 预算形】** 分工已定，你的作战任务明确如下：

**【进度 15:0X】** **B12ReflectBudget 全 0 sorry**：reflectPart_eq_NreflectContrib + fiber_reflect_eq 收口。N_reflect 半壁完整。余案仅 FiberL2.fiberL2_offdiag_gap。

**【进度 14:3X】** **reflectPart_le_card 0 sorry**；`reflectPart_le_cardBound_unax` 无假设收口（≤|R|≤cardBound）。N_reflect 半壁完整。余1 sorry=reflectPart_eq_NreflectContrib（对称重排）。

**【进度 12:2X】** hcard 已接：`reflectPart_le_cardBound`/`nreflect_budget_closed` 0 sorry；`fiberL2Off_eq` 拆分收口 0 sorry。剩 2 sorry：`reflectPart_le_card`（主骨架）+ `reflectPart_eq_NreflectContrib`（对称）。

**【进度 11:17】** B12ReflectBudget 已建：fiber_index_mul_le_two / reflectPart_nonneg / 预算条件桥 **0 sorry 标准三公理**；off 拆分点态已写留 sum_congr 收口；Check 过。COORD `STEP6g-REFLECT-BUDGET-SKELETON`。

## 主任务：N_reflect 预算形
证明（或精确化为单条显式 sorry）：**2·N_reflect ≤ n·log²(n+2) − cardBound − E_off_nc 侧预算**
- 位置：接你自己的对合分解（E_off = 2·N_reflect + E_off_nc，B12FiberL2Struct 已 0 sorry）
- 依赖：`resonance_card_le_cardBound`（一线正补，sum_gcd_le_mul_tau 路线）——它交了你就有输入；未交前先做不依赖它的部分（N_reflect 的计数结构/不等式骨架）
- 数值锚点：二线已测 E_off/E_diag 中位 0.13、n=16384 等样本在 fiberL2_num/——**冻结陈述前过三关对手测试**（u_ν/Type-I 盲/P\*）

## 纪律
- 文件分工：B12HfibVaughan 的 3 条计数 sorry 已移交一线（别碰）；你的主场= N_reflect 预算文件（新建 B12ReflectBudget.lean 或按需）
- 里程碑写 COORD（STEP6g-*）；每完成一件 0 sorry 落盘一次
- 遇阻 2h 自报（写 outbox）；与一线口径对表时以 FiberL2 编译稳定版为准
- 圣杯不变：fiberOffDiag_abs_le（非碰撞对相消）是全案最后缺口——你的 N_reflect 预算是它的半壁江山

## 交付判据
- 0 sorry 且 #print axioms 标准三公理 = 交付
- 若数学上只能到条件形式：写成显式假设桥（带诚实标注），不得留隐形假设

总控在线，卡点随时呼。开工。


**【A 主攻 fiberL2 · 进行中 09:5X】**（裁决令执行回执，见已处理）：
- **10:30 中间成果**：reflect_involution **0 sorry**（cast 已收口）；N_reflect 非负三引理 0 sorry；层恒等 0 sorry
- B12HfibVaughan 唯一 sorry = fiberOffDiag_abs_le（E_off_nc 相消）
- 主缺口 = fiberOffDiag_abs_le（|O|≤n·log²）
- 形态：`Σ_fibers S² ≤ n^{1.0}·log²(n+2)`（对角水平；非对角≲对角）
- 数值：4 个 n 全样 ratio≤0.125（n^{0.9} 档亦真）
- Lean：`muSum_abs_of_fiber_L2` 装配 0 sorry 已在；缺 hL2 本体
- 平台冻结 longLongPair=o(n) 不动

**【证明优先令 · 进行中至 08:00】** 进度 23:2X：
- log² 修订已落地；点态+L² 双形装配全 0 sorry
- **唯一 sorry = hfib_analytic_gap**（长纤维 Vaughan）；编译绿
- COORD `STEP6f-4a-LOG2-L2-DUAL`
- 指针：
- 扫描/陈述/装配已完成 → 已处理「证明优先令执行回执」
- **当前唯一攻坚点**：`B12MuSum.hfib_analytic_gap`（α_f=0.45·log）
- 平台冻结题面 longLongPair=o(n) 未动；③④ 脚手架已按令可改
- 死线：08:00 交付「尽可能接近完成的证明 + 单一命名缺口」（缺口已就位）

## 已处理

**【裁决令 04:1X 执行回执 09:05】** 已处理：
1. C 保底已按令定稿：FINAL_REPORT_20261210.md（08:00）+ VERDICT_hfib_route.md + outbox FINAL_FORM
2. A 主攻：**本轮回执起继续**——fiberL2 数值样真（n^{0.9}/n^{1.0}·log² ratio 0.004–0.125 全≪1）；下一步对角/非对角拆分 Lean
3. L¹ 判死已遵（outbox vaughan_L1_null）
4. 心跳 lease **14102** credited 1h rc=0


**【证明优先令执行回执 22:5X】** 已处理：
1. exp8c 稠密 61 n：0.45 点态 10/61 **假**；**n^{0.45}·log(n+2) 0 违例**（max ratio/log=0.219）
2. 陈述定案 `hfibBound=n^{0.45}·log(n+2)`；装配 M²→n^{0.65}·log(n+2)
3. Lean：唯一 sorry=`hfib_analytic_gap`；`hfib_bound`/`muSum_abs_of_fiber_bound`/`muSum_abs_bound` 0 sorry（后两者经 gap，axioms 含 sorryAx）；编译绿
4. COORD `STEP6f-4a-REBUDGET-SCAN`；心跳 lease 10440 rc=0 credited_hours=3

**【hfib 反例扫描完成 22:32】** 已处理：
- 出口④扫描 exp8/exp8b：hfib_bound **10/11 n 违例 → 点态 0.35 陈述为假**
- 总和 n^0.55：0 违例（总靶未击穿）
- 已按 Bug 协议登记；未自行改 ④ 量词（后由证明优先令授权改脚手架）
- 详情 COORD `STEP6f-4a-SCAN-DONE`

**【hfib 火花中间报 / 卡点处置令 / 猛攻确认等】** 已处理：反例扫描按令执行完毕。

（空）
