# LL 自主证明路线（不依赖 66maer 回帖）

日期：2026-12-11。性质：本地只读研究分析；未改 Lean/档案文件，未联网。
材料：SPARK_B12_LEAD_20261211.md、STEP8_ARC_REPORT.md、b12/PROGRESS.md、冻结题面
`B12SecondaryVaughanBilateral.lean`、`B12SecondaryVaughanMixed.lean`、`B12BilateralShortStep.lean`、
`B12StructureB.lean`、`B12DFourier.lean`、Wright I/II 本地全文、外部咨询要点（2026-12-11 转入）。

**一句话结论**：题面**没有**内生积窗——longLongPair 的步长积 P 只有平凡界 P≤n²/4（匹配部分
u+v≤n/2 ⇒ P≤n²/16）；66maer 的 P≲n^{258/256} 是外加假设，层 C 缺口在 b12 真实存在。Wright II
Thm 2.1/2.2 陈述层不可直接套（对象、gcd 条件、次二进假设、ℓ² 范数四道门槛），方法层可借；
自主 LL 只能走"d−W 分解 + 六引理（gcd 分层→互反端点→μ 解耦→系数能量→积窗分层→δ 核算）"，
其生死由 Q4b（两层 μ 的 ℓ² 能量）决定，须先做廉价数值探针再决定是否投 Lean。

外部输入核对：①BC 定理坐标 = Bettin–Chandee, arXiv:1502.00769（本地 Wright II 的 Thm 1.2 即其引用版）；
②BC/Wright 的界带 ‖α‖‖β‖‖ν‖ 的 ℓ² 范数因子——本报告 §d-L6 的 δ 账证实这一点会改变可行性判词；
③Wright II 参数窗 N=X^{1/2+δ}, δ<1/68，我们的 1/256≪1/68，窗覆盖**必要但不充分**（见 L6 账）；
④"逆元计数两端点"无直接文献坐标，最近坐标是 II 的 Bézout 互反端点块（II-fulltext:1741–1765）；
⑤Q6（积窗）由本报告 §a 自答。

---

## a. 积窗约束自主判定（最高优先）

**结论：不存在内在于题面的 P≲n^{258/256}，也不存在 P≍n。唯一形式约束是每侧 step≤n/2，
故 P≤n²/4；匹配部分另有 u+v≤n/2，P≤n²/16。"积窗"必须作为外加输入，层 C 缺口真实。**

### a.1 从 Lean 定义到现实的推导链

1. **原子索引域**（Mixed:1270–1281）：
   `Index=ℕ×ℕ`，`items lo hi S=(Ioc lo hi)×ˢ(Icc 1 S)`，`step i=i.1*i.2`（=a·s），
   `lower n i=Ucut n/i.2`（=U/s），`upper n i=n/step i`（=n/(as)），
   `logItems n lo hi S=(items lo hi S).sigma (fun i => Ico (lower n i) (upper n i))`，
   `weight n f i=lowMoebiusWeight(Ucut n,i.1)*(f i.2)`，`logWeight=weight*suffixLogIncrement(lower,i.2)`。
   `lowMoebiusWeight U a=Σ_{d|a,U<d}μ(d)`（FrontierType2B2B4:6803；Mixed:3904–3909 展开）。

2. **波与相位**（Mixed:1813–1815）：`wave u l r t=Σ_{h∈Ioc l r}phase((u*h)*t)`。
   `lamWave n lo hi t=Σ_{i∈logItems n lo hi n}logWeight n (muN n) i*wave(step i.1) i.2 (upper n i.1) t`
   （ShortStep:71–73；`lamWave_eq` ShortStep:75–94 把它桥到 band(Λ)）。

3. **非零原子的等价刻画**（**树上已有**，不是新结果）：`log_wave_eq_weighted_suffixes`
   （Mixed:1146–1172）证明
   `Σ_{k∈Ioc l r} log k·phase(vkt)=Σ_{j∈Ico l r} suffixLogIncrement l j·wave v j r t`；
   `logarithmicWave v l r t`（Mixed:1173–1174）就是坍缩形；`band_log_series`
   （Mixed:1257）与 `log_cofactor_sum_eq_waves`（1176–1179）把 band(Λ) 直接写成 (a,s,h) 形，
   `band_log_suffix_series`（1287–1294）与 logItems 形互译。故 `lamWave` 的 (a,s,k) 原子层
   是冗余参数化，等价地：
   ```
   lamWave n lo hi t = Σ_{a∈Ioc lo hi} lowMu(U,a) Σ_{s∈Icc 1 n} μ(s)
       Σ_{h∈Ioc (U/s) (n/(as))} (log h) · phase((a·s·h)·t)
   ```
   系数为 `lowMu(U,a)·μ(s)·log h`，频率 m=a·s·h，域为 `a∈(lo,hi]`、`U<s·h`、`a·s·h≤n`。
   这正是 `band n lo hi vonMangoldt` 的 (a,s,h) 分解。**这是后续路线的系数结构基础**（§d-L4）；
   用它可省掉 k 层，且无需新 Lean 工。

4. **每侧 step 的非零上界**：坍缩形的系数就是 `log h`，非零项需 `log h≠0`，即 `h≥2`
   （h=1 给 log 1=0；四变量原子式中对应 k=0 的零权，Mixed:1107–1108）。由 `a·s·h≤n`、h≥2 得
   `step=a·s≤n/2`；`longAtoms` 只加下界 `bigStep<step`（ShortStep:101–102，`long_step_lt` 241–243）。
   **这就是题面里唯一类似"mn≤x 滤波"的东西：`upper=n/step` 是对"频率"的截断 m=a·s·h≤n，
   不是对"两个 step 之积"的截断。**

5. **两侧独立性**：`longLongPair`（ShortStep:137–144）是两个独立 longAtoms 和的乘积，仅通过
   `phase(−nt)` 与 wide 补集指示耦合；没有任何跨侧约束。故
   **P=(as)(a's') ∈ (bigStep², n²/4]**。bigStep=Ucut·⌊n^{111/256}⌋=n^{127/256}
   （FrontierType2B2B3ShortStep:34–35），bigStep²=n^{254/256}。

6. **匹配部分的额外约束**：由 `dCoeff_two_waves`（B12DFourier:92–96），全区间积分后只有
   `u·h+v·h'=n` 的项存活（u=左侧 step，v=右侧 step，h,h' 是波索引）。h,h'≥2 ⇒
   `2(u+v)≤n`，即 **u+v≤n/2 ⇒ P≤n²/16**。这仍远大于 n^{258/256}：取 u=v=n/4、h=h'=2 即
   P=n²/16。复现：a≈U、s≈n/(4a)（取平方自由值使 lowMu、μ 非零），h=2，满足 U<sh、ash≤n。

7. **平凡界的锐化与反例**：域内含 P≈n²/4 的非零构型（左取 a 为 (U,2U] 内平方自由数、
   a' 为 (B1,B2] 内素数，s≈n/(2a)、s'≈n/(2a') 取平方自由值，h=h'=2；step≈n/2>bigStep，
   频率≈n；此时 lowMu、μ、log h 均非零）。故"积大致 ≤n"（档案 COORD:69 的
   [bigStep²,n]）**不是**题面的定理，只是当时的工作假设；SPARK §2.5 的"若积≍n 则未覆盖集为空"
   分支在形式上不可用。

### a.2 对接口 5 的判词

- 接口 5（积分/积窗约束未定）：**自答为"题面无约束"**。P 的形式范围是 (n^{254/256}, n²/4]，
  匹配部分到 n²/16；66maer 区段二的窗口 (n^{254/256},n^{258/256}] 只是该范围的 log 薄片
  （积口径指数宽 4/256，占全部指数宽 2−254/256=258/256 的 2/129≈1/64.5；单因子口径
  2/256 占 129/256 同样 2/129）。
- **层 C 缺口真实**：未覆盖集 {gcd≤n^{1/16}, P>n^{258/256}} 非空，且包含匹配项
  （P 到 n²/16）。66maer 的两区段即使全部为真，也只能覆盖 LL 的一部分；任何依赖它们的路线
  都必须补"积窗分层 + 大积分层兜底"（§d-L5）。
- **已机检的部分**：坍缩式在树上（`log_wave_eq_weighted_suffixes` Mixed:1146–1172、
  `logarithmicWave` 1173–1174、`band_log_series` 1257、`log_cofactor_sum_eq_waves` 1176–1179、
  `band_log_suffix_series` 1287–1294）；路线可直接用 (a,s,h) 形，无需新工。
- **待定**：§a 的反例构造（素数/平方自由取值）未机检，但只用于说明域的非空性，不影响形式判词。

---

## b. Wright II 对照（Thm 2.1/2.2 vs 区段二）

坐标：Wright II = arXiv:2608.27732（本地 `qq_inbox/papers/trilinear_kloosterman/`）。Thm 1.2（=BC,
arXiv:1502.00769）：`II-fulltext:270–310`、PDF p.2；Thm 2.1：`II-fulltext:334–360`、PDF p.2–3；
Thm 2.2：`II-fulltext:472–500`；Bézout 互反：`II-fulltext:1741–1765`。Paper I=arXiv:2604.25177，
其 Thm 2.1 是"分母带小固定因子 R"的不平衡版（M≫N²），见 `I-fitz:300`。

### b.1 精确陈述（本地读法）

- Thm 1.2：`B(M,N,A)=Σ_{a≤A,m≤M,n≤N,(m,n)=1} α_m β_n ν_a e(ϑ a m/n)`，
  `≪‖α‖‖β‖‖ν‖(1+|ϑ|A/MN)^{1/2}((AMN)^{7/20+ε}(M+N)^{1/4}+(AMN)^{3/8+ε}(AN+AM)^{1/8})`。
- Thm 2.1（次二进）：`B(M,N,A)=Σ_{a∈A,m∈M,n∈N,(m,n)=1}α_mβ_nν_a e(ϑ a m̄/n)`
  （m̄ 是 m 模 n 的逆），集为区间或同余类的连续元；`|M|≪M X^{-η}、|N|≪N X^{-η}`；
  ```
  ≪ ‖α‖‖β‖‖ν‖ M^ε (1+|ϑ|A/NM)^{1/2} ·
      ( A^{1/2}(M^{1/2}N^{3/8}+M^{3/8}N^{1/2})
        + A^{7/20}(M^{3/5}N^{7/20}X^{-2η/5}+M^{7/20}N^{3/5}X^{-2η/5}) ).
  ```
  1-bounded 时 `‖α‖‖β‖≪√(MN)·X^{-η}`（PDF p.2 末行）：**范数是 ℓ² 的**。
- Thm 2.2：`Q` 的分布范围 `N^{34}X^{-17+ε}≤Q≤N X^{-ε}`；`Q=X^{1/2+δ}` 时 `N≲X^{35/68-ε}`，
  即 δ<1/68（FR 原为 1/112）。

### b.2 逐项对照

| 维度 | Wright II | b12 区段二/LL | 判定 |
|---|---|---|---|
| 求和对象 | 三变量 a,m,n 的 Kloosterman 分数和，**分母 n 是变量**，相位 e(ϑa m̄/n) | 两波积×e(−nt) 的补弧积分；目标 n **固定**；存活条件是加性 u h+v h'=n | **不可直接套**；需自建字典（L1+L2） |
| gcd | (m,n)=1 互素（为使 m̄ 存在） | gcd(u,v)≤n^{1/16} 是**大小条件**；匹配项另有 g|n | **需适配**（L1） |
| 系数 | ℓ² 范数 ‖α‖‖β‖‖ν‖；Thm 1.1 另需 Siegel–Walfisz + τ_k 型 | lowMoebiusWeight(a)、μ(s)、log h 两层合成；|μ|≤1 只给 sup，ℓ² 能量未算 | **需适配**（L3/L4，Q4b） |
| 参数窗 | X=MN；Q=X^{1/2+δ}，δ<1/68 ⇒ N≲X^{35/68} | 双侧 step∈(n^{127/256},n^{129/256}]，P=n^{1+O(1/128)}，δ=1/256；129/256<35/68 | **数值覆盖成立（必要）** |
| 次二进 | |M|≪MX^{-η}（集合远小于二进区间） | 窗口相对宽 n^{1/128}=X^{1/128}，**不是** X^{-η} | **需适配**：子块分解（II §3 的 20Qr 块，1741–1765） |
| 相消机制 | 逆元/Bézout 互反 + dispersion | 无现成字典；"两端点"无文献坐标 | **缺 L2**（最高风险之一） |
| 目标尺度 | 平凡尺度 MN=X，要 B=o(X) | 要 longLongPair=o(n) | 若 X=n 尺度一致；δ 账见 L6 |

### b.3 判词：可借 / 需适配 / 不可用

- **不可用**：Thm 2.1/2.2 的陈述。对象不同（三变量 Kloosterman 分数 vs 固定目标的波积/加性匹配）；
  gcd 语义不同；Thm 2.1 的次二进假设对我们窗口不成立（不子块分解时）。
- **需适配**：gcd 条件（g|n 的精确结构）、次二进子块分解、ℓ² 系数框架、Bézout 端点技术。
- **可借**：BC 的 ℓ² 型估计框架 + II 的"子二进微调"（II §3 对 [1,(3.2)/(4.14)/(4.22)/(4.29)]
  的 M→MX^{-η}、N→NX^{-η} 替换）+ Bézout 互反端点块（1741–1765）。
- **差什么**：①加性匹配→Kloosterman 分数的字典（L1/L2）；②两层 μ 的 ℓ² 能量（L4/Q4b）；
  ③次二进分块与端点（L2/L5/L6）；④作为"两层合成序列"的 μ 不具备 Siegel–Walfisz 结构
  （μ(s) 单独可由 PNT-in-AP 型定理覆盖，但与 lowMu(a)·log h 合成后不自动成立）。
- **Paper I 不适用**：其 Thm 2.1 要求 M≫N²（不平衡）；我们的长对两 step 都 >bigStep=n^{127/256}，
  永远平衡（`I-fitz:300`）。仅当 gcd 分层后某一支被压到极不平衡时才可能借用，目前无此结构。

---

## c. 大 gcd 分解模板与 Lean 引擎缺口

### c.1 模板

记左侧 step u=step i=a·s，右侧 v=step j=a'·s'；取 g=gcd(u,v)，写 u=g·u₀、v=g·v₀，(u₀,v₀)=1
（题面 a 中的 h=ga、k=gb 即此）。要点：

1. **相位**：匹配式 `u h+v h'=n` ⇒ `g(u₀h+v₀h')=n`，故**匹配项必须 g|n**（精确、可机检）。
   大 g 的匹配部分因此被 n 的因子结构限死：`Σ_{g|n,g>Y}1/g ≤ τ(n)/Y=n^{o(1)}/Y`。
2. **Ramanujan/弧心**：弧心相位 `e((uh+vh')a_arc/q)` 在 g 因子提取后为 `e(g·m·a_arc/q)`；
   STEP8 的消失判据（B12ArcTools `arcCharProj_eq_zero_iff`，L341）说非零通道需
   `gcd(g·m,q)=1`，即 `(g,q)=1 且 (m,q)=1`。大 gcd 部分强制 q 与 g 互素，弧计数可按 q 分层。
3. **目标形式**：区段一 `n^{1+o(1)}(Y^{-1}+H·B₂/n)`；在 Y=n^{1/16} 时
   = n^{15/16+o(1)}+n^{2/3+o(1)}=o(n)（H·B₂/n=256B₂²log²/n=n^{-1/3+o(1)}，冻结 12 行；
   FrontierType2B2B3ShortStep:32）。

### c.2 现有引擎覆盖与缺口（逐件）

**已有**：
- `fibre_weight_le`（Mixed:1305–1350）：单侧定 step 的纤维 ℓ¹ 权重和 ≤T²E；`norm_weight_le`
  （1296–1303）；`abs_lowMoebiusWeight_le`。
- `cost_sum_le`（Mixed:3386–3390）：cornerCost 预算，仅 u,v≤bigStep（短盒）。
- `norm_pair_le`（3330–3341）、`norm_single_le`（3521–3529）、`norm_both_le`（3602–3609）：
  全部要求 step≤bigStep，**长原子不满足**（ShortStep:246–263 已登记）。
- STEP8 弧工具（worktree `b12-arc-step8/.../B12ArcTools.lean`，未入主树）：
  `mem_wide_iff`、`integral_arcFold`、`integral_arcFold_unit`、`targetPhase_arcFold`、
  `wave_arcFold`、`arcProjection_fold`（L71–243）；`arcCharProj` 族 7 条（L248–358，
  含 `arcCharProj_eq_zero_iff`）；合流 2 条（L361–406，含
  `sum_arcCenter_character_wave_eq_matching`）。

**缺**（区段一形式所需）：
1. **成对 gcd 分层**：只有单侧纤维界；缺 `Σ_{i,j: gcd(step i,step j)=g}‖weight_i·weight_j‖` 的
   预算，以及"step 是乘积 a·s、gcd 不对齐 (a,s) 因子"导致的除子计数（#{i:step i=u}≤τ(u) 型）。
2. **g|n 引理**（匹配部分）与其在 d 上的分层：易陈述，未入库。
3. **双波弧折叠**：STEP8 只有单波 `wave_arcFold`；缺 `∫_arc WL·WR·e(−nt)` 的乘积版
   （两波同弧折叠、频率合并 uh+vh'）。
4. **成对字符投影**：`arcCharProj q χ (uh+vh')` 本身可用，但缺对 (h,h') 的加权求和与消失判据
   汇总（只有单波版 `sum_arcCenter_character_wave_eq_matching`）。
5. **wide 并集测度**：`measure(wide n B H) ≲ H·B₂/n` 型；STEP8 §5.3 明确未覆盖。
6. **折叠后 θ-积分界**：β=频率−n、半宽 δ=H/(qn) 的 `∫e(βδθ)dθ` 的 sinc/van der Corput 界；
   现有只有 `wave_cap`/`wave_support_le`（ShortStep:224–238）。
7. **Y 的选择与总装**：Y=n^{1/16} 的加权 gcd 密度（或 g|n 除子技巧）把"1/Y 项"变成定理；
   再把 1–6 拼成 `‖longLongPair‖≤e·n`。

难度：1/2/5/7 中等（组合+测度记账）；3/4/6 中高（解析局部估计）。**数学上正是 66maer 区段一
未验证的断言**；Lean 工作量估计 1–2 月，但前提是数学先对。

---

## d. 自主路线图（六引理骨架）

组织：**L1 gcd 分层 → L2 互反端点 → L3 μ 解耦 → L4 系数能量 → L5 积窗分层 → L6 δ 核算**。
L1–L4+L6 攻击 d(n)，L5 兜底全域，W(n) 走弧折叠支线（§c）。每步给自包含陈述、锚点、难度。

### L1 gcd 分层（★★★）
- 陈述：把 long-pair 和按 g=gcd(u,v) 分层；匹配部分 g|n；g>Y 层归 §c 的弧折叠/绝对界，
  g≤Y 层归 L2 的互反计数。
- 锚点：`step/lower/upper/logItems`（Mixed:1271–1281）、`fibre_weight_le`（1305–1350）、
  `longAtoms`（ShortStep:101–102）。
- 缺口：成对纤维预算、g 与 (a,s) 因子不对齐的除子计数、g|n 引理。难度：中。

### L2 互反端点（★★★★★）
- 陈述：gcd(u,v)=1 层，由 u h+v h'=n 得 `h'≡n·v̄ (mod u)`；用 Bézout `uα+vβ=1` 把区间内的
  解计数写成主项+误差；误差是和 `Σ e(a·n·v̄/u)` 型（Kloosterman 分数）；区间两端块单独处理
  （II-fulltext:1741–1765 的 N(U,r)=[N+20QrU, N+20Qr(U+1))，U=0 与 U=N/20Qr−1 即两端点）。
- 锚点：`dCoeff_two_waves`（B12DFourier:92–96）是唯一现成起点；树内**无**任何互反映射/端点引理。
- 缺口：互反映射、端点引理、由此产生的 Kloosterman 分数和及其 BC 型界。难度：最高；
  且与 STEP8 弧工具是两套机器（弧工具处理弧心字符，不处理逆元）。

### L3 μ 解耦（★★★★）
- 陈述：Cauchy–Schwarz/分部求和把 lowMu(a) 与 μ(s) 移出振荡变量，得到可喂给 BC 型界的
  系数序列；解耦误差 = Q4a。
- 锚点：`norm_weight_le`（Mixed:1296–1303）、`fibre_weight_le`、`log_wave_suffix_weights_le`
  （Mixed:1132–1140）。系数用 (a,s,h) 坍缩形（`log_wave_eq_weighted_suffixes` 1146–1172、
  `logarithmicWave` 1173–1174、`band_log_series` 1257），不要用四变量 (a,s,k) 的原子式
  （k 层是冗余的）。
- 缺口：解耦不等式与显式误差。难度：高。

### L4 系数能量（Q4b，★★★，**决定生死**）
- 陈述：给出 L3 产生的序列的 ℓ² 界；这是 BC/Wright 型界的入口（外部输入①：相消是 ℓ² 意义的，
  |μ|≤1 的 sup 界不够）。
- **第一步具体建议（Q4b 探针，1–2 天，离线）**：
  * 算哪个范数：**ℓ²，按步长子块**（相对宽 X^{-η}，η=1/128 或更细）+ 全带各一次；不是 sup/ℓ¹。
  * 用哪段系数结构：坍缩式 `c_m=Σ_{a·s·h=m, a∈(U,B₂], U<s·h, a·s·h≤n} lowMu(U,a)·μ(s)·log h`
    （=band(Λ)，含长带）；同时算步长纤维 `A_u=Σ_{step i=u}weight(i)`（Mixed:1275–1276 的 weight）
    与两个边缘能量 `E_a=Σ_a|lowMu|²·#(s,h 窗)`、`E_s=Σ_s|μ(s)|²·#(a,h 窗)`。
  * 输出：`E(n)/|support|` 的数值指数（用 spark_numeric/common_b12.py 的 ucut/big_step/
    mobius_sieve，n=2^12…2^18，JSON）。
  * **判据**：在"step 分配 + A=n^{1/16}"的 δ 账（L6）下，对称时需每侧支撑指数
    σ<0.4304（即单侧 ‖A‖₂²≤|block|·n^{-0.07}，双侧合计需 n^{-0.14}）才能 o(n)。
    若实测等于平凡支撑界（无幂节省）→ Q4b 失败；
    若出现幂节省 → 进入 L2。
- 缺口：长带的 ℓ¹/纤维界有，ℓ² 能量引理没有。难度：计算中等，但结论生死攸关。

### L5 积窗分层（★★★）
- 陈述：按 P=uv 分层：(I) P≤n^{258/256} ⇔（两侧都>bigStep）u,v≤n^{129/256}，即 66maer 窗口，
  可用 L2 的互反计数；(II) P>n^{258/256}（§a：非空，匹配部分到 n²/16），需兜底。
- 兜底候选：
  * F1 短波：P 大 ⇒ 至少一侧 step>n^{129/256}，其波程 n/u<n^{127/256} 变短；`wave_support_le`
    可用。但另一侧仍可长，单靠三角不等式是否够未定。
  * F3 匹配计数：匹配项解数 ≤n/max(u,v)+1，且 g|n；与纤维质量相乘后能否 ≤n^{1-o(1)} 需算
    （与 L4 能量同源）。两者都无现成资产。
- 缺口：分层的量化预算；难度中，但没有兜底就等于 LL 只证了子域。
- **与 a 的接口**：若 a 判"积窗内生"，(II) 为空、层 C 缺口消失；现判"无积窗"，(II) 必须显式处理。

### L6 δ 核算（★★）
- 陈述：固定 (u,v,h,h',a_arc,q,g) ↔ BC 的 (m,n,a,ϑ) 角色分配，核对指数与范数约定。
- **本报告的账面**（假设 Thm 1.2 可套、ℓ² 范数、M=N=n^{1/2}、A=n^{1/16}、‖α‖=M^{1/2}、
  ‖β‖=N^{1/2}、‖ν‖=A^{1/2}）：
  * 项 1 指数 = 7/20(α+μ+ν)+max(μ,ν)/4+(μ+ν+α)/2 = 0.85·(17/16)+1/8 = **1.028**；
  * 项 2 指数 = 3/8(α+μ+ν)+(α+max)/8+(μ+ν+α)/2 = **1.000**。
  两项都不 <1——**窗口覆盖（1/256<1/68）必要但不充分**；项 1 需 A<n^{1/34}（若 ‖ν‖ 取 ℓ²）
  或 ‖ν‖ 为 ℓ∞。次二进子块至多贡献 X^{-2η/5}，η≤1/128 ⇒ ≤n^{-1/320}，也救不了项 1 的
  n^{+0.028}。若改用"gcd 去除后的余因子"分配（μ=ν=7/16）：项 1=0.906、项 2=0.883，可过，
  但只覆盖大 g 子层（典型 g=O(1) 时仍回到 1.028）。**这使 L6 从记账升级为判据：角色分配与
  ‖ν‖ 约定必须先从 BC 原文（arXiv:1502.00769）钉死，否则整条 BC 路线可能是 n^{1.03} 死路。**
- 缺口：BC 原文在本地只有 II 的转述；‖ν‖ 是 ℓ² 还是 ℓ∞ 未定；A 的候选值（Ucut? 弧分母 B₂?
  Bézout 系数?) 未定。难度：低（纸面），但必须先做。

### 第一步立刻能做的（排序）

1. **a 的判定**：本报告已完成（含坍缩式与反例；坍缩式待机检，半天 Lean 小工，不改变数学）。
2. **Q4b 探针**（L4，1–2 天，离线，最便宜且决定性）：按上列范数/系数结构出 JSON + 指数；
   这是"算哪个范数、用哪段系数结构"的答案。
3. **L6 字典工作表**（半天，纸面）：把角色分配、‖ν‖ 约定、A 候选写死；与 Q4b 并行。
4. **并行不冲突项**：SS 工程（不依赖 LL，始终在关键路径）；STEP8 弧工具入主树
   （`B12ArcTools.lean` 仍在 worktree b12-arc-step8，未部署）。
5. 在 1–3 有结论前**不开** L2 的 Lean 主证明——它没有本地资产，且可能被 Q4b/L6 判死。

---

## e. 风险与替代

### e.1 风险表（按期望损失排序）

| # | 风险 | 判据/后果 |
|---|---|---|
| Q4b | 两层 μ 解耦后的 ℓ² 能量等于平凡支撑界（无幂节省） | L4 判死 ⇒ BC 型 LL 路线整体失效（只剩 cofactor/大 g 变体，覆盖不全） |
| Q4a | 解耦误差吃掉相消 | L3 的显式误差必须 < 主项；需在探针后纸面验证 |
| L2 | 互反端点引理无任何本地/文献现成资产 | 六引理的核心；若做不出，d(n) 无法化到 BC 型 |
| L6 | 角色分配错/‖ν‖ 约定错 | 账面上限 n^{1.03}；必须先钉死 |
| L5 | P>n^{258/256} 兜底无证明 | LL 只证子域，层 C 缺口仍在 |
| W | wide 弧积分的平凡界 n^{5/3+o(1)}，需真相消到 o(n) | 即使 d(n) 解决，W 仍是独立的解析工程 |
| 系数 | 两层合成 μ 不是 Siegel–Walfisz 型序列 | Thm 1.1/2.2 的分布结论不能直接套 |

### e.2 若 b 判"陈述不可用"且 a 判"无积窗"，自主 LL 还剩什么

- **P1 六引理路线（唯一有闭合希望）**：L1+L2 建字典，L3+L4 控 μ 能量，L5 分层，L6 核账；
  W 走 §c 弧折叠。条件性：Q4b 与 L2 两道生死门。
- **P2 火花动作 8 第二分支（只做大 gcd + 其他分解）**：由 §a，小 gcd 且 P>n^{258/256} 不是
  小残渣（指数宽约 0.99），该分支**单独不能闭 LL**；只能作为 P1 的 L5 兜底或部分结果。
- **P3 GRH 条件链**：`B12BilateralGrh.lean:31–40`（GRH+LongCancel+三短块 ⇒ 冻结目标）、
  `B12LongPerron.lean:85–120`（Perron+RhZetaZeroSum）。诚实但条件性；无条件化 ContourShift
  是独立大项目，不是本轮可交付。
- **P4 其他 d(n) 路线**：Gate2 `unsigned_diag_bound` n^{6/5+ε}（B12Gate2，>n）、
  `mult≤f^ετ²`（B12FreqMult）都不足以把 d(n) 压到 o(n)；只能作辅助。
- **P5 条件封装**：把 LL 作为显式假设，四块端到端（`G_o_of_fourBlocks`，ShortStep:486–496）
  已是 0 sorry；这是平台可交付的"条件版"，不是证明。
- **判据**：先做 Q4b 探针 + L6 工作表（合计 ≤3 天，离线）。
  * 若能量无幂节省且 A 必须 ≥n^{1/16}（ℓ² ν）→ P1 死，转 P3/P5，并如实记录"LL 仍在
    n^{0.488} 级墙"（ShortStep:246–263）；
  * 若能量有幂节省或 A<n^{1/34} → 立项 P1 的 L1/L2（纸面先行，Lean 后置）。
- **该放就放**：b12 的总账仍是 LL + SS + SL/FS（SPARK §4）；LL 只是四块之一。若 Q4b 判死，
  应把资源切到 SS（确定性工程）与 P5 封装，而不是无限投入 L2。

### e.3 一句话

题面不给积窗，Wright II 不给现成定理；LL 的自主路 = 用 BC 的 ℓ² 框架在 b12 系数结构上重建
gcd→互反→解耦→能量→分层→δ 六引理——先用三天探针判定 Q4b/L6，再决定是否值得投 Lean。

---

## 引用索引（本报告新增/关键）

| 事实 | 坐标 |
|---|---|
| 原子域/step/lower/upper/logItems/weight | `B12SecondaryVaughanMixed.lean:1270–1281` |
| suffixLogIncrement；求和恒等式（坍缩依据） | 同上 1107–1108、1119–1130、1132–1140 |
| 坍缩形：(a,s,h) 系数 μ(s)log h | 同上 `log_wave_eq_weighted_suffixes` 1146–1172、`logarithmicWave` 1173–1174、`log_cofactor_sum_eq_waves` 1176–1179、`band_log_series` 1257 |
| band；band_polynomial；band_log_suffix_series | 同上 967–969、996–1036、1287–1294 |
| 波/相位/wide；dCoeff_two_waves | 同上 1813–1819；`B12DFourier.lean:92–96` |
| lamWave/lamWave_eq/长短原子/四块/障碍注释 | `B12BilateralShortStep.lean:71–102、174–182、418–420、486–496、246–263` |
| longLongPair 定义；wave_support_le；long_step_lt | 同上 137–144、224–238、241–243 |
| longLong=d−W；dCoeff/WShell | `B12StructureB.lean:26–42、68–107` |
| 参数 Ucut/B1/B2/H/bigStep | `FrontierType2B2B3ShortStep.lean:22–35`；冻结题面 7–14 行 |
| 冻结题面 coeff/L/R/F | `B12SecondaryVaughanBilateral.lean:22–40` |
| 单侧纤维界/短盒引擎 | `B12SecondaryVaughanMixed.lean:1296–1350、3330–3341、3386–3390、3521–3529、3602–3609` |
| STEP8 弧工具（worktree，未入主树） | `b12-arc-step8/.../B12ArcTools.lean` L71–243、248–358、361–406；STEP8_ARC_REPORT §3、§5.3 |
| Wright II Thm 1.2/2.1/2.2；Bézout | `II-fulltext.txt:270–310、334–360、472–500、1741–1765`；PDF p.2–3 |
| Paper I 不平衡 R 版 | `Wright-TrilinearKloosterman-I-...pdf`，`I-fitz:300`（Thm 2.1） |
| 66maer 区段原文/自述纸面 | `B12_LEAD_66maer_20261210.md:9–10、14、21` |
| 覆盖表/动作清单/接口 5 | `SPARK_B12_LEAD_20261211.md:§2.5、§3、§6、§8` |
