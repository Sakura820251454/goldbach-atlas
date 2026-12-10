# Umou 投影与二元哥德巴赫深次弧形式化归约工程（Lean 4.36.0）

本仓库包含针对开放猜想协作平台 `CGandGameEngineLearner/goldbach-proofs` 中深次弧靶点（`L-goldbach-arc-minor-saving`）与红队 2 靶点（`L-goldbach-liouville-red2-missed-target`）的 **6 模块、3,565 行、88 条核心定理** 的 Lean 4.36.0 形式化归约证明体系。

## 编译与核验指标

- **工具链**：`leanprover/lean4:v4.36.0`
- **Mathlib 版本**：`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（与上游仓库完全锁定一致）
- **实机联编状态**：6 模块全图 `lake build` 通过（`exit 0`），零 `sorry`、零自定义公理
- **公理审计**：全部定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`
- **静态守卫**：通过 `_GUARD_FORBIDDEN` 全正则扫描（顶部单一引入块、零违禁词命中）

## 模块结构（3,565 行）

1. `Pipeline1_FareyUmouBase.lean`（622 行，21 定理）：双带 Farey 覆盖、非空深次弧显式证人、Umou 零均值投影（UZP）、Kluyver 上界、$W$-Umou 奇偶湮灭与双曲三分。
2. `Pipeline2_ShortIntervalBridge.lean`（375 行，12 定理）：短区间素数自卷积 `RegB ≡ 0`、Cauchy–Schwarz 离散判别式转换、路线 $\beta$ 短区间证书与冻结 `audit` 闭合。
3. `Pipeline3_GrhPeripheralSweep.lean`（713 行，14 定理）：模 $q$ 离散 Plancherel 与互素群 Bessel 不等式（消去 $\varphi(q)$ 发散）、Umou 相关张量分解与外围五通道清扫。
4. `Pipeline4_RegBCorePeel.lean`（623 行，13 定理）：二进壳唯一铺砌、精确四项 Vaughan 恒等式、Weil–Kloosterman Type-I 幂次节省与四重 $\sqrt{n}$ 共振盒剥离。
5. `Pipeline5_UnifiedInterface.lean`（805 行，18 定理）：跨模块共享算子恒等证明、Linnik 对角层无条件消去、Selberg 奇偶性障碍阻断定理、五次粗筛 `M4`（`hsquares`）无条件闭合，以及上游双冻结靶点逐字接口证明。
6. `Group1_DispersionGcdComplete.lean`（427 行，10 定理）：二阶第一组 `C01–C06` 完结——四元耦合和双线性内积重写、互素商对还原、本原移位行列式同余，以及大公因子对无隐藏常数精确裂项上界 `#{(b₁,b₂) ∈ B² : gcd(b₁,b₂) > G₀} ≤ M² / G₀`，将核心切口最终压缩至本原互素核 `SubCutCoprimeDispersion`。

## 本地复现与一键推送

```bash
lake exe cache get
lake build
python3 scripts/guard_audit.py

# 推送至远程分支并发起 PR：
git remote add origin <YOUR_FORK_OR_REPO_URL>
git push -u origin feat/umou-regb-formal-reduction
```
