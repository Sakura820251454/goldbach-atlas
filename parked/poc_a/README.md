# poc_a — POC-A 首胜 A1（moving binary radix）

## 题面

`L-goldbach-moving-binary-radix-sparse-digital-exceptions`：

```text
A k = { 2^{k²} + Σ_{j∈J} 2^{kj} : J ⊆ {1..k−1} }，|A k| = 2^{k−1}
bad k = { n ∈ A k : n 不是两素数之和 }
∃ C δ, 0<C, 0<δ<1, ∃k₀≥2, ∀k≥k₀: |bad k| ≤ C·2^{(1−δ)(k−1)}
```

POC-A 是“免 claim 直传 · 首胜 A1”的构造/数值线；主 Lean 文件在
`goldbach-work/lean/Conjectures/Goldbach/MovingBinaryRadixSparseDigitalExceptions.lean`
（854 行），本目录保存其副本。

## 结果（`poc_a_results.json`、A1_* 文档）

- **k=4..12：`|A k| = 2^{k−1}`，`bad=0`，`unk=0`**（全部观测点为两素数之和）；
- k=13：`bad=0`，`unk=14/4096`；k=14：`bad=0`，`unk=57/8192`；
- 构造性 POC：中点分解 k≤8 除 `J={1}` 外几乎全覆盖；`J=∅` 用 `2^{m−1}±d`；
  `J={1}` 无统一小 p 公式；
- **结论**：数值上 `bad` 很小甚至为空；但“空集”本身等价于每个 `n` 的两素数分解，
  是 Goldbach 型开放问题。

## Lean 状态

- 主文件 `MovingBinaryRadixSparseDigitalExceptions.lean`：854 行，
  **2 条策略 sorry**（`:769`、`:781`），都是素性/Goldbach 型主洞；
- S0/S1/S2（card/范围/偶/整除）与小 k 显式分解已在文件中；
- `verify_a1.sh` 给出单文件 `lake build` 验证命令；
- `l1_errors*.txt`（35 份）是 2026-12-07 L1 编译错误记录，保留作“API 待修”证据。

## 收录文件（54 个）

| 类别 | 数量 | 说明 |
|---|---:|---|
| `MovingBinaryRadixSparseDigitalExceptions.lean` | 1 | 主 Lean 文件（2 sorry） |
| `poc_a/*.lean` | 10 | POC 弹药/探索：AlmostAllExceptionDensity、BinaryShiftExceptionUnion、ChenForcedThree、DigitalCentralRepresentations、DigitalMirrorExceptions、DigitalSparseWeightSlices、DigitalUnbalancedPrime、FixedApBmorClassical、GrhGoldbachExceptionDensity、TernaryCirclePositivity |
| `A1_*.md`、`EMBED_OBSTACLE_20261207.md`、`LIGHT_BUILD_PLAN.md` | 5 | 状态/构造/嵌入障碍/轻量验证方案 |
| `poc_a_results.json`、`prepare_a1.json`、`verify_a1.sh` | 3 | POC 数据、平台 prepare 模板、验证脚本 |
| `l1_errors*.txt` | 35 | L1 编译错误日志 |

## 有意排除

- `renew_report_loop.py`、`report_renew.log`：租约续报脚本/日志（安全原因，未收）；
- `__pycache__/`：构建缓存；
- 无 `report_lease.json`/`token` 文件入库。

## 依赖与许可边界

- 主文件只 `import Mathlib`，依赖闭包 = Mathlib；
- `poc_a/` 其余 Lean 文件引用外部 Goldbach 模块（如 `BinaryShiftExceptionUnion`、
  `GrhProgressionError`、`GmSmoothedExplicitFormula` 等），这些外部模块**未随档**，
  因此本目录不是可独立编译的包；
- `DigitalSparseWeightSlices.lean` 文件头注明改编自 James Cumberbatch,
  *Digitally Restricted Sets and the Goldbach Conjecture: An Exceptional Set Result*,
  arXiv:2402.07921v1（**CC BY 4.0**）；其余文件许可见各自文件头。再分发前请核对。

## 结论

**成功件（POC 层面），非碰壁题**：POC-A 数值上支持 `bad` 为空/极小；Lean 侧仍卡在
两条素性 sorry，且“空集”路线强于原密度界，属 Goldbach 型开放问题。
