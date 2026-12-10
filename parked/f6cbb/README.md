# f6cbb — ψ 下侧 `[10^14,10^19]`

## 题面（本地 `TASK_f6cbb_psi_lower.md` 摘要）

`L-goldbach-cut-f6cbb0302d163f2812cd76cc`：

```text
∀ x ∈ [10^14, 10^19],  x − ψ(x) ≤ 0.94 √x
即 (ψ(x)−x)/√x ≥ −0.94（下侧；对偶于 c445 的上侧）
```

## 状态（本地记录，2026-12-05）

- **未证、未提交**；`Taskf6cbb0302d163f2812cd76cc.lean`（217 B）是平台任务骨架，
  本地 **1 条 sorry**。
- 真值：Bonn `psi-bounds6` 已给数值覆盖：`[1e14,1e16]` 下界 −0.796（余 0.144）；
  `[1e16,1e19]` 下界 −0.928（余 **0.012**，很紧）；拼接全覆盖。
- 可行路径：
  1. **公理 #7999** `Lib.Numerics.psi_error_bound_094`（`11<x≤10^19`）合入后，
     15 行证明即可交卷；草稿在 `Taskf6cbb_axiom_draft.lean`（0 sorry）；
  2. Bonn 段界 Lean 化：与 c445 同型 2 MiB 证书问题；`1e16–1e19` 裕度仅 0.012，
     证书更紧；
  3. 零点表负向计数（#7488 路线，研究级）。
- **卡点**：#7999 受信公理尚未合入；没有单文件证书载体；Bonn 段界 Lean 化
  与 c445 一样撞 2 MiB 上限。

## 收录文件（3 个）

| 文件 | 大小 | 作用 |
|---|---:|---|
| `TASK_f6cbb_psi_lower.md` | 1.4 KB | 题面、真值表、路径、与 e442/c445 的关系 |
| `Taskf6cbb_axiom_draft.lean` | 912 B | #7999 公理合入后的 15 行草稿（0 sorry） |
| `Taskf6cbb0302d163f2812cd76cc.lean` | 217 B | 平台任务骨架（1 sorry） |

## 未收录的关联大件（外部引用）

- `research_local/mertens/Task7beeddf299b6c1a134d9ee3f.lean`（2.0 MB）、
  `Taska94d632967570e9e5d4aeac8.lean`（1.5 MB）、`Task205278aa2a17617033c3bd76.lean`
  （2.0 MB）：Mertens/ψ 行证书与网格，体积大且不是 f6cbb 专属；
- `research_local/mertens/bklng.html`（1.8 MB）：BKLNg 表数据；
- Bonn `psi-bounds6` 解压数据：本地外部数据，未入库。

## 结论

**碰壁点 = 公理未合入 + 无合规单文件载体**。若 #7999 合入，本题可按草稿快速交卷；
否则需与 c445 同型的证书工程/分片方案。
