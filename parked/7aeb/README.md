# 7aeb — BMOR `q ≡ 2 (mod 4)` 高窗层

## 题面（本地 `TASK_7aeb_bmor_q2mod4.md` 摘要）

`L-goldbach-cut-7aebf8488cf942446345e284`：

```text
∀ 3 ≤ q ≤ 105, Even q, ¬ 4 ∣ q, gcd(a,q)=1, 1e11 ≤ n ≤ 1e12:
  |Σ_{k≤n, k≡a (q)} Λ(k) − n/φ(q)| ≤ 4√n + log n
```

## 状态（本地记录，2026-12-05）

- **未证、未提交**；`Task7aebf8488cf942446345e284.lean`（3.7 KB）是任务骨架，
  本地 **1 条 sorry**。
- 归约路径：`q = 2m`（m 奇），用 `Task337d615f` 的奇偶转移 `|S(2m)−S(m)| ≤ log n`
  （已 ACCEPTED），`φ(2m)=φ(m)`；只剩奇模 `m ∈ [3,52]` 在 `[1e11,1e12]` 上的
  `4√n` 界。
- **卡点**：现有行证书 `905e/bffb/d919/5a10/c1e9` 只盖 `[8e9,1e10]`；高窗
  `[1e11,1e12]` 没有现成 Conjectures 导出。9e11 宽是低窗的 ~450×，证书体量
  远超 2 MiB 单文件上限（见 `../bmor/README.md` 的体积表）。

## 收录文件（8 个）

| 文件 | 大小 | 作用 |
|---|---:|---|
| `TASK_7aeb_bmor_q2mod4.md` | 3.2 KB | 题面、归约、缺口、2026-12-05 可行路径分析 |
| `Task7aebf8488cf942446345e284.lean` | 3.7 KB | 该题 Lean 骨架（1 sorry） |
| `Task337d615f8aa953b0dd273b3b.lean` | 5.1 KB | 奇偶转移 `|S(2m)−S(m)| ≤ log n`（已接受） |
| `Task6fbd0269e655c6778d9e1985.lean` | 4.9 KB | 低窗 `even_layer` 组装（引用 6 个大行证书） |
| `Taskaf95869215be0a3923f3cf44.lean` | 3.0 KB | 步长 ≤1023 的插值增量界 |
| `Task23b8b816d7045706fa33f99b.lean` | 5.3 KB | 低窗网格点 `|ψ−n|≤2√n` 组装 |
| `Task9735a555a6e03c94a8c560af.lean` | 1.4 KB | 高窗 ψ 辅助（引用 W11b/θ 链） |
| `Taskaed3b0d3a855f85f9952a558.lean` | 3.5 KB | 低窗 odd_small 奇偶归约（高窗模板） |

## 未收录的大依赖（指针到 `../bmor/`）

`Task905e59908c9f54d37df87e29.lean`（1.1 MB）、`Taskbffb98889c11e8449d94730c.lean`
（1.3 MB）、`Taskd919199b287c202e8fb43263.lean`（1.1 MB）、
`Task5a10b8e4b80a2d6024199469.lean`（0.99 MB）、
`Taskc1e9ee5bea81cca90ce3166c.lean`（0.87 MB）等，合计约 8 MB。它们是低窗行证书，
不是 7aeb 独立可证部分；本目录只收小体积归约/组装文件，避免把仓库变成证书转储。

## 结论

**碰壁点 = 高窗奇模行证书的体量与生成**，不是归约数学。要续跑，先决定：
(a) 扩展 905e 型 knot 网格到 9e11 宽（体积风险），或 (b) 找零表/显式公式输入，
或 (c) 等平台分片/公理方案。详见 `TASK_7aeb_bmor_q2mod4.md` 的路径 A/B/C。
