# 低配机 · A1 轻量验证与提交方案 · 2026-12-08

## 机器约束

- 总内存约 32GB，空闲约 11GB（波动大；曾因内存杀过后台 shell）
- 已设 `CLAUDE_CODE_DISABLE_BG_SHELL_PRESSURE_REAP=1`
- **禁止**：整包 `lake build`、与 POC 大筛并行编译
- **允许**：L0 静态修；L1 单文件 `lake env lean`（独占、串行、仅在空闲时）

## 分级

| 级 | 动作 |
|---|---|
| L0 默认 | grep sorry / 对照 Mathlib / 改证明，不跑 lean |
| L1 可选 | 单文件 lake env lean 本模块；一次一个 |
| L2 禁止 | lake build 整包、并行目标 |
| 提交 | `submit --no-kproof` → 服务器标准队列核验 |

## 原则

- 本地绿 ≠ ACCEPTED；记分只认服务器
- 核验前不推公开分支
- 不 claim 第二题；A1 走 prepare/report
- Fast-Track KProof 可放弃

## A1 状态

- Lean 4.36.0 + Mathlib cache 可用
- 上次 L1：大量 API 错（待 L0 修）
- tactic sorry = 2（主洞素性）
- claim 仍仅 2ad0eab4
