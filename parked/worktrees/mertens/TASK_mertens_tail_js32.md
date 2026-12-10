# L-goldbach-mertens-tail-js32

## 目标
∀ x > 10^12: log log x + M0 − 2.964e-6/log x ≤ ∑ 1/p ≤ log log x + M0 + 6.836e-6/log x

## 文件
`lean/Conjectures/Goldbach/MertensTailJs32.lean` ~78KB / 1528 行 / **4 sorry**

## 归约链（2026-12-06）

### 已证
- `theta_lower_C27` ← `bklng_3_21_implies_C27` + `bklng_3_21`
- `bklng_3_21`：BKLNg Lemma 9 / eq (3.21)，C=1.10 c=9.70 c0=1.03883 odd=31.1
- `bklng_3_21_implies_C27`：数值单调 + 端点 decimal（C27=7.90e-5）
- `psi_sub_theta_cp`：由 `psi_sub_theta_split` + `oddTail_five_le`
- `psi_sub_le_bklng` / `remainder_nonpos_of_bklng` / `lower_12_14_int` / 主定理

### 4 个文献 sorry
| # | 引理 | 内容 | 出处 |
|---|------|------|------|
| ① | `buthe_psi_lower` | ψ ≥ x − 1.10√x @ [1e6,32e12] | Büthe Table 1 |
| ② | `psi_sqrt_upper` | ψ(√x) ≤ √x + 9.70 x^{1/4} | Büthe 上侧 |
| ③ | `rs_psi_lt` | ψ < 1.03883 x | Rosser–Schoenfeld / BKLNg (3.23) |
| ④ | `psi_linear_eps30` | n−ψ ≤ 2.875e-7·n @ [e^30,10^19] | BKLNg Table B.1 |

### 关键常数
- C27 = 7.90e-5；C27/log(1e12)≈2.86e-6 ≤ cLin=2.89e-6
- Schoenfeld 不能给 s+c√s 形式（差 780×）→ ②必须是 Büthe

### 心跳
lease 2295（后台 bwyyagl03）

### 下一步
1. ③ 查 Mathlib psi_le_const_mul_self 常数
2. ①② 接 Büthe/DecadeCertified 行证书（PsiBetheReduction 路线）
3. ④ 接 ε(30) 表


## 更新 2026-12-06 — rs_psi_lt 已证；剩 2 sorry

### 已证（本轮）
- **rs_psi_lt**（x ≥ 10^4）：Schoenfeld small[73.2,30000] + large[≥30000,RH]
  - 数值：√x·log²x/(8π) ≤ 0.03883·x on [10^4,∞)
  - log/t^{1/4} 经 s=t^{1/4} + log_div_self_antitoneOn
  - 调用点已改为证 10^4 ≤ x^{1/3}（x≥10^12）
- **psi_sqrt_upper**：Task0591a6 0.94√（前轮）

### 剩余 2 sorry
| 引理 | 内容 | 出处 |
|------|------|------|
| buthe_psi_lower 内部 | (10^12,32e12] 上 ψ≥x−1.10√x | Büthe Table1 / BKLNg (100,32e12,0.88,0.86) |
| psi_linear_eps30 | ε(30)=2.875e-7 | BKLNg Table B.1 |

文件 ~85KB / 1656 行。

### 社群
- available=296；高分 θ cut 仍 0 claim（69c32d27 θ界 3348pt 等）
- 我们仍 working mertens-tail-js32 + premise-assembly
- catalogue rev 6236d576

### 心跳
lease 2295（bwyyagl03）
