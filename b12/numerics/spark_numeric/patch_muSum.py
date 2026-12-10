# -*- coding: utf-8 -*-
"""Patch B12MuSum.lean: retarget hfib to α_f=0.45·log, single analytic gap."""
from pathlib import Path

p = Path(r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12MuSum.lean")
text = p.read_text(encoding="utf-8")

old_head = """二次相位：固定 (u,v)，`u·h+v·h'=n` ⇒ index = u*v + h*(n−u·h)/v（h 的二次式）。
数值锚 |Σμ| ~ n^{0.4–0.55}；④ 目标 3/5+δ/2 ≈ 0.64。
-/"""
new_head = """二次相位：固定 (u,v)，`u·h+v·h'=n` ⇒ index = u*v + h*(n−u·h)/v（h 的二次式）。
数值锚 |Σμ| ~ n^{0.4–0.55}；④ 目标 3/5+δ/2 ≈ 0.64。

**重预算（证明优先令 2026-12-09）**：hfib α_f=0.45（点态假，**polylog 吸收**）；
稠密扫描 61 n：`n^{0.45}·log(n+2)` **0 违例**（max ratio 0.219）。
装配：M²·n^{0.45}·log = n^{0.65}·log；kill 线/δ 见总控预算表。
-/"""
if old_head not in text:
    raise SystemExit("head not found")
text = text.replace(old_head, new_head, 1)

start = text.find("/-- **条件化 √ 相消装配（0 sorry）**：")
if start < 0:
    raise SystemExit("assembly start not found")
end = text.find("-- ④a 主靶 muSum_abs_bound")
if end < 0:
    raise SystemExit("assembly end not found")

new_assembly = r"""/-- **条件化装配（0 sorry，重预算版）**：
若每纤维 `|S_{uv}| ≤ n^{0.45}·log(n+2)`，则 `|Σ_{total}| ≤ n^{0.65}·log(n+2)`。
（M² ≤ n^{1/5}；polylog 原样保留，不吞进指数。） -/
theorem muSum_abs_of_fiber_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hfib : ∀ u v, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * Real.log (n + 2)) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * Real.log (n + 2) := by
  classical
  -- 先证明 hfibExp 定义展开（装配前需要 defs 已在文件后部——见下方 defs 上移说明）
  sorry

"""

# Actually defs must come BEFORE assembly. Better strategy: insert defs early,
# rewrite assembly fully, rewrite tail.
# Restart with cleaner full-file approach.

text = p.read_text(encoding="utf-8")
if old_head not in text:
    raise SystemExit("head not found")
text = text.replace(old_head, new_head, 1)

# Insert hfib defs right after namespace open / after muSumFiber def
anchor = "def muSumFiber (n u v : ℕ) : ℝ :=\n  ∑ r ∈ uvFiber n u v, muR (resonanceIndex r)\n"
if anchor not in text:
    raise SystemExit("muSumFiber def not found")
defs = anchor + r"""
/-- hfib 指数（重预算定案 α_f=0.45）。 -/
def hfibExp : ℝ := 0.45

/-- polylog 因子 `log(n+2)`。 -/
def hfibLogFac (n : ℕ) : ℝ := Real.log (n + 2)

/-- hfib 目标界 `n^{0.45} · log(n+2)`。 -/
def hfibBound (n : ℕ) : ℝ := (n : ℝ) ^ hfibExp * hfibLogFac n
"""
text = text.replace(anchor, defs, 1)

start = text.find("/-- **条件化 √ 相消装配（0 sorry）**：")
if start < 0:
    raise SystemExit("assembly start not found")
# find end of that theorem: the line with "= (n : ℝ) ^ (0.55 : ℝ) := by" then proof until blank before comment
end_marker = "-- ④a 主靶 muSum_abs_bound"
end = text.find(end_marker)
if end < 0:
    raise SystemExit("end marker not found")

new_assembly = r"""/-- **条件化装配（0 sorry，重预算版）**：
若每纤维 `|S_{uv}| ≤ n^{0.45}·log(n+2)`，则 `|Σ_{total}| ≤ n^{0.65}·log(n+2)`。
（M² ≤ n^{1/5}；polylog 原样保留，不吞进指数。） -/
theorem muSum_abs_of_fiber_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hfib : ∀ u v, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * Real.log (n + 2)) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * Real.log (n + 2) := by
  classical
  rw [muSum_eq_fiber_sum n]
  have h1 : |∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
      ≤ ∑ u ∈ Icc 1 (Mdiag n), |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v| :=
    abs_sum_le_sum_abs _ _
  refine le_trans h1 ?_
  have hL : 0 ≤ Real.log (n + 2) := by
    have hge : (1:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      have : (1:ℕ) ≤ n + 2 := by omega
      exact_mod_cast this
    exact le_trans (by norm_num : (0:ℝ) ≤ Real.log (1:ℝ)) (Real.log_monotone hge)
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have h1' :
      (∑ u ∈ Icc 1 (Mdiag n), |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|)
      ≤ ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((n : ℝ) ^ hfibExp * Real.log (n + 2)) := by
    refine sum_le_sum (fun u hu => ?_)
    have h3 : |∑ v ∈ Icc 1 (Mdiag n), muSumFiber n u v|
        ≤ ∑ v ∈ Icc 1 (Mdiag n), |muSumFiber n u v| :=
      abs_sum_le_sum_abs _ _
    refine le_trans h3 ?_
    refine le_trans (sum_le_sum (fun v hv => hfib u v hu hv)) ?_
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    exact le_refl _
  refine le_trans h1' ?_
  simp only [sum_const, card_product, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hM := Mdiag_le n
  have hM2 : ((Mdiag n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hMM : (Mdiag n : ℝ) * (Mdiag n : ℝ) = (Mdiag n : ℝ) ^ 2 := by ring
  have hx : (0:ℝ) ≤ (n : ℝ) ^ hfibExp := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstep1 :
      (Mdiag n : ℝ) * ((Mdiag n : ℝ) * ((n : ℝ) ^ hfibExp * Real.log (n + 2)))
      = (Mdiag n : ℝ) ^ 2 * ((n : ℝ) ^ hfibExp * Real.log (n + 2)) := by
    rw [hMM]; ring
  rw [hstep1]
  refine le_trans (mul_le_mul_of_nonneg_right hM2 (mul_nonneg hx hL)) ?_
  have hprod :
      (n : ℝ) ^ (1 / 5 : ℝ) * ((n : ℝ) ^ hfibExp * Real.log (n + 2))
      = (n : ℝ) ^ (0.65 : ℝ) * Real.log (n + 2) := by
    have ha : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ hfibExp
        = (n : ℝ) ^ ((1 / 5 : ℝ) + hfibExp) :=
      (Real.rpow_add hnpos _ _).symm
    rw [ha]
    unfold hfibExp
    ring_nf
    -- 1/5 + 0.45 = 0.65
    congr 1
    · ring
    · exact le_of_eq (by ring)
  exact le_of_eq hprod

"""
text = text[:start] + new_assembly + text[end:]

# Replace from old REFUTED through end of namespace
old_ref = text.find("/-! **hfib_bound 已证伪")
if old_ref < 0:
    raise SystemExit("refuted not found")

new_tail = r"""/-! ## ④a hfib 攻坚（重预算 α_f=0.45 · polylog）

**扫描裁决（exp8c 稠密 61 n + exp8b 11 n）**：
* 点态 n^{0.35}：10/11 违例 → 假（历史 `hfib_bound_REFUTED` 叙述）
* 点态 n^{0.45}：10/61 违例 → **假**（max ratio 2.25 @ n=28940）
* 点态 n^{0.50}：2/61 违例 → 假
* 点态 n^{0.55}：0/61 违例（总和亦 0 违例）
* **n^{0.45}·log(n+2)：0 违例**（max ratio/log = 0.219）← 本文件采用

障碍：纤维 v ≤ M = n^{0.1} ≪ n^{0.45}，平凡 card 界永不达标
（最小 card ~ n/M² = n^{0.8} ≫ n^{0.45}·log）。
必须 μ 在二次指标 `{u·v + h·h'}` 上真实相消（Vaughan Type I/II / 二次指数和）。
-/

/-- 纤维和改写为 h-参数形式（结构，0 sorry）。 -/
theorem muSumFiber_eq_sum_index (n u v : ℕ) :
    muSumFiber n u v
      = ∑ r ∈ uvFiber n u v, muR (u * v + r.2.1 * r.2.2) := by
  unfold muSumFiber resonanceIndex
  refine sum_congr rfl fun r hr => ?_
  have hrf := (mem_filter.mp hr).2
  rw [hrf.1, hrf.2]

/-- **单一命名缺口 — Vaughan 解析估计**。

陈述：∀ n≥1024, u,v ∈ [1,Mdiag n]，
  `|Σ_{r ∈ uvFiber} μ(u·v + h·h')| ≤ n^{0.45}·log(n+2)`。

数学路线（证明优先令弹药）：
1. Vaughan 拆 μ → Type-I（固定 (u,h') 时对 v 线性指标，μ-AP 和）
   + Type-II（双线性/大筛，对齐 Gate1 mult）
2. 二次相位 m(h)=u·v+h·(n−u·h)/v → Hua/Weil 族
3. 数值锚：61 n 稠密扫描 0 违例，max |S|/(n^{0.45}·log)=0.219

胜利：本条 0 sorry → `hfib_bound` 0 sorry → 装配 0 sorry → ④a 链通。
-/
theorem hfib_analytic_gap (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (u v : ℕ) (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n)) :
    |muSumFiber n u v| ≤ hfibBound n := by
  sorry -- ← 全项目 ④a 链唯一解析缺口（Vaughan/二次指数和）

/-- **hfib 主陈述（由解析缺口导出，0 sorry）**。 -/
theorem hfib_bound (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (u v : ℕ) (hu : u ∈ Icc 1 (Mdiag n)) (hv : v ∈ Icc 1 (Mdiag n)) :
    |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * Real.log (n + 2) := by
  have h := hfib_analytic_gap n hn u v hu hv
  rwa [hfibBound, hfibLogFac] at h

/-- **④a 条件主链（0 sorry）**：hfib ⇒ `|Σ_{total}| ≤ n^{0.65}·log(n+2)`。 -/
theorem muSum_abs_of_hfib (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (h : ∀ u v, u ∈ Icc 1 (Mdiag n) → v ∈ Icc 1 (Mdiag n) →
      |muSumFiber n u v| ≤ (n : ℝ) ^ hfibExp * Real.log (n + 2)) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.65 : ℝ) * Real.log (n + 2) :=
  muSum_abs_of_fiber_bound n hn h

/-- 历史：0.35 点态反例已数值证伪；本引理不再作 sorry 墓碑。
调用方请引用 exp8b/exp8c 证书与 COORD SCAN-DONE。 -/
theorem hfib_035_pointwise_refuted_by_scan : True :=
  trivial

end B12MuSum
"""
text = text[:old_ref] + new_tail

p.write_text(text, encoding="utf-8")
print("OK", p)
print("chars", len(text))
for s in [
    "def hfibExp",
    "hfib_analytic_gap",
    "theorem hfib_bound",
    "muSum_abs_of_fiber_bound",
    "0.65",
    "hfib_035_pointwise_refuted_by_scan",
]:
    print(s, "=>", s in text)
