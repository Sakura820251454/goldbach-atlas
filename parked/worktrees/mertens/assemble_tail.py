#!/usr/bin/env python3
"""Assemble MertensTailJs32.lean from chain blocks + budget + slices + main."""
import pickle
from pathlib import Path

blocks = pickle.loads(
    Path(r"D:\AIproject\goldbach\research_local\mertens\chain_blocks.pkl").read_bytes()
)

header = r"""import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b

/-!
# L-goldbach-mertens-tail-js32

Johnston-Starichkova Lemma 3.2 tail for `x > 10^12`.

* upper `(10^12, exp 100]`: `Task7e2611df`
* both sides `x > 10^15`: `Task19b04fac`
* lower `[10^14, 10^15]`: `Task647b6b0`
* lower `(10^12, 10^14]`: epsilon=0.008 generalization of the G6 TailTransfer
  chain (Schoenfeld on `sqrt t`, budget `1/(sqrt n log n)+1/n <= 2.964e-6/log n`)
-/

namespace MertensTail12

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

/-- Schoenfeld under RH (same as Task647 TailTransfer.schoenfeld_psi_large). -/
private lemma schoenfeld_psi_large {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9,
    Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 < x := hx₀.trans_lt (by
    rcases le_or_lt x 0 with h | h
    · linarith
    · exact lt_of_le_of_lt hx₀ (by simpa using h))
  -- simpler: use rpow
  have hq0 : 0 ≤ q := hq
  have key : q ≤ x ^ ((a : ℝ) / b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx0)]
    -- q^b ≤ x₀^a ≤ x^a → q ≤ x^{a/b}
    have h1 : (q : ℝ) ^ b ≤ x ^ a :=
      le_trans (by exact_mod_cast h) (pow_le_pow_left₀ hx₀ hx a)
    -- q ≤ x^{a/b} from q^b ≤ x^a
    have h2 : (q : ℝ) ≤ x ^ ((a : ℝ) / b) := by
      rw [Real.rpow_def_of_pos hx0]
      -- fallback nlinarith after converting
      have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
      have hq1 : 0 ≤ (q : ℝ) := hq0
      have hxb : 0 < x ^ ((a : ℝ) / b) := Real.rpow_pos_of_pos hx0 _
      -- (x^{a/b})^b = x^a
      have hpow : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx0)]
        field_simp
        ring
      -- q^b ≤ (x^{a/b})^b → q ≤ x^{a/b}
      have hmono := Real.rpow_le_rpow_iff hq1 (Real.rpow_nonneg (le_of_lt hx0) _) hb0.le
      -- use pow_le_pow_iff
      have hpb := (pow_le_pow_iff_right₀ hb0).mp (le_trans h1 (le_of_eq hpow.symm))
      simpa using hpb
    exact h2
  exact key

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

/-- odd k-th tail of psi-theta split. -/
private noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K (Nat.log 2 t)).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / k))

private lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun k _ => Chebyshev.theta_nonneg _

private lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have hN3 : 3 ≤ Nat.log 2 t := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by positivity)]
    have h := (show (2 : ℝ) ^ 3 ≤ t from by linarith)
    exact_mod_cast h
  set N : ℕ := Nat.log 2 t with hN
  -- psi t = psi sqrt t + sum_{k=2}^N theta(t^{1/k})
  have hpsi := Chebyshev.psi_eq_theta_add_sum_theta (le_of_lt ht0)
  -- split k=2 and odd k≥3
  sorry

private lemma oddTail_five_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ t ^ (1 / 5 : ℝ) * Real.log t := by
  sorry

end MertensTail12

-- placeholder assembly: full chain blocks appended via second writer
"""

# 实际上 oddTail/psi_sub_theta_split 应从 647 原样拷贝
# 用 pickle 中的 odd_block 替换手写 skeleton

body = header
# 手写 header 只到 namespace 开头，odd_block 从 647 拷
# 重新结构：

ns_open = r"""import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Task7e2611df8d15610ba31960b9
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b

/-!
# L-goldbach-mertens-tail-js32

JS Lemma 3.2 tail for x > 10^12.

* upper (10^12, exp 100]: Task7e2611df
* both sides x > 10^15: Task19b04fac
* lower [10^14, 10^15]: Task647b6b0
* lower (10^12, 10^14]: epsilon=0.008 G6 TailTransfer chain at 10^12
-/

namespace MertensTail12

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

-- ===== helpers copied from Task647 (public names avoided) =====

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9,
    Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma schoenfeld_psi_large {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := le_trans hx₀ hx
  have h1 : (q : ℝ) ^ b ≤ x ^ a :=
    le_trans (by exact_mod_cast h) (pow_le_pow_left₀ hx₀ hx a)
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    field_simp
  have hpb := (pow_le_pow_iff_right₀ hb').mp (le_trans h1 (le_of_eq hpow.symm))
  simpa using hpb

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

-- oddTail + split from 647
"""

# odd_block 从 647 已含 oddTail 定义与 psi_sub_theta_split，但它引用了 rpow_lb 等
# 直接拼 odd_block

budget = r"""
/-- Budget when 1.00/(sqrt n log n) + 1/n fits under 2.964e-6/log n for n >= 10^12. -/
lemma budget_094 {n : ℕ} (hn : (10 : ℝ) ^ (12 : ℕ) ≤ n) :
    (1 : ℝ) / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) + 1 / (n : ℝ) ≤
      (2.964e-6 : ℝ) / Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hroot : (1000000 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ 12).trans hn)
  have h1 : (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 1000000 :=
    one_div_le_one_div_of_le (by positivity) hroot
  have h2 : Real.log (n : ℝ) / n ≤ 28 / 1000000000000 := by
    have hA : (3 : ℝ) ≤ 1000000000000 := by norm_num
    have hB : (3 : ℝ) ≤ (n : ℝ) := by linarith
    have hf : Real.log (n : ℝ) / n ≤ Real.log 1000000000000 / 1000000000000 :=
      Real.log_div_self_antitoneOn hA hB hn.le le_rfl
    have hL12 : Real.log (1000000000000 : ℝ) ≤ 28 := by
      rw [show (1000000000000 : ℝ) = 10 ^ 12 by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hd : Real.log 1000000000000 / 1000000000000 ≤ 28 / 1000000000000 :=
      div_le_div_of_nonneg_right hL12 (by norm_num)
    linarith [hf, hd]
  have hsum : (1 : ℝ) / 1000000 + 28 / 1000000000000 ≤ 2.964e-6 := by norm_num
  have htarget : (1 : ℝ) / Real.sqrt (n : ℝ) + Real.log (n : ℝ) / n ≤ 2.964e-6 := by
    linarith [h1, h2, hsum]
  apply (le_div_iff₀ hL).2
  linarith [htarget]

/-- Lower slice (10^12, 10^14]. Remaining gap: psi 0.94 above 10^12 leaf. -/
lemma lower_12_14 (x : ℝ) (hlo : (10 : ℝ) ^ (12 : ℕ) < x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Real.log (Real.log x) + MertensLowerTransfer.M -
      (2.964e-6 : ℝ) / Real.log x ≤
      MertensLowerTransfer.strictSum x := by
  sorry

end MertensTail12

theorem Conjectures.Goldbach.MertensTailJs32 :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
    ∀ x : ℝ, (10 : ℝ) ^ (12 : ℕ) < x →
      Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x) := by
  intro x hx
  by_cases h15 : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · refine ⟨?_, ?_⟩
    · by_cases h14 : x ≤ (10 : ℝ) ^ (14 : ℕ)
      · exact MertensTail12.lower_12_14 x hx h14
      · have hge : (10 : ℝ) ^ (14 : ℕ) ≤ x := le_of_lt (lt_of_not_le h14)
        exact Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b x hx h15 hge
    · have hexp : x ≤ Real.exp (100 : ℝ) := by
        have h15e : (10 : ℝ) ^ (15 : ℕ) ≤ Real.exp (100 : ℝ) := by
          have h10 : (10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_one]
          calc (10 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) :=
              pow_le_pow_left (by linarith [Real.exp_one_gt_one]) h10 15
            _ = Real.exp (15 : ℝ) := by rw [← Real.exp_nat_mul]; ring
            _ ≤ Real.exp (100 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        exact h15.trans h15e
      exact Conjectures.Cuts.Task7e2611df8d15610ba31960b9 x hx hexp
  · exact Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b x (lt_of_not_le h15)
"""

# odd_block 引用了 647 的 private 名，我们放在同 namespace 拷贝
# 但 odd_block 内部可能引用 TailTransfer 之外的东西
# 检查 odd_block 是否自包含

print("odd_block head:", blocks["odd_block"][:200])
print("odd_block has psi_sub", "psi_sub_theta_split" in blocks["odd_block"])

# 拼装：ns_open 的 helpers（手写） + odd_block 去掉重复 private 头
# odd_block 从 L397 开始是 oddTail def，L437 psi_sub_theta_split
# 它可能用到 card_Icc_odd 等

# 简化：完整 647 private 链按顺序插入
chain = "\n".join([
    blocks["odd_block"],  # 397-553
    blocks["abel"],       # 554-585
    blocks["log_sqrt"],   # 671-684 新
    blocks["psi_sqrt"],   # 685-735 ε=0.008
    blocks["odd_five"],   # 736-777
    blocks["pp_bounds"],  # 778-795 0.992
    blocks["int_sqrt"],   # 796-874
    blocks["pp_end"],     # 875-899
    blocks["pp_tail"],    # 900-951
    blocks["psi_tail"],   # 952-968
    blocks["mertens_neg"],# 969-1026
])

# ns_open 里手写的 log_four 等与 odd_block 可能冲突？
# odd_block 从 oddTail 开始，不含 log_four
# log_sqrt 用 log_ten_bounds - 已在 ns_open

full = ns_open + "\n" + chain + "\n" + budget + "\nend MertensTail12\n\n"
# main 中 lower_12_14 在 budget 前需要 - 调整顺序：budget 先，然后 lower 在 ns 内
# 当前 budget 含 lower_12_14 和 end ns —— 但 ns_open 已开 ns，chain 在 ns 内，
# budget 也在 ns 内直到 end。ns_open 末尾没有 end，chain 无 end，budget 有 end。
# 检查 ns_open 是否 end —— 没有。good.

# 但 ns_open 的手写 helpers 后直接接 odd_block，odd_block 可能以 def 开头 ok

out = Path(r'D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\MertensTailJs32.lean')
data = full.replace(crnl, nl) if False else full
data = full
out.write_text(data, encoding='utf-8')
print('wrote', out, 'bytes', out.stat().st_size, 'lines', data.count(chr(10)) + 1)
for i, line in enumerate(data.splitlines(), 1):
    if 'sorry' in line:
        print('sorry L%d: %s' % (i, line.strip()[:120]))
