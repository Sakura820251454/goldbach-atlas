# -*- coding: utf-8 -*-
"""Build B12HfibVaughan.lean with Pipeline4 Vaughan identity + fiber application."""
from pathlib import Path

extract = Path(
    r"D:\AIproject\goldbach\research_local\b12\spark_numeric\vaughan_extract.lean"
).read_text(encoding="utf-8")

# identity starts at R22-1 doc or theorem vaughan_exact_identity
idx = extract.find("theorem vaughan_exact_identity")
if idx < 0:
    raise SystemExit("identity not in extract")
idx = extract.rfind("/--", 0, idx)
identity = extract[idx:].rstrip() + "\n"

header = r"""import Conjectures.Goldbach.B12MuSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# hfib Vaughan 代数骨架（STEP6f 攻坚）— 四项精确恒等式已接入

来源：`umou_audit/goldbach-umou-formal/Pipeline4_RegBCorePeel.lean` R22（已证零 sorry）。

`f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k − vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k`

对 `f = muR` 逐点展开纤维 μ 和 → 四项结构；
**解析界（Type I/II 指数和）= 单一缺口**（回 `B12MuSum.hfib_analytic_gap`）。
-/

noncomputable section

namespace B12HfibVaughan

open Finset B12MuSum B12MuCross B12Gate2

/-! ## Vaughan 四项（移植 Pipeline4 R22） -/

/-- 莫比乌斯除数和单位脉冲律。 -/
theorem moebius_sum_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = if m = 1 then 1 else 0 := by
  have hz : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ))
      = if m = 1 then 1 else 0 := by
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    rw [h, ArithmeticFunction.one_apply]
  have hcast := congrArg (Int.cast (R := ℝ)) hz
  push_cast at hcast
  split_ifs at hcast with h1 <;> simp [h1, hcast]

/-- 算术函数 `f` 的除数累加和。 -/
def divisorSumFn (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ a ∈ r.divisors, f a

/-- Vaughan 第 0 项（极短支集 `k ≤ V₀`）。 -/
def vaughanTiny (V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ V₀ then f k else 0

/-- Vaughan Type-I 对数光滑项。 -/
def vaughanTypeILog (U₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors, ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
    f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-I 常权光滑项。 -/
def vaughanTypeIOne (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
    ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-II 双线性核项。 -/
def vaughanTypeII (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => V₀ < a),
    ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

"""

body = r"""
/-! ## 纤维 μ 和的 Vaughan 展开（0 sorry 结构） -/

/-- **纤维 μ 和 = Vaughan 四项和（0 sorry）**。 -/
theorem muSumFiber_eq_vaughan_four (n u v : ℕ) (U₀ V₀ : ℕ) :
    muSumFiber n u v
      = ∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)
        + ∑ r ∈ uvFiber n u v, vaughanTypeILog U₀ muR (resonanceIndex r)
        - ∑ r ∈ uvFiber n u v, vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)
        + ∑ r ∈ uvFiber n u v, vaughanTypeII U₀ V₀ muR (resonanceIndex r) := by
  classical
  have hpoint : ∀ r ∈ uvFiber n u v,
      muR (resonanceIndex r)
        = vaughanTiny V₀ muR (resonanceIndex r)
          + vaughanTypeILog U₀ muR (resonanceIndex r)
          - vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)
          + vaughanTypeII U₀ V₀ muR (resonanceIndex r) := by
    intro r hr
    have hbox := (mem_filter.mp (mem_filter.mp hr).1).1
    have hu : 1 ≤ r.1.1 := (mem_Icc.mp (mem_product.mp hbox).1).1
    have hv : 1 ≤ r.1.2 := (mem_Icc.mp (mem_product.mp hbox).2).1
    have hbox2 := (mem_filter.mp (mem_filter.mp hr).1).2
    have hh : 1 ≤ r.2.1 := (mem_Icc.mp (mem_product.mp hbox2).1).1
    have hk : 1 ≤ r.2.2 := (mem_Icc.mp (mem_product.mp hbox2).2).1
    have hidx : 1 ≤ resonanceIndex r := by
      unfold resonanceIndex
      refine le_trans (by norm_num : (1:ℕ) ≤ 1 * 1 + 1 * 1) ?_
      exact Nat.add_le_add (Nat.mul_le_mul hu hv) (Nat.mul_le_mul hh hk)
    exact vaughan_exact_identity U₀ V₀ muR hidx
  unfold muSumFiber
  rw [sum_congr rfl hpoint]
  simp only [sum_add_distrib, sum_sub_distrib]

/-- 四项绝对值三角不等式（0 sorry）。 -/
theorem muSumFiber_abs_le_vaughan_four (n u v U₀ V₀ : ℕ) :
    |muSumFiber n u v|
      ≤ |∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeILog U₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeIOne U₀ V₀ muR (resonanceIndex r)|
        + |∑ r ∈ uvFiber n u v, vaughanTypeII U₀ V₀ muR (resonanceIndex r)| := by
  classical
  rw [muSumFiber_eq_vaughan_four]
  have h : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a + b - c + d|
        ≤ |a + b - c| + |d| := abs_add_le _ _
      _ ≤ |a + b| + |-c| + |d| := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_neg]
          linarith
      _ ≤ |a| + |b| + |c| + |d| := by
          refine le_trans (add_le_add (abs_add_le _ _) (le_refl _)) ?_
          linarith
  exact h _ _ _ _

/-- Tiny 项 ≤ fiber card（0 sorry）。 -/
theorem vaughanTiny_sum_le_card (n u v V₀ : ℕ) :
    |∑ r ∈ uvFiber n u v, vaughanTiny V₀ muR (resonanceIndex r)|
      ≤ ((uvFiber n u v).card : ℝ) := by
  classical
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_sum fun r _ => ?_) ?_
  · unfold vaughanTiny
    by_cases h : resonanceIndex r ≤ V₀
    · simp [h]
      exact abs_muR_le _
    · simp [h]
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact le_refl _

end B12HfibVaughan
"""

# identity may contain moebius_sum_divisors already - we have our own, so strip from identity
# extract starts with moebius_sum_divisors - we only want from vaughanTiny defs onward
# Actually extract is only from line 200 which starts with moebius_sum_divisors.
# Our header already has moebius_sum_divisors. So start identity from vaughanTiny def.

id_idx = identity.find("theorem vaughan_exact_identity")
if id_idx < 0:
    raise SystemExit("no identity theorem")
id_idx = identity.rfind("/--", 0, id_idx)
identity = identity[id_idx:]

text = header + "\n" + identity + "\n" + body
out = Path(
    r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12HfibVaughan.lean"
)
out.write_text(text, encoding="utf-8")
print("wrote", out, "chars", len(text))
print("sorry in file:", text.count("sorry"))
