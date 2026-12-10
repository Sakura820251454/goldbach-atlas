import Conjectures.Goldbach.B12MuSum

/-! # STEP7-B1 — fiberL2 结构恒等式（数值发现的形式化）

数值枚举（`research_local/b12/fiberL2_num/`，35 个 n 含 10²–10⁶ 全验证）发现：
纤维内指标碰撞恰为对合 `h ↦ n/u − h`（需 `u ∣ n`），即

* `resonanceIndex r = resonanceIndex s ∧ r.2.1 ≠ s.2.1 ⇒ u * (r.2.1 + s.2.1) = n`。

推论：`u ∤ n` 时纤维内指标映射单射（无碰撞对）；`u ∣ n` 且 `h + h' = n/u`
时指标必相等（对合反向）——`E_off` 的碰撞部分 `2·N_reflect` 由此可数。
另收录弹药恒等式（RoughFifthBridge 逐点形式的通用版）：`Ω(m) ≤ 4` 时
`2·[素数] = 1 − λ(m) − 2·[Ω=3]`。
-/

noncomputable section

namespace B12FiberL2Struct

open Finset B12MuCross B12MuSum B12Gate2

/-- 纤维成员的指标方程：`r ∈ uvFiber n u v ⇒ u * r.2.1 + v * r.2.2 = n`。 -/
theorem uvFiber_eqn {n u v : ℕ} {r : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) : u * r.2.1 + v * r.2.2 = n := by
  have hres := (mem_filter.mp hr).1
  have huv := (mem_filter.mp hr).2
  have heq := (mem_filter.mp hres).2
  rw [huv.1, huv.2] at heq
  exact heq

/-- 纤维成员的 `h` 项非负：`u * r.2.1 ≤ n`（供 ℕ→ℤ 减法转换）。 -/
theorem uvFiber_uh_le {n u v : ℕ} {r : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) : u * r.2.1 ≤ n := by
  have h := uvFiber_eqn hr
  omega

/-- 纤维成员的 `v ≥ 1`（共振箱 `Icc 1 M` 下界）。 -/
theorem uvFiber_v_pos {n u v : ℕ} {r : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) : 1 ≤ v := by
  have hres := (mem_filter.mp hr).1
  have huv := (mem_filter.mp hr).2
  have hbox := (mem_filter.mp hres).1
  have hmem := mem_product.mp hbox
  have hv := (mem_Icc.mp (mem_product.mp hmem.1).2).1
  rw [← huv.2]
  exact hv

/-- **碰撞即对合**（数值 35 个 n 全验证的恒等式）：
同一纤维内两个不同 `h` 的指标相等 ⇒ `u * (h + h') = n`
（故 `u ∣ n`，对合元为 `n/u − h`）。 -/
theorem collision_involution {n u v : ℕ} (r s : ((ℕ × ℕ) × (ℕ × ℕ)))
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v)
    (hne : r.2.1 ≠ s.2.1) (heq : resonanceIndex r = resonanceIndex s) :
    u * (r.2.1 + s.2.1) = n := by
  -- 指标恒等式（B12MuSum 既有）：v*(I − u*v) = h*(n − u*h)
  have hIR := index_fiber_identity n u v r hr
  have hIS := index_fiber_identity n u v s hs
  rw [heq] at hIR
  have hprod : r.2.1 * (n - u * r.2.1) = s.2.1 * (n - u * s.2.1) := by
    linarith
  -- ℕ 减法转 ℤ（两侧被减数均 ≤ n）
  have hleR := uvFiber_uh_le hr
  have hleS := uvFiber_uh_le hs
  have hz : (r.2.1 : ℤ) * ((n : ℤ) - ((u * r.2.1 : ℕ) : ℤ))
      = (s.2.1 : ℤ) * ((n : ℤ) - ((u * s.2.1 : ℕ) : ℤ)) := by
    rw [← Nat.cast_sub hleR, ← Nat.cast_sub hleS]
    exact_mod_cast hprod
  -- 因式分解：(a−b)·(n − u·(a+b)) = 0
  have hfac : ((r.2.1 : ℤ) - s.2.1)
      * ((n : ℤ) - (u : ℤ) * ((r.2.1 : ℤ) + s.2.1)) = 0 := by
    have h := hz
    push_cast at h ⊢
    ring_nf at h ⊢
    linarith
  -- a ≠ b（ℤ）⇒ 第二因子为 0
  have hne' : (r.2.1 : ℤ) ≠ s.2.1 := by
    exact_mod_cast hne
  have hz2 : ((n : ℤ) - (u : ℤ) * ((r.2.1 : ℤ) + s.2.1)) = 0 := by
    rcases (Int.mul_eq_zero.mp hfac) with h1 | h1
    · exact absurd (Int.sub_eq_zero.mp h1) hne'
    · exact h1
  have hcast : (n : ℤ) = (u : ℤ) * ((r.2.1 : ℤ) + s.2.1) := by linarith
  exact_mod_cast hcast.symm

/-- 推论：`u ∤ n` 时纤维内指标映射单射（无对合碰撞）。 -/
theorem uvFiber_index_injective_of_not_dvd {n u v : ℕ}
    (hu : ¬u ∣ n) (r s : ((ℕ × ℕ) × (ℕ × ℕ)))
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v)
    (heq : resonanceIndex r = resonanceIndex s) : r.2.1 = s.2.1 := by
  by_contra hne
  exact hu ⟨r.2.1 + s.2.1, (collision_involution r s hr hs hne heq).symm⟩

/-- 对合反向：`u * (h + h') = n` ⇒ 两指标相等（`h + h' = n/u` 是
`I(h) = I(h')` 的充要条件之「充分」半；必要半即 `collision_involution`）。 -/
theorem involution_index_eq {n u v : ℕ} (r s : ((ℕ × ℕ) × (ℕ × ℕ)))
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v)
    (hsum : u * (r.2.1 + s.2.1) = n) :
    resonanceIndex r = resonanceIndex s := by
  have hIR := index_fiber_identity n u v r hr
  have hIS := index_fiber_identity n u v s hs
  -- n − u*h_r = u*h_s 与 n − u*h_s = u*h_r
  -- （先把 hsum 展成线性原子 u*h_r + u*h_s = n，omega 只做线性算术）
  have hsum' : u * r.2.1 + u * s.2.1 = n := by
    rw [← Nat.mul_add]
    exact hsum
  have hsub1 : n - u * r.2.1 = u * s.2.1 := by omega
  have hsub2 : n - u * s.2.1 = u * r.2.1 := by omega
  -- 右端相等：h_r·(u·h_s) = h_s·(u·h_r)
  have hprod : r.2.1 * (n - u * r.2.1) = s.2.1 * (n - u * s.2.1) := by
    rw [hsub1, hsub2]
    ring
  have hv : 1 ≤ v := uvFiber_v_pos hr
  have hL : v * (resonanceIndex r - u * v)
      = v * (resonanceIndex s - u * v) := by
    rw [hIR, hIS, hprod]
  have hsub : resonanceIndex r - u * v = resonanceIndex s - u * v :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) hL
  -- u*v ≤ 两侧指标（指标 = u*v + h*h'）
  have hgeR : u * v ≤ resonanceIndex r := by
    unfold resonanceIndex
    have huv := (mem_filter.mp hr).2
    rw [huv.1, huv.2]
    exact Nat.le_add_right _ _
  have hgeS : u * v ≤ resonanceIndex s := by
    unfold resonanceIndex
    have huv := (mem_filter.mp hs).2
    rw [huv.1, huv.2]
    exact Nat.le_add_right _ _
  calc resonanceIndex r
      = (resonanceIndex r - u * v) + u * v := (Nat.sub_add_cancel hgeR).symm
    _ = (resonanceIndex s - u * v) + u * v := by rw [hsub]
    _ = resonanceIndex s := Nat.sub_add_cancel hgeS

/-- 弹药恒等式（RoughFifthBridge 逐点形式的通用版）：
`cardFactors m ≤ 4` 时 `2·[素数 m] = 1 − λ(m) − 2·[Ω(m)=3]`。
数值侧已用于纤维 `Ω≤4` 子集的分层账本（adversary_partC，0 失配）。 -/
theorem liouville_layer4 (m : ℕ) (hm : 1 < m)
    (h4 : ArithmeticFunction.cardFactors m ≤ 4) :
    (2 : ℝ) * (if Nat.Prime m then (1 : ℝ) else 0)
      = 1 - (ArithmeticFunction.liouville m : ℝ)
        - 2 * (if ArithmeticFunction.cardFactors m = 3 then (1 : ℝ) else 0) := by
  have h1 : 1 ≤ ArithmeticFunction.cardFactors m :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hm
  have hP : Nat.Prime m ↔ ArithmeticFunction.cardFactors m = 1 :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.symm
  have hrw : (if Nat.Prime m then (1 : ℝ) else 0)
      = (if ArithmeticFunction.cardFactors m = 1 then (1 : ℝ) else 0) := by
    by_cases hp : Nat.Prime m
    · simp [hp, hP.1 hp]
    · simp [hp]
  have hL : (ArithmeticFunction.liouville m : ℝ)
      = (-1 : ℝ) ^ ArithmeticFunction.cardFactors m := by
    rw [ArithmeticFunction.liouville_apply (n := m) (by omega : m ≠ 0)]
    push_cast
    ring
  rw [hrw, hL]
  interval_cases h : ArithmeticFunction.cardFactors m <;> norm_num

end B12FiberL2Struct
