import Conjectures.Goldbach.B12FreqMult
import Conjectures.Goldbach.FrontierType2B2B3ShortStep

/-!
# STEP6d Gate2 — 无符号对角界 + 方差交叉项目标

* ① `Σ_res |w| ≤ n^{6/5+ε}` — 0 sorry
* ② 方差交叉项 — 一条显式 sorry
* Kill：指数 ≥ 3/2 转乙；闸 a：衔接 Gate1 `B12FreqMult`
-/

noncomputable section

set_option maxHeartbeats 4000000

namespace B12Gate2

open Finset B12FreqMult

def unsignedExp : ℝ := (6 : ℝ) / 5
def killExp : ℝ := (3 : ℝ) / 2

theorem exp_below_kill : unsignedExp < killExp := by
  unfold unsignedExp killExp
  norm_num

/-- Soft power. -/
def softPow (n : ℕ) (ε : ℝ) : ℝ := (n : ℝ) ^ ε

/-- `n^(a+b) = n^a * n^b` for `0 < n`. -/
theorem rpow_add_eq {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (n : ℝ) ^ (a + b) = (n : ℝ) ^ a * (n : ℝ) ^ b :=
  Real.rpow_add (by exact_mod_cast hn) a b

/-- `n ≥ 1` and `a ≤ b` imply `n^a ≤ n^b`. -/
theorem rpow_mono {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

def Mdiag (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊

theorem Mdiag_le (n : ℕ) : (Mdiag n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
  unfold Mdiag
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (by positivity) _))

/-- 共振四元组：`u·h + v·h' = n`。 -/
def resonance (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let M := Mdiag n
  (((Icc 1 M) ×ˢ (Icc 1 M)) ×ˢ ((Icc 1 (n / M)) ×ˢ (Icc 1 (n / M)))).filter
    (fun p => p.1.1 * p.2.1 + p.1.2 * p.2.2 = n)

/-- 固定 `(u,v)` 纤维 ≤ `n/M`。 -/
theorem fiber_le (n M u v : ℕ) (hv : 1 ≤ v) :
    ((((Icc 1 (n / M)) ×ˢ (Icc 1 (n / M))).filter
      (fun p => u * p.1 + v * p.2 = n))).card ≤ n / M := by
  refine le_trans
    (card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
      (fun p hp => by
        have h := Finset.mem_filter.mp hp
        exact (Finset.mem_product.mp h.1).1)
      (fun p hp q hq hij => by
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have hpe : u * p.1 + v * p.2 = n := hp'.2
        have hqe : u * q.1 + v * q.2 = n := hq'.2
        have h1 : p.1 = q.1 := by
          change p.1 = q.1
          exact hij
        have hqe2 : u * p.1 + v * q.2 = n := by
          rw [h1]
          exact hqe
        have hv0 : 0 < v := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv
        have hmul : v * p.2 = v * q.2 := by
          omega
        have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hv0 hmul
        exact Prod.ext h1 h2))
    (by simp [Nat.card_Icc])

theorem resonance_card_le (n : ℕ) :
    (resonance n).card ≤ Mdiag n ^ 2 * (n / Mdiag n) := by
  classical
  set M := Mdiag n with hMdef
  let img : Finset (ℕ × ℕ × ℕ) :=
    (Icc 1 M) ×ˢ (Icc 1 M) ×ˢ (Icc 1 (n / M))
  have hinj : Set.InjOn
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.1, p.1.2, p.2.1))
      (resonance n : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro p hp q hq heq
    have hpe : p.1.1 * p.2.1 + p.1.2 * p.2.2 = n := (mem_filter.mp hp).2
    have hqe : q.1.1 * q.2.1 + q.1.2 * q.2.2 = n := (mem_filter.mp hq).2
    have h123 : (p.1.1, p.1.2, p.2.1) = (q.1.1, q.1.2, q.2.1) := by
      dsimp only at heq
      exact heq
    have h1 : p.1.1 = q.1.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h123
    have h2 : p.1.2 = q.1.2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h123
    have h3 : p.2.1 = q.2.1 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h123
    have hpair := mem_product.mp (mem_filter.mp hp).1
    have hleft := mem_product.mp hpair.1
    have hv : 1 ≤ p.1.2 := (mem_Icc.mp hleft.2).1
    have hv0 : 0 < p.1.2 := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv
    have h4 : p.2.2 = q.2.2 := by
      have hpe2 : p.1.2 * p.2.2 = n - p.1.1 * p.2.1 := by omega
      have hqe2 : q.1.2 * q.2.2 = n - q.1.1 * q.2.1 := by omega
      rw [← h1, ← h2, ← h3] at hqe2
      have hmul : p.1.2 * p.2.2 = p.1.2 * q.2.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hv0 (by simpa [mul_comm] using hmul)
    exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  have himg : ∀ p ∈ resonance n,
      (p.1.1, p.1.2, p.2.1) ∈ img := by
    intro p hp
    have hmem := mem_product.mp (mem_filter.mp hp).1
    have hleft := mem_product.mp hmem.1
    have hright := mem_product.mp hmem.2
    have hu := mem_Icc.mp hleft.1
    have hv := mem_Icc.mp hleft.2
    have hh := mem_Icc.mp hright.1
    simp only [img, mem_product, mem_Icc]
    exact ⟨hu, hv, hh⟩
  refine le_trans (card_le_card_of_injOn _ himg hinj) ?_
  simp only [img, card_product, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact le_of_eq (by ring)

/-- **① 无符号对角界（0 sorry）**。 -/
theorem unsigned_diag_bound (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, |w r| ≤ softPow n (ε / 4)) :
    (∑ r ∈ resonance n, |w r|) ≤ (n : ℝ) ^ (unsignedExp + ε) := by
  set_option maxHeartbeats 2000000 in
  have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnpos' : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hsum : (∑ r ∈ resonance n, |w r|)
      ≤ (resonance n).card • softPow n (ε / 4) :=
    sum_le_card_nsmul _ _ _ (fun r hr => (hw r hr).trans (le_refl _))
  have hM := Mdiag_le n
  have hM2 : ((Mdiag n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    calc (Mdiag n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
      _ = (n : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        ring_nf
  have hdiv : ((n / Mdiag n : ℕ) : ℝ) ≤ (n : ℝ) :=
    mod_cast (Nat.div_le_self n (Mdiag n))
  have hcardR : ((resonance n).card : ℝ) ≤ (n : ℝ) ^ unsignedExp := by
    have h := resonance_card_le n
    refine le_trans (Nat.cast_le.mpr h) ?_
    calc ↑(Mdiag n ^ 2 * (n / Mdiag n))
        = (Mdiag n : ℝ) ^ 2 * ((n / Mdiag n : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow]
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * ((n / Mdiag n : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hM2 (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hn0 _)
      _ = (n : ℝ) ^ ((1 / 5 : ℝ) + 1) := by
          have hstep : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ)
              = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          rw [hstep]
          exact (rpow_add_eq (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hn)) _ _).symm
      _ = (n : ℝ) ^ unsignedExp := by
        unfold unsignedExp
        ring
  have hsoft : softPow n (ε / 4) = (n : ℝ) ^ (ε / 4) := rfl
  calc (∑ r ∈ resonance n, |w r|)
      ≤ (resonance n).card • softPow n (ε / 4) := hsum
    _ = ((resonance n).card : ℝ) * softPow n (ε / 4) := by
      rw [nsmul_eq_mul]
    _ = ((resonance n).card : ℝ) * (n : ℝ) ^ (ε / 4) := by
      rw [hsoft]
    _ ≤ (n : ℝ) ^ unsignedExp * (n : ℝ) ^ (ε / 4) :=
      mul_le_mul_of_nonneg_right hcardR (Real.rpow_nonneg hn0 _)
    _ = (n : ℝ) ^ (unsignedExp + ε / 4) := by
      exact (rpow_add_eq (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hn)) _ _).symm
    _ ≤ (n : ℝ) ^ (unsignedExp + ε) := by
      refine rpow_mono hn ?_
      unfold unsignedExp
      linarith

/-- **② 方差交叉项 — 显式 sorry 目标（陈述已修：μ 符号写死进类型）**。

原 hdom 形态（`|cross| ≤ |w||w'|`）**不可证**——允许全正 cross，与 L¹ 无符号 n^{1.2} 冲突。
现将 `cross r r' := μ(ι r)·μ(ι r')·w r·w r'` 写死（μ 进定义，非假设）。
ι = frequency index（装配时对齐 B12MuCross.resonanceIndex）。
胜利条件：∃δ ≤ 0.08，6/5+δ < 3/2；校准用 RMS n^{0.60}，禁用点态 n^{-1.34}。 -/
theorem variance_cross_term_le (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (ι : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ) :
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        if r = r' then 0
        else ((ArithmeticFunction.moebius (ι r) : ℝ) *
              (ArithmeticFunction.moebius (ι r') : ℝ) * w r * w r'))
      ≤ (n : ℝ) ^ (unsignedExp + ε) := by
  sorry

theorem gate2_shape : unsignedExp < killExp := exp_below_kill

end B12Gate2
