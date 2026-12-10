import Conjectures.Goldbach.B12HfibVaughan
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# STEP7 fiberL2 — L² 纤维和（b12 hfib 缺口地基 · 矩方法主攻）

**定案陈述（61 点数值扫描 + exp9 复扫背书）**：
`fiberL2 n = Σ_{u,v ≤ M} S_uv² ≤ n^{1.0} · log²(n+2)`，
其中 `S_uv = Σ_{r ∈ uvFiber n u v} μ(u·v + h·h')`。

**结构路线（本文件，0 sorry 于代数/计数层）**：
1. 二阶矩展开 `fiberL2 = fiberL2Diag + fiberL2Off`（对角 Σμ² + 非对角 r≠r' 双和）
2. 对角 ≤ card(resonance)（|μ|≤1 平凡）
3. **计数界** `card(resonance) ≤ cardBound := n·(1+log M)² + M²`
   （纤维 residue 类计数：card(uvFiber) ≤ H·gcd(u,v)/v + 1；τ(v)/v 和 ≤ (1+log M)² 走 Mathlib harmonic）
4. 主定理 `fiberL2 ≤ n^{1.0}·log²` = 对角链 + **单条显式缺口**
   `fiberL2Off ≤ n·log² − cardBound`（非对角 ≲ 对角水平，预算形）

**纪律（总控弹药 2026-12-10）**：
* 非对角缺口是 **Chowla 邻域开放数学**：任何只用 Type I/筛权重信息的证明都排除不了
  P\*（无中等素因子）对手——本 sorry 保持开口、不冒充筛法可证；结构层（分解/对角/计数）
  只用整数整除与 |μ|≤1，不依赖任何筛信息，故不被 P\* 击穿。
* **不走逐对 L¹ 路线**：分层 Möbius 逐对损失 16–41×（弹药硬墙）、Vaughan L¹ 已数值判死
  （ratio 1.14）——本文件的缺口是**聚合预算形**（数值余量 ~48× @ n=1024，exp9 T2 全绿），
  不是逐项界。
* 反例对手：Selberg u_ν / nu_rough；粗数 μ（全素因子>20）压力测试 exp9b 亦 0 违例。

**数值（exp9，2026-12-10）**：n∈{1024…10⁶} 全采样：
T0 fiberL2≤n·log² 0 违例（max ratio 0.047）；T1 card≤cardBound 0 违例（card/cardB ≤0.35）；
T2 off≤预算 0 违例（off ~±10⁵ vs 预算 ≥10⁶）；T3 residue 计数 0 违例。
-/

noncomputable section

namespace B12FiberL2

open Finset B12MuSum B12MuCross B12Gate2

set_option maxHeartbeats 4000000

/-! ## 1. 二阶矩展开：fiberL2 = 对角 + 非对角 -/

/-- 纤维二阶矩对角部分（全局按共振集）：`Σ_{r ∈ resonance} μ(ι r)²`。 -/
def fiberL2Diag (n : ℕ) : ℝ :=
  ∑ r ∈ resonance n, muR (resonanceIndex r) ^ 2

/-- 纤维二阶矩非对角部分（按 (u,v) 纤维分组，r ≠ r' 的 μ-乘积双和）。 -/
def fiberL2Off (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ r' ∈ uvFiber n u v,
      if r' = r then 0 else muR (resonanceIndex r) * muR (resonanceIndex r')

/-- 单纤维平方 = 对角 + 非对角（0 sorry）。 -/
theorem muSumFiber_sq_eq_diag_off (n u v : ℕ) :
    (muSumFiber n u v) ^ 2 =
      (∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2) +
      ∑ r ∈ uvFiber n u v, ∑ r' ∈ uvFiber n u v,
        if r' = r then 0 else muR (resonanceIndex r) * muR (resonanceIndex r') := by
  classical
  unfold muSumFiber
  set F := uvFiber n u v with hF
  have key : ∀ r r' : ((ℕ × ℕ) × (ℕ × ℕ)),
      (if r' = r then 0 else muR (resonanceIndex r) * muR (resonanceIndex r'))
        = muR (resonanceIndex r) * muR (resonanceIndex r')
          - (if r' = r then muR (resonanceIndex r) * muR (resonanceIndex r') else 0) := by
    intro r r'
    by_cases h : r' = r <;> simp [h]
  have inner : ∀ r ∈ F,
      (∑ r' ∈ F, muR (resonanceIndex r) * muR (resonanceIndex r'))
        = muR (resonanceIndex r) * muR (resonanceIndex r)
        + ∑ r' ∈ F, if r' = r then 0 else muR (resonanceIndex r) * muR (resonanceIndex r') := by
    intro r hr
    have hQ :
        (∑ r' ∈ F, if r' = r then 0 else muR (resonanceIndex r) * muR (resonanceIndex r'))
          = (∑ r' ∈ F, muR (resonanceIndex r) * muR (resonanceIndex r'))
            - muR (resonanceIndex r) * muR (resonanceIndex r) := by
      calc
        (∑ r' ∈ F, if r' = r then 0 else
            muR (resonanceIndex r) * muR (resonanceIndex r'))
            = ∑ r' ∈ F, (muR (resonanceIndex r) * muR (resonanceIndex r')
                - if r' = r then muR (resonanceIndex r) * muR (resonanceIndex r') else 0) :=
          sum_congr rfl fun r' _ => key r r'
        _ = (∑ r' ∈ F, muR (resonanceIndex r) * muR (resonanceIndex r'))
            - ∑ r' ∈ F, (if r' = r then
                muR (resonanceIndex r) * muR (resonanceIndex r') else 0) :=
          by apply sum_sub_distrib
        _ = (∑ r' ∈ F, muR (resonanceIndex r) * muR (resonanceIndex r'))
            - muR (resonanceIndex r) * muR (resonanceIndex r) := by
          rw [sum_ite_eq' F r
            (fun r' => muR (resonanceIndex r) * muR (resonanceIndex r'))]
          simp [hr]
    linarith
  rw [sq, sum_mul_sum]
  rw [sum_congr rfl inner]
  rw [sum_add_distrib]
  congr 1
  exact sum_congr rfl fun r _ => by ring

/-- **fiberL2 二阶矩分解（0 sorry）**：`fiberL2 = fiberL2Diag + fiberL2Off`。 -/
theorem fiberL2_eq_diag_add_off (n : ℕ) :
    fiberL2 n = fiberL2Diag n + fiberL2Off n := by
  classical
  let hfin : Finset (ℕ × ℕ) :=
    (Icc 1 (Mdiag n)) ×ˢ (Icc 1 (Mdiag n))
  have hpart : resonance n = hfin.biUnion (fun uv => uvFiber n uv.1 uv.2) := by
    ext r
    simp only [mem_biUnion, uvFiber, mem_filter, mem_product, mem_Icc, hfin]
    constructor
    · intro hr
      have hbox := (mem_filter.mp hr).1
      have hleft := mem_product.mp hbox
      have h1 := mem_Icc.mp (mem_product.mp hleft.1).1
      have h2 := mem_Icc.mp (mem_product.mp hleft.1).2
      exact ⟨(r.1.1, r.1.2), ⟨h1, h2⟩, hr, rfl, rfl⟩
    · intro ⟨uv, huv, hr⟩
      exact hr.1
  have hdisj : Set.PairwiseDisjoint (↑hfin : Set (ℕ × ℕ))
      (fun uv => uvFiber n uv.1 uv.2) := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr ?_
    intro r hr1 hr2
    have hfa := (mem_filter.mp hr1).2
    have hfb := (mem_filter.mp hr2).2
    have h1 : a.1 = b.1 := hfa.1.symm.trans hfb.1
    have h2 : a.2 = b.2 := hfa.2.symm.trans hfb.2
    exact hne (Prod.ext h1 h2)
  unfold fiberL2 fiberL2Diag fiberL2Off
  simp only [muSumFiber_sq_eq_diag_off]
  simp only [sum_add_distrib]
  congr 1
  -- 对角半：∑_u ∑_v ∑_{r ∈ fiber} μ² = ∑_{r ∈ resonance} μ²
  -- （非对角半两则全同，congr 自动收口）
  have hflat :
      (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2)
        = ∑ p ∈ ((Icc 1 (Mdiag n)) ×ˢ (Icc 1 (Mdiag n))),
            ∑ r ∈ uvFiber n p.1 p.2, muR (resonanceIndex r) ^ 2 :=
    (Finset.sum_product' (Icc 1 (Mdiag n)) (Icc 1 (Mdiag n))
      (fun u v => ∑ r ∈ uvFiber n u v, muR (resonanceIndex r) ^ 2)).symm
  rw [hflat, hpart, sum_biUnion hdisj]

/-- **对角 ≤ card（0 sorry）**：`fiberL2Diag ≤ |resonance|`（μ²≤1）。 -/
theorem fiberL2Diag_le_card (n : ℕ) :
    fiberL2Diag n ≤ ((resonance n).card : ℝ) := by
  classical
  unfold fiberL2Diag
  refine le_trans (sum_le_sum fun r _ => sq_muR_le _) ?_
  rw [show ∑ r ∈ resonance n, (1:ℝ) = ((resonance n).card : ℝ) from by
    simp [sum_const, nsmul_eq_mul]]

/-! ## 2. 计数界 card(resonance) ≤ cardBound = n·(1+log M)² + M² -/

/-- 计数上界（显式实表达式）。 -/
def cardBound (n : ℕ) : ℝ :=
  (n : ℝ) * (1 + Real.log (Mdiag n)) ^ 2 + (Mdiag n : ℝ) ^ 2

/-- 纤维 residue 类计数（0 sorry，计数层）：
`card(uvFiber n u v) ≤ (n/M) / (v / gcd u v) + 1`（ℕ 形，1 ≤ v）。
证明：不同 h 同纤维 ⇒ 关于模 `v₁ = v/gcd u v` 同余（互素消去），
故 `h ↦ h / v₁` 纤维内单射进 `Icc 0 (H/v₁)`，基数 ≤ `H/v₁ + 1`。 -/
theorem uvFiber_card_le_residue (n u v : ℕ) (hv : 1 ≤ v) :
    (uvFiber n u v).card ≤ (n / Mdiag n) / (v / Nat.gcd u v) + 1 := by
  classical
  set H := n / Mdiag n with hHdef
  set g := Nat.gcd u v with hgdef
  set v₁ := v / g with hv₁def
  have gv : g ∣ v := Nat.gcd_dvd_right u v
  have gu : g ∣ u := Nat.gcd_dvd_left u v
  have gpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · rw [h0] at gv
      exact absurd (zero_dvd_iff.mp gv) (by omega : v ≠ 0)
    · exact hpos
  have hv₁pos : 0 < v₁ := by
    by_contra h
    have h0 : v₁ ≤ 0 := Nat.not_lt.mp h
    have hv₁0 : v / g = 0 := by
      rw [← hv₁def]
      exact le_antisymm h0 (Nat.zero_le _)
    have : v = 0 := by
      rw [← Nat.div_mul_cancel gv, hv₁0, zero_mul]
    omega
  -- 注入：h ↦ h / v₁
  have hinj : Set.InjOn (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1 / v₁)
      (uvFiber n u v : Set _) := by
    intro r hr s hs heq
    obtain ⟨hu1, hv1, heqr⟩ := uvFiber_eq_of_mem hr
    obtain ⟨hu2, hv2, heqs⟩ := uvFiber_eq_of_mem hs
    have heqA : u * r.2.1 + v * r.2.2 = n := by
      rw [hu1, hv1] at heqr
      exact heqr
    have heqB : u * s.2.1 + v * s.2.2 = n := by
      rw [hu2, hv2] at heqs
      exact heqs
    have h1 : r.1 = s.1 :=
      Prod.ext (by rw [hu1, hu2]) (by rw [hv1, hv2])
    have hh : r.2.1 = s.2.1 := by
      by_cases hge : s.2.1 ≤ r.2.1
      · by_cases heq1 : r.2.1 = s.2.1
        · exact heq1
        · exfalso
          -- s.2.1 < r.2.1：u*(h−k) = v*(k'−h')，互素消去得 v₁ ∣ (h−k)
          have hne' : s.2.1 < r.2.1 := lt_of_le_of_ne hge (Ne.symm heq1)
          have hm : u * s.2.1 ≤ u * r.2.1 := Nat.mul_le_mul (le_refl u) hge
          have hp1 : u * r.2.1 = n - v * r.2.2 := by
            rw [← heqA]
            exact (Nat.add_sub_cancel _ _).symm
          have hp2 : u * s.2.1 = n - v * s.2.2 := by
            rw [← heqB]
            exact (Nat.add_sub_cancel _ _).symm
          have hq : v * r.2.2 ≤ v * s.2.2 := by linarith
          have hprod : u * (r.2.1 - s.2.1) = v * (s.2.2 - r.2.2) := by
            have h1 : u * (r.2.1 - s.2.1) = u * r.2.1 - u * s.2.1 :=
              Nat.mul_sub u r.2.1 s.2.1
            have h2 : v * (s.2.2 - r.2.2) = v * s.2.2 - v * r.2.2 :=
              Nat.mul_sub v s.2.2 r.2.2
            have h3 : u * r.2.1 - u * s.2.1 = v * s.2.2 - v * r.2.2 := by
              have hsum : u * r.2.1 + v * r.2.2 = u * s.2.1 + v * s.2.2 := by
                linarith
              have hL : (u * r.2.1 - u * s.2.1) + (u * s.2.1 + v * r.2.2)
                  = u * r.2.1 + v * r.2.2 := by
                rw [← Nat.add_assoc, Nat.sub_add_cancel hm]
              have hR : (v * s.2.2 - v * r.2.2) + (u * s.2.1 + v * r.2.2)
                  = u * s.2.1 + v * s.2.2 := by
                rw [Nat.add_comm (u * s.2.1) (v * r.2.2), ← Nat.add_assoc,
                  Nat.sub_add_cancel hq, Nat.add_comm (v * s.2.2) (u * s.2.1)]
              linarith
            linarith
          have hcancel : (u / g) * (r.2.1 - s.2.1) = v₁ * (s.2.2 - r.2.2) := by
            rw [← Nat.div_mul_cancel gu, ← Nat.div_mul_cancel gv,
              ← hv₁def] at hprod
            have hL : g * ((u / g) * (r.2.1 - s.2.1))
                = g * (v₁ * (s.2.2 - r.2.2)) := by
              have h1 : g * ((u / g) * (r.2.1 - s.2.1))
                  = (u / g) * g * (r.2.1 - s.2.1) := by ring
              have h2 : g * (v₁ * (s.2.2 - r.2.2))
                  = v₁ * g * (s.2.2 - r.2.2) := by ring
              linarith
            exact Nat.eq_of_mul_eq_mul_left gpos hL
          have hv₁dvd : v₁ ∣ (u / g) * (r.2.1 - s.2.1) := by
            rw [hcancel]
            exact dvd_mul_right _ _
          have hcopr : Nat.Coprime (v / g) (u / g) :=
            (Nat.coprime_div_gcd_div_gcd gpos).symm
          have hv₁dvd2 : v₁ ∣ (r.2.1 - s.2.1) := by
            rw [hv₁def]
            refine hcopr.dvd_of_dvd_mul_left ?_
            rw [← hv₁def]
            exact hv₁dvd
          rcases exists_eq_mul_left_of_dvd hv₁dvd2 with ⟨t, ht⟩
          have hge0 : 0 < t := by
            by_contra ht0
            have ht0' : t ≤ 0 := Nat.not_lt.mp ht0
            have hsub0 : r.2.1 - s.2.1 = 0 := by
              rw [ht, le_antisymm ht0' (Nat.zero_le _), zero_mul]
            omega
          have hrdeq : r.2.1 = s.2.1 + t * v₁ := by
            rw [← Nat.sub_add_cancel hge, ht]
            ring
          have hdiv : r.2.1 / v₁ = s.2.1 / v₁ + t := by
            rw [hrdeq]
            exact Nat.add_mul_div_right s.2.1 t hv₁pos
          linarith
      · -- 对称：r.2.1 < s.2.1
        exfalso
        have hlt : r.2.1 < s.2.1 := Nat.lt_of_not_ge hge
        have hm : u * r.2.1 ≤ u * s.2.1 := Nat.mul_le_mul (le_refl u) (le_of_lt hlt)
        have hp1 : u * r.2.1 = n - v * r.2.2 := by
          rw [← heqA]
          exact (Nat.add_sub_cancel _ _).symm
        have hp2 : u * s.2.1 = n - v * s.2.2 := by
          rw [← heqB]
          exact (Nat.add_sub_cancel _ _).symm
        have hq : v * s.2.2 ≤ v * r.2.2 := by linarith
        have hprod : u * (s.2.1 - r.2.1) = v * (r.2.2 - s.2.2) := by
          have h1 : u * (s.2.1 - r.2.1) = u * s.2.1 - u * r.2.1 :=
            Nat.mul_sub u s.2.1 r.2.1
          have h2 : v * (r.2.2 - s.2.2) = v * r.2.2 - v * s.2.2 :=
            Nat.mul_sub v r.2.2 s.2.2
          have h3 : u * s.2.1 - u * r.2.1 = v * r.2.2 - v * s.2.2 := by
            have hsum : u * r.2.1 + v * r.2.2 = u * s.2.1 + v * s.2.2 := by
              linarith
            have hL : (u * s.2.1 - u * r.2.1) + (u * r.2.1 + v * s.2.2)
                = u * s.2.1 + v * s.2.2 := by
              rw [← Nat.add_assoc, Nat.sub_add_cancel hm]
            have hR : (v * r.2.2 - v * s.2.2) + (u * r.2.1 + v * s.2.2)
                = u * r.2.1 + v * r.2.2 := by
              rw [Nat.add_comm (u * r.2.1) (v * s.2.2), ← Nat.add_assoc,
                Nat.sub_add_cancel hq, Nat.add_comm (v * r.2.2) (u * r.2.1)]
            linarith
          linarith
        have hcancel : (u / g) * (s.2.1 - r.2.1) = v₁ * (r.2.2 - s.2.2) := by
          rw [← Nat.div_mul_cancel gu, ← Nat.div_mul_cancel gv,
            ← hv₁def] at hprod
          have hL : g * ((u / g) * (s.2.1 - r.2.1))
              = g * (v₁ * (r.2.2 - s.2.2)) := by
            have h1 : g * ((u / g) * (s.2.1 - r.2.1))
                = (u / g) * g * (s.2.1 - r.2.1) := by ring
            have h2 : g * (v₁ * (r.2.2 - s.2.2))
                = v₁ * g * (r.2.2 - s.2.2) := by ring
            linarith
          exact Nat.eq_of_mul_eq_mul_left gpos hL
        have hv₁dvd : v₁ ∣ (u / g) * (s.2.1 - r.2.1) := by
          rw [hcancel]
          exact dvd_mul_right _ _
        have hcopr : Nat.Coprime (v / g) (u / g) :=
          (Nat.coprime_div_gcd_div_gcd gpos).symm
        have hv₁dvd2 : v₁ ∣ (s.2.1 - r.2.1) := by
          rw [hv₁def]
          refine hcopr.dvd_of_dvd_mul_left ?_
          rw [← hv₁def]
          exact hv₁dvd
        rcases exists_eq_mul_left_of_dvd hv₁dvd2 with ⟨t, ht⟩
        have hge0 : 0 < t := by
          by_contra ht0
          have ht0' : t ≤ 0 := Nat.not_lt.mp ht0
          have hsub0 : s.2.1 - r.2.1 = 0 := by
            rw [ht, le_antisymm ht0' (Nat.zero_le _), zero_mul]
          omega
        have hsdeq : s.2.1 = r.2.1 + t * v₁ := by
          rw [← Nat.sub_add_cancel (le_of_lt hlt), ht]
          ring
        have hdiv : s.2.1 / v₁ = r.2.1 / v₁ + t := by
          rw [hsdeq]
          exact Nat.add_mul_div_right r.2.1 t hv₁pos
        linarith
    have h2 : r.2.2 = s.2.2 := by
      have hv0 : 0 < v := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv
      have huu : u * r.2.1 = u * s.2.1 := by rw [hh]
      have hmul : v * r.2.2 = v * s.2.2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hv0 hmul
    exact Prod.ext h1 (Prod.ext hh h2)
  have himg : ∀ r ∈ uvFiber n u v, r.2.1 / v₁ ∈ Icc 0 (H / v₁) := by
    intro r hr
    have hres := (mem_filter.mp hr).1
    have hbox := (mem_filter.mp hres).1
    have hright := mem_product.mp hbox
    have hh := mem_Icc.mp (mem_product.mp hright.2).1
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have hHle : r.2.1 ≤ H := by
      rw [hHdef]
      exact hh.2
    refine (Nat.le_div_iff_mul_le hv₁pos).2 ?_
    exact le_trans (Nat.div_mul_le_self r.2.1 v₁) hHle
  refine le_trans (card_le_card_of_injOn _ himg hinj) ?_
  simp [Nat.card_Icc]

/-- 辅助：`↑(card s) = ∑ _ ∈ s, (1:ℝ)`。 -/
theorem cast_card_eq_sum_one (s : Finset ℕ) :
    ((s.card : ℕ) : ℝ) = ∑ _ ∈ s, (1:ℝ) := by
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- **Σ_u gcd(u,v) ≤ M·τ(v)（0 sorry）**（φ 分解 + 倍数计数）：
`∑_{u ∈ [1,M]} ↑gcd(u,v) ≤ ↑M * ↑(v.divisors.card)`（v ≥ 1，否则 divisors 空而
gcd(u,0)=u 求和为正）。 -/
theorem sum_gcd_le_mul_tau (M v : ℕ) (hv : 1 ≤ v) :
    (∑ u ∈ Icc 1 M, (Nat.gcd u v : ℝ)) ≤ (M : ℝ) * (v.divisors.card : ℝ) := by
  classical
  have hv0 : 0 < v := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv
  -- d ∈ v.divisors 且 d ∣ gcd ⇒ 一切正常；d ≥ 1 从 divisors 成员来
  have hd1_of : ∀ {d : ℕ}, d ∈ v.divisors → 1 ≤ d := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0] at hd
      have hz : (0:ℕ) ∣ v := (Nat.mem_divisors.mp hd).1
      exact absurd (zero_dvd_iff.mp hz) (by omega)
    · exact Nat.succ_le_of_lt hpos
  -- 逐点：↑gcd u v = ∑_{d ∈ v.divisors} ite(d ∣ gcd u v) ↑(φ d) 0
  have hpoint : ∀ u ∈ Icc 1 M,
      ((Nat.gcd u v : ℕ) : ℝ)
        = ∑ d ∈ v.divisors, if d ∣ Nat.gcd u v
            then (Nat.totient d : ℝ) else 0 := by
    intro u hu
    have hgcdpos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_right u hv0
    have hfilter : (v.divisors.filter (fun d => d ∣ Nat.gcd u v))
        = (Nat.gcd u v).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨h2, ne_of_gt hgcdpos⟩
      · intro ⟨h1, h2⟩
        exact ⟨⟨Nat.dvd_trans h1 (Nat.gcd_dvd_right u v), ne_of_gt hv0⟩, h1⟩
    calc ((Nat.gcd u v : ℕ) : ℝ)
        = ∑ d ∈ (Nat.gcd u v).divisors, (Nat.totient d : ℝ) := by
          rw [← Nat.cast_sum, Nat.sum_totient]
      _ = ∑ d ∈ v.divisors.filter (fun d => d ∣ Nat.gcd u v),
            (Nat.totient d : ℝ) := by
          rw [hfilter]
      _ = ∑ d ∈ v.divisors,
            if d ∣ Nat.gcd u v then (Nat.totient d : ℝ) else 0 := by
          rw [sum_filter]
  -- 内层逐点：ite(d ∣ gcd) ≤ ite(d ∣ u)
  have hle_term : ∀ u ∈ Icc 1 M,
      ∀ d ∈ v.divisors,
        (if d ∣ Nat.gcd u v then (Nat.totient d : ℝ) else 0)
          ≤ (if d ∣ u then (Nat.totient d : ℝ) else 0) := by
    intro u hu d hd
    by_cases h : d ∣ Nat.gcd u v
    · have hdu : d ∣ u := Nat.dvd_trans h (Nat.gcd_dvd_left u v)
      simp [h, hdu]
    · split_ifs with h2
      · simp [Nat.cast_nonneg]
      · simp
  -- 内层计数：∑_u ite(d ∣ u) ↑(φ d) ≤ ↑(φ d) * ↑(M/d)
  have hinner : ∀ d ∈ v.divisors,
      (∑ u ∈ Icc 1 M, if d ∣ u then (Nat.totient d : ℝ) else 0)
        ≤ (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := hd1_of hd
    rw [← sum_filter]
    rw [sum_const, nsmul_eq_mul]
    have hcard : ((((Icc 1 M).filter (fun u => d ∣ u)).card : ℕ) : ℝ)
        ≤ ((M / d : ℕ) : ℝ) := by
      exact_mod_cast card_multiples_in_Icc_le M d hd1
    have hnn : 0 ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
    have hmul : ((((Icc 1 M).filter (fun u => d ∣ u)).card : ℕ) : ℝ)
        * (Nat.totient d : ℝ)
        ≤ (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ) := by
      calc ((((Icc 1 M).filter (fun u => d ∣ u)).card : ℕ) : ℝ)
              * (Nat.totient d : ℝ)
          ≤ ((M / d : ℕ) : ℝ) * (Nat.totient d : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hnn
        _ = (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ) := mul_comm _ _
    linarith
  -- 外层：φ d * ↑(M/d) ≤ ↑M
  have hφ : ∀ d ∈ v.divisors,
      (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ) ≤ (M : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := hd1_of hd
    have hφd : (Nat.totient d : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.totient_le d)
    have hmd : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hposd : (0:ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h1 : (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ)
        ≤ (d : ℝ) * ((M : ℝ) / (d : ℝ)) :=
      mul_le_mul hφd hmd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (d : ℝ) * ((M : ℝ) / (d : ℝ)) = (M : ℝ) := by
      field_simp
    linarith
  calc (∑ u ∈ Icc 1 M, (Nat.gcd u v : ℝ))
      = ∑ u ∈ Icc 1 M,
          ∑ d ∈ v.divisors, if d ∣ Nat.gcd u v then (Nat.totient d : ℝ) else 0 :=
        sum_congr rfl hpoint
    _ = ∑ d ∈ v.divisors,
          ∑ u ∈ Icc 1 M, if d ∣ Nat.gcd u v then (Nat.totient d : ℝ) else 0 :=
        sum_comm
    _ ≤ ∑ d ∈ v.divisors,
          ∑ u ∈ Icc 1 M, if d ∣ u then (Nat.totient d : ℝ) else 0 := by
        refine sum_le_sum fun d hd => sum_le_sum fun u hu => hle_term u hu d hd
    _ ≤ ∑ d ∈ v.divisors, (Nat.totient d : ℝ) * ((M / d : ℕ) : ℝ) :=
        sum_le_sum hinner
    _ ≤ ∑ d ∈ v.divisors, (M : ℝ) := sum_le_sum hφ
    _ = (M : ℝ) * (v.divisors.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- **τ-和谐和界（0 sorry）**：`∑_{v ∈ [1,M]} ↑τ(v)/↑v ≤ (1 + log M)²`。
路径：restrict d 到 [1,M] → 方阵 (v,d) filter 求和 → 对合 (v,d)↦(d,v/d)
→ 扩到全方阵 → 两因子 harmonic ≤ 1+log。 -/
theorem tau_sum_le (M : ℕ) :
    (∑ v ∈ Icc 1 M, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ))
      ≤ (1 + Real.log M) ^ 2 := by
  classical
  -- 逐点：↑τ(v)/↑v = ∑_{d ∈ v.divisors} (1/↑v)
  have hpoint : ∀ v ∈ Icc 1 M,
      ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)
        = ∑ d ∈ v.divisors, (1:ℝ) / (v:ℝ) := by
    intro v hv
    rw [cast_card_eq_sum_one]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  -- v.divisors ⊆ Icc 1 M（v ∈ [1,M]）
  have hsub : ∀ v ∈ Icc 1 M, v.divisors ⊆ Icc 1 M := by
    intro v hv d hd
    simp only [mem_Icc]
    have hvm : (1:ℕ) ≤ v := (mem_Icc.mp hv).1
    have hvl : v ≤ M := (mem_Icc.mp hv).2
    have hdvd : d ∣ v := (Nat.mem_divisors.mp hd).1
    constructor
    · rcases Nat.eq_zero_or_pos d with h0 | hpos
      · rw [h0] at hdvd
        exact absurd (zero_dvd_iff.mp hdvd) (by omega)
      · exact Nat.succ_le_of_lt hpos
    · exact le_trans (Nat.le_of_dvd (by omega) hdvd) hvl
  -- 限制到 [1,M]
  have hrestr : ∀ v ∈ Icc 1 M,
      (∑ d ∈ v.divisors, (1:ℝ) / (v:ℝ))
        = ∑ d ∈ Icc 1 M, if d ∈ v.divisors then (1:ℝ) / (v:ℝ) else 0 := by
    intro v hv
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hd
      exact ⟨mem_Icc.mp (hsub v hv hd), hd⟩
    · rintro ⟨_, hd⟩
      exact hd
  -- 双和 → 方阵 filter 和
  have hpair :
      (∑ v ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
          if d ∈ v.divisors then (1:ℝ) / (v:ℝ) else 0)
        = ∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
            (fun p => p.2 ∈ p.1.divisors),
            (1:ℝ) / ((p.1 : ℕ) : ℝ) := by
    have h1 : (∑ v ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
            if d ∈ v.divisors then (1:ℝ) / (v:ℝ) else 0)
        = ∑ p ∈ (Icc 1 M) ×ˢ (Icc 1 M),
            (if p.2 ∈ p.1.divisors then (1:ℝ) / ((p.1 : ℕ) : ℝ) else 0) := by
      symm
      exact sum_product' _ _
        (fun v d => if d ∈ v.divisors then (1:ℝ) / ((v : ℕ) : ℝ) else 0)
    rw [h1, sum_filter]
  -- bijection (v,d) ↦ (d, v/d)
  have hbij :
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
          (fun p => p.2 ∈ p.1.divisors),
          (1:ℝ) / ((p.1 : ℕ) : ℝ))
        = ∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
            (fun p => p.1 * p.2 ≤ M),
            (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
    refine sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · -- 像在 filter 中
      rintro ⟨v, d⟩ hd
      simp only [mem_filter, mem_product, mem_Icc] at hd ⊢
      obtain ⟨⟨⟨hv1, hv2⟩, ⟨hdlo, hdhi⟩⟩, hdmem⟩ := hd
      have hdvd : d ∣ v := (Nat.mem_divisors.mp hdmem).1
      have hdpos : 0 < d := by omega
      have hdv : d ≤ v := Nat.le_of_dvd (by omega) hdvd
      have hv1' : 1 ≤ v / d :=
        Nat.succ_le_of_lt (Nat.div_pos (hba := hdv) (hb := hdpos))
      have hv2' : v / d ≤ M :=
        le_trans (Nat.div_le_self v d) hv2
      have hmul : d * (v / d) ≤ M := by
        rw [Nat.mul_comm]
        exact le_trans (Nat.div_mul_le_self v d) hv2
      exact ⟨⟨⟨hdlo, hdhi⟩, ⟨hv1', hv2'⟩⟩, hmul⟩
    · -- 单射
      rintro ⟨v, d⟩ hd ⟨v', d'⟩ hd' heq
      have heqd : d = d' := congrArg Prod.fst heq
      have heqv : v / d = v' / d' := congrArg Prod.snd heq
      have hv : v = (v / d) * d :=
        (Nat.div_mul_cancel ((Nat.mem_divisors.mp
          (mem_filter.mp hd).2).1)).symm
      have hv' : v' = (v' / d') * d' :=
        (Nat.div_mul_cancel ((Nat.mem_divisors.mp
          (mem_filter.mp hd').2).1)).symm
      have hvv : v = v' := by
        rw [hv, hv', heqv, heqd]
      exact Prod.ext hvv heqd
    · -- 满射
      rintro ⟨d, k⟩ hy
      simp only [mem_filter, mem_product, mem_Icc] at hy
      obtain ⟨⟨hdI, hkI⟩, hmul⟩ := hy
      have hd1 : (1:ℕ) ≤ d := hdI.1
      have hk1 : (1:ℕ) ≤ k := hkI.1
      refine ⟨⟨d * k, d⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_product, mem_Icc]
        refine ⟨⟨⟨le_trans (by norm_num) (Nat.mul_le_mul hd1 hk1), hmul⟩,
            hdI⟩, ?_⟩
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right d k,
          ne_of_gt (by positivity)⟩
      · simp only
        rw [Nat.mul_comm d k, Nat.mul_div_left k (by omega :0 < d)]
    · -- 值相等
      rintro ⟨v, d⟩ hd
      simp only [mem_filter] at hd
      have hdvd : d ∣ v := (Nat.mem_divisors.mp hd.2).1
      rw [Nat.mul_comm d (v / d), Nat.div_mul_cancel hdvd]
  -- filter ⊆ 方阵，项非负
  have hle_sq :
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
          (fun p => p.1 * p.2 ≤ M),
          (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ))
        ≤ ∑ p ∈ (Icc 1 M) ×ˢ (Icc 1 M),
            (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro p hp hp2
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  -- 方阵 → 双和
  have hprod0 :
      (∑ p ∈ (Icc 1 M) ×ˢ (Icc 1 M),
          (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ))
        = ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 M, (1:ℝ) / ((d * k : ℕ) : ℝ) :=
    sum_product' _ _ (fun d k => (1:ℝ) / ((d * k : ℕ) : ℝ))
  -- 双和 → 两因子
  have hprod1 :
      (∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 M, (1:ℝ) / ((d * k : ℕ) : ℝ))
        = (∑ d ∈ Icc 1 M, (1:ℝ) / (d : ℝ))
          * (∑ k ∈ Icc 1 M, (1:ℝ) / (k : ℝ)) := by
    calc (∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 M, (1:ℝ) / ((d * k : ℕ) : ℝ))
        = ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 M,
            ((1:ℝ) / (d : ℝ)) * ((1:ℝ) / (k : ℝ)) := by
          refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
          rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_inv]
          ring
      _ = ∑ d ∈ Icc 1 M, ((1:ℝ) / (d : ℝ))
            * (∑ k ∈ Icc 1 M, (1:ℝ) / (k : ℝ)) := by
          refine sum_congr rfl fun d _ => ?_
          exact (Finset.mul_sum _ _ _).symm
      _ = (∑ d ∈ Icc 1 M, (1:ℝ) / (d : ℝ))
            * (∑ k ∈ Icc 1 M, (1:ℝ) / (k : ℝ)) := by
          exact (Finset.sum_mul _ _ _).symm
  -- 单因子 harmonic
  have hfactor : (∑ k ∈ Icc 1 M, (1:ℝ) / (k:ℝ)) ≤ 1 + Real.log M := by
    have hsum : (∑ k ∈ Icc 1 M, (1:ℝ) / (k:ℝ)) = (harmonic M : ℝ) := by
      have h := congrArg (fun x :ℚ => (x : ℝ))
        (harmonic_eq_sum_Icc (n := M))
      rw [Rat.cast_sum] at h
      simp [Rat.cast_inv, Rat.cast_natCast] at h
      simp only [one_div]
      exact h.symm
    rw [hsum]
    exact harmonic_le_one_add_log M
  have hnonneg : 0 ≤ (∑ k ∈ Icc 1 M, (1:ℝ) / (k:ℝ)) :=
    sum_nonneg fun k _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hlogM : 0 ≤ Real.log M := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0]
      simp
    · exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hpos))
  calc (∑ v ∈ Icc 1 M, ((v.divisors.card : ℕ) : ℝ) / (v : ℝ))
      = ∑ v ∈ Icc 1 M, ∑ d ∈ v.divisors, (1:ℝ) / (v:ℝ) :=
        sum_congr rfl hpoint
    _ = ∑ v ∈ Icc 1 M, ∑ d ∈ Icc 1 M,
          if d ∈ v.divisors then (1:ℝ) / (v:ℝ) else 0 := by
        refine sum_congr rfl fun v hv => hrestr v hv
    _ = ∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
          (fun p => p.2 ∈ p.1.divisors),
          (1:ℝ) / ((p.1 : ℕ) : ℝ) := hpair
    _ = ∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 M)).filter
          (fun p => p.1 * p.2 ≤ M),
          (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := hbij
    _ ≤ ∑ p ∈ (Icc 1 M) ×ˢ (Icc 1 M),
          (1:ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := hle_sq
    _ = ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 M, (1:ℝ) / ((d * k : ℕ) : ℝ) := hprod0
    _ = (∑ d ∈ Icc 1 M, (1:ℝ) / (d : ℝ))
          * (∑ k ∈ Icc 1 M, (1:ℝ) / (k : ℝ)) := hprod1
    _ ≤ (1 + Real.log M) * (1 + Real.log M) :=
        mul_le_mul hfactor hfactor hnonneg (by linarith)
    _ = (1 + Real.log M) ^ 2 := by ring

/-- **计数主引理（0 sorry）**：`card(resonance) ≤ cardBound`。
路径：partition → residue 计数逐纤维 → ↑H·Σg/v + M² → sum_gcd_le_mul_tau
→ tau_sum_le(harmonic) → H·M ≤ n。 -/
theorem resonance_card_le_cardBound (n : ℕ) :
    ((resonance n).card : ℝ) ≤ cardBound n := by
  classical
  let hfin : Finset (ℕ × ℕ) :=
    (Icc 1 (Mdiag n)) ×ˢ (Icc 1 (Mdiag n))
  have hpart : resonance n = hfin.biUnion (fun uv => uvFiber n uv.1 uv.2) := by
    ext r
    simp only [mem_biUnion, uvFiber, mem_filter, mem_product, mem_Icc, hfin]
    constructor
    · intro hr
      have hbox := (mem_filter.mp hr).1
      have hleft := mem_product.mp hbox
      have h1 := mem_Icc.mp (mem_product.mp hleft.1).1
      have h2 := mem_Icc.mp (mem_product.mp hleft.1).2
      exact ⟨(r.1.1, r.1.2), ⟨h1, h2⟩, hr, rfl, rfl⟩
    · intro ⟨uv, huv, hr⟩
      exact hr.1
  have hdisj : Set.PairwiseDisjoint (↑hfin : Set (ℕ × ℕ))
      (fun uv => uvFiber n uv.1 uv.2) := by
    intro a ha b hb hne
    refine Finset.disjoint_left.mpr ?_
    intro r hr1 hr2
    have hfa := (mem_filter.mp hr1).2
    have hfb := (mem_filter.mp hr2).2
    have h1 : a.1 = b.1 := hfa.1.symm.trans hfb.1
    have h2 : a.2 = b.2 := hfa.2.symm.trans hfb.2
    exact hne (Prod.ext h1 h2)
  -- 逐纤维 residue 计数（实数形）
  have hterm : ∀ u ∈ Icc 1 (Mdiag n), ∀ v ∈ Icc 1 (Mdiag n),
      ((uvFiber n u v).card : ℝ)
        ≤ ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ) + 1 := by
    intro u hu v hv
    have hv1 : (1:ℕ) ≤ v := (mem_Icc.mp hv).1
    have h1 := uvFiber_card_le_residue n u v hv1
    have heq : (n / Mdiag n) / (v / Nat.gcd u v)
        = (n / Mdiag n) * Nat.gcd u v / v := by
      set H := n / Mdiag n
      set g := Nat.gcd u v
      have gv : g ∣ v := Nat.gcd_dvd_right u v
      have gpos : 0 < g := by
        rcases Nat.eq_zero_or_pos g with h0 | hpos
        · rw [h0] at gv
          have hvne : v ≠ 0 := by omega
          exact absurd (zero_dvd_iff.mp gv) hvne
        · exact hpos
      symm
      conv_lhs => rw [show v = (v / g) * g from (Nat.div_mul_cancel gv).symm]
      exact Nat.mul_div_mul_right H (v / g) gpos
    refine le_trans (Nat.cast_le.mpr h1) ?_
    rw [heq]
    push_cast
    have hc : (((n / Mdiag n) * Nat.gcd u v / v : ℕ) : ℝ)
        ≤ ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_div_le
    linarith
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  simp only [hfin]
  have hp := sum_product' (Icc 1 (Mdiag n)) (Icc 1 (Mdiag n))
    (fun u v => ((uvFiber n u v).card : ℝ))
  -- 第二块：∑∑ 1 = ↑M * ↑M
  have hone :
      (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (1:ℝ))
        = (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
    calc (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (1:ℝ))
        = ∑ u ∈ Icc 1 (Mdiag n), ((Mdiag n : ℕ) : ℝ) := by
          refine sum_congr rfl fun u _ => ?_
          simp [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ = (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          simp [Nat.card_Icc, Nat.add_sub_cancel]
  -- 主块：↑H·Σ g/v 的因式分解与放大
  have hmain :
      (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ))
        ≤ ((n / Mdiag n : ℕ) : ℝ) *
            ((Mdiag n : ℝ) * ∑ v ∈ Icc 1 (Mdiag n),
              ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) := by
    have hfact : ∀ u v : ℕ,
        ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ)
          = ((n / Mdiag n : ℕ) : ℝ) * ((Nat.gcd u v : ℝ) / (v : ℝ)) := by
      intro u v
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hinner : ∀ v ∈ Icc 1 (Mdiag n),
        (∑ u ∈ Icc 1 (Mdiag n), (Nat.gcd u v : ℝ) / (v : ℝ))
          ≤ (Mdiag n : ℝ) * ((v.divisors.card : ℕ) : ℝ) / (v : ℝ) := by
      intro v hv
      have hv1 : (1:ℕ) ≤ v := (mem_Icc.mp hv).1
      rw [sum_congr rfl fun u _ => div_eq_mul_inv _ _]
      rw [← Finset.sum_mul]
      have hg := sum_gcd_le_mul_tau (Mdiag n) v hv1
      have hnn : 0 ≤ (v : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      refine le_trans (mul_le_mul_of_nonneg_right hg hnn) ?_
      rw [← div_eq_mul_inv]
    calc (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ))
        = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ((n / Mdiag n : ℕ) : ℝ) * ((Nat.gcd u v : ℝ) / (v : ℝ)) := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => hfact u v
      _ = ∑ v ∈ Icc 1 (Mdiag n), ∑ u ∈ Icc 1 (Mdiag n),
            ((n / Mdiag n : ℕ) : ℝ) * ((Nat.gcd u v : ℝ) / (v : ℝ)) :=
        sum_comm ..
      _ = ((n / Mdiag n : ℕ) : ℝ) *
            ∑ v ∈ Icc 1 (Mdiag n), ∑ u ∈ Icc 1 (Mdiag n),
              (Nat.gcd u v : ℝ) / (v : ℝ) := by
          symm
          rw [Finset.mul_sum]
          refine sum_congr rfl fun v _ => ?_
          symm
          exact (Finset.mul_sum ..).symm
      _ ≤ ((n / Mdiag n : ℕ) : ℝ) *
            ∑ v ∈ Icc 1 (Mdiag n),
              (Mdiag n : ℝ) * ((v.divisors.card : ℕ) : ℝ) / (v : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact sum_le_sum hinner
      _ = ((n / Mdiag n : ℕ) : ℝ) *
            ((Mdiag n : ℝ) * ∑ v ∈ Icc 1 (Mdiag n),
              ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) := by
          congr 1
          calc (∑ v ∈ Icc 1 (Mdiag n),
                  (Mdiag n : ℝ) * ((v.divisors.card : ℕ) : ℝ) / (v : ℝ))
              = ∑ v ∈ Icc 1 (Mdiag n),
                  (Mdiag n : ℝ) * (((v.divisors.card : ℕ) : ℝ) / (v : ℝ)) := by
                refine sum_congr rfl fun v _ => ?_
                rw [div_eq_mul_inv, div_eq_mul_inv]
                ring
            _ = (Mdiag n : ℝ) * ∑ v ∈ Icc 1 (Mdiag n),
                  ((v.divisors.card : ℕ) : ℝ) / (v : ℝ) :=
              (Finset.mul_sum ..).symm

  -- 汇总
  calc (∑ p ∈ (Icc 1 (Mdiag n)) ×ˢ (Icc 1 (Mdiag n)),
          ((uvFiber n p.1 p.2).card : ℝ))
      = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((uvFiber n u v).card : ℝ) := hp
    _ ≤ ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          (((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ) + 1) := by
        refine sum_le_sum fun u hu => sum_le_sum fun v hv => hterm u hu v hv
    _ = (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ((n / Mdiag n : ℕ) : ℝ) * (Nat.gcd u v : ℝ) / (v : ℝ))
          + ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n), (1:ℝ) := by
        simp only [sum_add_distrib]
    _ ≤ (((n / Mdiag n : ℕ) : ℝ) *
            ((Mdiag n : ℝ) * ∑ v ∈ Icc 1 (Mdiag n),
              ((v.divisors.card : ℕ) : ℝ) / (v : ℝ)))
          + (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
        refine add_le_add hmain ?_
        rw [hone]
    _ ≤ ((n / Mdiag n : ℕ) : ℝ) * ((Mdiag n : ℝ) *
            (1 + Real.log (Mdiag n)) ^ 2)
          + (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
        refine add_le_add ?_ (le_refl _)
        have hM2 : (0:ℝ) ≤ (Mdiag n : ℝ) := Nat.cast_nonneg _
        have hH : (0:ℝ) ≤ ((n / Mdiag n : ℕ) : ℝ) := Nat.cast_nonneg _
        refine mul_le_mul_of_nonneg_left ?_ hH
        refine mul_le_mul_of_nonneg_left ?_ hM2
        exact tau_sum_le (Mdiag n)
    _ = ((n / Mdiag n : ℕ) : ℝ) * ((Mdiag n : ℝ) : ℝ) *
            (1 + Real.log (Mdiag n)) ^ 2
          + (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
        ring
    _ ≤ (n : ℝ) * (1 + Real.log (Mdiag n)) ^ 2
          + (Mdiag n : ℝ) * (Mdiag n : ℝ) := by
        have hHM : (n / Mdiag n) * Mdiag n ≤ n := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le n (Mdiag n)
        have hc : ((n / Mdiag n) * Mdiag n : ℕ) ≤ n := hHM
        have hcast : ((n / Mdiag n : ℕ) : ℝ) * ((Mdiag n : ℕ) : ℝ)
            ≤ (n : ℝ) := by
          rw [← Nat.cast_mul]
          exact Nat.cast_le.mpr hc
        refine add_le_add ?_ (le_refl _)
        refine mul_le_mul_of_nonneg_right hcast ?_
        exact sq_nonneg _
    _ = (n : ℝ) * (1 + Real.log (Mdiag n)) ^ 2
          + (Mdiag n : ℝ) ^ 2 := by
        ring
    _ = cardBound n := rfl



/-! ## 3. 单一显式缺口（非对角聚合预算） -/

/-- **单一命名缺口 — 非对角 2 点相关聚合界（Chowla 邻域，开放数学）**。

陈述（指数/求和域显式）：对 `n ≥ 1024`，
`fiberL2Off n ≤ n·log²(n+2) − cardBound n`，
其中 `fiberL2Off = Σ_{u,v∈[1,M]} Σ_{r∈fiber} Σ_{r'∈fiber, r'≠r} μ(ι r)μ(ι r')`，
`cardBound = n·(1+log M)² + M²`。

数学状态：
* 这是**聚合预算形**（数值余量 ~48× @ n=1024；exp9 T2 全绿；粗数 μ exp9b 亦绿），
  非逐项 L¹ 界——逐对路线撞分层 Möbius 16–41× 硬墙 + Vaughan L¹ 判死（ratio 1.14）。
* 需要真实 2 点相消：`E_off = Σ_{h≠h'} μ(P(h))μ(P(h')) ≲ 对角`。随机模型期望 ≈ 0。
* **P\* 检测器**：只用 Type I/筛权重信息证不出此条（P\* 伪素数对手不可区分）；
  需非筛信息（λ 高阶矩 / ChowlaTypicalMoebiusCancellation 型 typ 集技术嫁接二次指标）。
* 弹药线索：恒等式 2T₁ = M − L_λ − 2T₃ 可试重排进 E_off；Linnik 能量法范式同构可借。 -/
theorem fiberL2_offdiag_gap (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    fiberL2Off n ≤
      (n : ℝ) * (Real.log (n + 2)) ^ 2 - cardBound n := by
  sorry

/-! ## 4. 主定理 + L² 装配（1.0 档） -/

/-- **fiberL2 主定理（结构层 0 sorry，缺口集中在 fiberL2_offdiag_gap）**：
`fiberL2 n ≤ n^{1.0}·log²(n+2)`（n ≥ 1024）。 -/
theorem fiberL2_le_n_log_sq (n : ℕ) (hn : (1024 : ℕ) ≤ n) :
    fiberL2 n ≤ (n : ℝ) ^ (1.0 : ℝ) * (Real.log (n + 2)) ^ 2 := by
  have h1e : (1.0 : ℝ) = 1 := by norm_num
  have h10 : (n : ℝ) ^ (1.0 : ℝ) = n := by
    rw [h1e, Real.rpow_one]
  rw [fiberL2_eq_diag_add_off, h10]
  have hd := fiberL2Diag_le_card n
  have hc := resonance_card_le_cardBound n
  have hs := fiberL2_offdiag_gap n hn
  linarith

/-- **L² 装配（1.0 档，0 sorry）**：`fiberL2 ≤ n^{1.0}·log²`
⇒ `|Σ_{total} μ| ≤ n^{0.6}·log(n+2)`（M²≤n^{0.2} × CS × √）。
比点态链 n^{0.65}·log² 更优（0.6 < 0.65，log < log²）。 -/
theorem muSum_abs_of_fiber_L2_10 (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hL2 : fiberL2 n ≤ (n : ℝ) ^ (1.0 : ℝ) * (Real.log (n + 2)) ^ 2) :
    |muSumUnweighted n| ≤ (n : ℝ) ^ (0.6 : ℝ) * Real.log (n + 2) := by
  classical
  rw [muSum_eq_fiber_sum n]
  unfold fiberL2 at hL2
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hlog : 0 ≤ Real.log (n + 2) := by
    have hge : (1:ℝ) ≤ (n : ℝ) + 2 := by
      have : (1:ℕ) ≤ n := Nat.lt_of_lt_of_le (by norm_num) hn
      exact_mod_cast (by linarith : (1:ℕ) ≤ n + 2)
    exact Real.log_nonneg hge
  set M := Mdiag n with hMdef
  let idx : Finset (ℕ × ℕ) := (Icc 1 M) ×ˢ (Icc 1 M)
  have hflat :
      (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, muSumFiber n u v)
      = ∑ p ∈ idx, muSumFiber n p.1 p.2 := by
    simp only [idx]
    exact (Finset.sum_product' (Icc 1 M) (Icc 1 M)
      (fun u v => muSumFiber n u v)).symm
  have hflat2 :
      (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, (muSumFiber n u v) ^ 2)
      = ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 := by
    simp only [idx]
    exact (Finset.sum_product' (Icc 1 M) (Icc 1 M)
      (fun u v => (muSumFiber n u v) ^ 2)).symm
  rw [hflat]
  have hcs : (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2
      ≤ (idx.card : ℝ) * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((idx.card : ℝ) : ℝ) = (M : ℝ) * (M : ℝ) := by
    simp only [idx, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    push_cast
    ring
  have hM2 : (M : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hMle := Mdiag_le n
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hMle 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hM02 : (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (0.2 : ℝ) := by
    congr 1; norm_num
  have hL2' :
      ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (1.0 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [← hflat2]
    exact hL2
  have hL2pos : 0 ≤ ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 :=
    sum_nonneg fun p _ => sq_nonneg _
  have hprod_le :
      (idx.card : ℝ) * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [hcard]
    have hstep : (M : ℝ) * (M : ℝ)
        * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2
        = (M : ℝ) ^ 2 * ∑ p ∈ idx, (muSumFiber n p.1 p.2) ^ 2 := by ring
    rw [hstep]
    refine le_trans (mul_le_mul_of_nonneg_right hM2 hL2pos) ?_
    rw [hM02]
    refine le_trans (mul_le_mul_of_nonneg_left hL2' (by positivity)) ?_
    have ha : (n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (1.0 : ℝ)
        = (n : ℝ) ^ ((0.2 : ℝ) + (1.0 : ℝ)) := (Real.rpow_add hnpos _ _).symm
    have heq :
        (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (1.0 : ℝ) * (Real.log (n + 2)) ^ 2)
        = (n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2 := by
      calc (n : ℝ) ^ (0.2 : ℝ) * ((n : ℝ) ^ (1.0 : ℝ) * (Real.log (n + 2)) ^ 2)
          = ((n : ℝ) ^ (0.2 : ℝ) * (n : ℝ) ^ (1.0 : ℝ)) * (Real.log (n + 2)) ^ 2 := by
            ring
        _ = (n : ℝ) ^ ((0.2 : ℝ) + (1.0 : ℝ)) * (Real.log (n + 2)) ^ 2 := by
            rw [ha]
        _ = (n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2 := by
            congr 1
            norm_num
    exact le_of_eq heq
  have hT2 :
      (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2
      ≤ (n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2 :=
    le_trans hcs hprod_le
  have habs2 :
      |∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2
      = (∑ p ∈ idx, muSumFiber n p.1 p.2) ^ 2 := sq_abs _
  have hnn : 0 ≤ |∑ p ∈ idx, muSumFiber n p.1 p.2| := abs_nonneg _
  have hsq : |∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2
      ≤ (n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2 := by
    rw [habs2]
    exact hT2
  have hleft : |∑ p ∈ idx, muSumFiber n p.1 p.2|
      = Real.sqrt (|∑ p ∈ idx, muSumFiber n p.1 p.2| ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]
    exact (abs_of_nonneg hnn).symm
  have habs_le : |∑ p ∈ idx, muSumFiber n p.1 p.2|
      ≤ Real.sqrt ((n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2) := by
    rw [hleft]
    exact Real.sqrt_le_sqrt hsq
  have hright : Real.sqrt ((n : ℝ) ^ (1.2 : ℝ) * (Real.log (n + 2)) ^ 2)
      = (n : ℝ) ^ (0.6 : ℝ) * Real.log (n + 2) := by
    have hra : ((n : ℝ) ^ (0.6 : ℝ)) ^ 2 = (n : ℝ) ^ (1.2 : ℝ) := by
      have h1 : ((n : ℝ) ^ (0.6 : ℝ)) ^ 2 = (n : ℝ) ^ ((0.6 : ℝ) * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        ring
      rw [h1]
      congr 1
      norm_num
    rw [← hra, ← mul_pow]
    rw [Real.sqrt_sq_eq_abs]
    rw [abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    rw [abs_of_nonneg hlog]
  rw [hright] at habs_le
  exact habs_le

end B12FiberL2
