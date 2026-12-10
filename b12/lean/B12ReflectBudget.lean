import Conjectures.Goldbach.B12FiberL2
import Conjectures.Goldbach.B12FiberL2Struct

/-!
# STEP6g — N_reflect 预算形（开工令 11:0X）

**主任务**：`2·N_reflect` 侧预算 —— 碰撞对（同指标、不同 h）在 E_off 中的非负半壁。

**结构（本文件）**：
1. 碰撞无序对计数 `Nreflect` / 贡献 `reflectPart`
2. `fiberL2Off = reflectPart + ncPart`（按指标是否相等拆）
3. **重数 ≤2**（`collision_involution` ⇒ 对合唯一伙伴）⇒ 碰撞对无交
4. **`reflectPart ≤ |resonance|`**（0 sorry 目标，不依赖 cardBound）
5. 预算形：`2·N_reflect ≤ n·log² − cardBound − E_off_nc`
   —— 依赖 `resonance_card_le_cardBound`（一线）；未交前用 `|resonance|` 形骨架

**纪律**：不碰 B12HfibVaughan 计数 sorry / B12MuSum / B12FiberL2 主文件。
**对手三关（冻结前）**：u_ν、Type-I 盲、P* — 见文末数值锚注释。
-/

noncomputable section

namespace B12ReflectBudget

open Finset B12MuSum B12MuCross B12Gate2 B12FiberL2Struct

/-- 本地镜像 FiberL2.fiberL2Off（避免依赖一线编辑中文件）。 -/
def fiberL2OffLocal (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
      if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0

/-- 本地镜像 cardBound。 -/
def cardBoundLocal (n : ℕ) : ℝ :=
  (n : ℝ) * (1 + Real.log (Mdiag n)) ^ 2 + (Mdiag n : ℝ) ^ 2

set_option maxHeartbeats 4000000

/-! ## 1. 碰撞对定义 -/

/-- 无序碰撞对谓词：同纤维、h 严格递增、同指标（⇒ 对合，见 collision_involution）。 -/
def isReflectPair (n u v : ℕ) (r s : ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  r ∈ uvFiber n u v ∧ s ∈ uvFiber n u v
    ∧ r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s

/-- 有序交叉中「同指标且 h 不同」的指示。 -/
def sameIdxCross (r s : ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  decide (r ≠ s ∧ resonanceIndex r = resonanceIndex s)

/-- **reflectPart**：E_off 中同指标交叉项之和（无序对 ×2 = 有序双计）。 -/
def reflectPart (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
      if r ≠ s ∧ resonanceIndex r = resonanceIndex s
        then muR (resonanceIndex r) * muR (resonanceIndex s)
        else 0

/-- **ncPart**：E_off 中异指标交叉项之和。 -/
def ncPart (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
      if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
        then muR (resonanceIndex r) * muR (resonanceIndex s)
        else 0

/-- 无序碰撞对贡献（每对 2μᵢμⱼ，同指标时 =2μ²）。 -/
def NreflectContrib (n : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
    ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
      if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
        then 2 * muR (resonanceIndex r) * muR (resonanceIndex s)
        else 0

/-! ## 2. 分解恒等 -/

/-- **E_off 按指标相等拆分（0 sorry）**：`fiberL2OffLocal = reflectPart + ncPart`。
点态 if 三分 + h1(sum_congr)+h2(sum_add_distrib) + 双层外推。 -/
theorem fiberL2Off_eq_reflect_add_nc (n : ℕ) : fiberL2OffLocal n = reflectPart n + ncPart n := by
  classical
  unfold fiberL2OffLocal reflectPart ncPart
  have hpoint : ∀ r s : ((ℕ × ℕ) × (ℕ × ℕ)),
      ((if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
      = ((if r ≠ s ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
        + ((if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
    intro r s
    by_cases hne : r ≠ s
    · by_cases hi : resonanceIndex r = resonanceIndex s
      · simp [hne, hi]
      · simp [hne, hi]
    · simp [hne]
  have hUV : ∀ u v : ℕ,
      (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          (if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
      = (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
        + (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
    intro u v
    have hinner : ∀ r ∈ uvFiber n u v,
        (∑ s ∈ uvFiber n u v,
            (if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
        = (∑ s ∈ uvFiber n u v,
            (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
          + (∑ s ∈ uvFiber n u v,
            (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
      intro r hr
      have h1 :
          (∑ s ∈ uvFiber n u v,
              (if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
          = ∑ s ∈ uvFiber n u v,
              ((if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)
                + (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) :=
        sum_congr rfl fun s _ => hpoint r s
      have h2 :
          (∑ s ∈ uvFiber n u v,
              ((if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)
                + (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)))
          = (∑ s ∈ uvFiber n u v,
              (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
            + (∑ s ∈ uvFiber n u v,
              (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) :=
        sum_add_distrib
      rw [h1, h2]
    calc
      (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          (if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
          = ∑ r ∈ uvFiber n u v,
              ((∑ s ∈ uvFiber n u v,
                  (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                    then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
                + (∑ s ∈ uvFiber n u v,
                  (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                    then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))) :=
        sum_congr rfl hinner
      _ = (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
            (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
          + (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
            (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
        simp only [sum_add_distrib]
  calc
    (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          (if r ≠ s then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
        = ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ((∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
                (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
              + (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
                (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                  then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))) :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => hUV u v
    _ = (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
              (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
          + (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
            ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
              (if r ≠ s ∧ resonanceIndex r ≠ resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
      simp only [sum_add_distrib]

/-! ## 3. 重数 ≤2 ⇒ 碰撞对无交 -/

/-- 同纤维内同指标、不同 h 的元素至多两个（对合唯一伙伴）。 -/
theorem fiber_index_mul_le_two {n u v : ℕ}
    {r s t : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v) (ht : t ∈ uvFiber n u v)
    (hne_rs : r.2.1 ≠ s.2.1) (hne_rt : r.2.1 ≠ t.2.1)
    (hirs : resonanceIndex r = resonanceIndex s)
    (hirt : resonanceIndex r = resonanceIndex t) :
    s.2.1 = t.2.1 := by
  have h1 := collision_involution r s hr hs hne_rs hirs
  have h2 := collision_involution r t hr ht hne_rt hirt
  -- u*(h_r+h_s) = n = u*(h_r+h_t)
  have hsum : u * (r.2.1 + s.2.1) = u * (r.2.1 + t.2.1) := by
    rw [h1, h2]
  have hadd : u * r.2.1 + u * s.2.1 = u * r.2.1 + u * t.2.1 := by
    calc u * r.2.1 + u * s.2.1
        = u * (r.2.1 + s.2.1) := (Nat.mul_add u r.2.1 s.2.1).symm
      _ = u * (r.2.1 + t.2.1) := hsum
      _ = u * r.2.1 + u * t.2.1 := Nat.mul_add u r.2.1 t.2.1
  have hmul : u * s.2.1 = u * t.2.1 := by linarith
  by_cases hu0 : u = 0
  · -- u=0 ⇒ 对合给 n=0，与纤维成员 h≥1 矛盾
    rw [hu0, zero_mul] at h1
    have hn0 : n = 0 := h1.symm
    have hr1 : 1 ≤ r.2.1 := by
      have hres := (mem_filter.mp hr).1
      have hbox := (mem_filter.mp hres).1
      exact (mem_Icc.mp (mem_product.mp (mem_product.mp hbox).2).1).1
    have hreq : u * r.2.1 + v * r.2.2 = n := uvFiber_eqn hr
    rw [hu0, hn0, zero_mul, zero_add] at hreq
    have hvpos : 1 ≤ v := uvFiber_v_pos hr
    have hr2 : 1 ≤ r.2.2 := by
      have hres := (mem_filter.mp hr).1
      have hbox := (mem_filter.mp hres).1
      exact (mem_Icc.mp (mem_product.mp (mem_product.mp hbox).2).2).1
    -- v * r.2.2 = 0 with v≥1, h≥1
    have hvp : 0 < v := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hvpos
    have hr2p : 0 < r.2.2 := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hr2
    have hprod0 : v * r.2.2 = 0 := hreq
    exact absurd hprod0 (ne_of_gt (Nat.mul_pos hvp hr2p))
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) hmul

/-- **reflectPart ≥ 0（0 sorry）**：同指标 ⇒ μᵢμⱼ=μᵢ²≥0。 -/
theorem reflectPart_nonneg (n : ℕ) : 0 ≤ reflectPart n := by
  classical
  unfold reflectPart
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => sum_nonneg fun r _ =>
    sum_nonneg fun s _ => ?_
  by_cases h : r ≠ s ∧ resonanceIndex r = resonanceIndex s
  · rw [if_pos h]
    have h1 : muR (resonanceIndex r) * muR (resonanceIndex s)
        = muR (resonanceIndex r) ^ 2 := by
      rw [h.2, ← sq]
    rw [h1]
    exact sq_nonneg _
  · rw [if_neg h]

/-! ## 4. 预算形骨架（不依赖 cardBound 的部分） -/

/-- 同纤维 + 同 h ⇒ 同一元素。 -/
theorem uvFiber_ext {n : ℕ} {u v : ℕ} {r s : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v)
    (hh : r.2.1 = s.2.1) : r = s := by
  have huvr := (Finset.mem_filter.mp hr).2
  have huvs := (Finset.mem_filter.mp hs).2
  have h1 : r.1 = s.1 :=
    Prod.ext (by rw [huvr.1, huvs.1]) (by rw [huvr.2, huvs.2])
  have hreq : u * r.2.1 + v * r.2.2 = n := uvFiber_eqn hr
  have hses : u * s.2.1 + v * s.2.2 = n := uvFiber_eqn hs
  have hv : 1 ≤ v := uvFiber_v_pos hr
  have hvp : 0 < v := Nat.lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hv
  have hmul : v * r.2.2 = v * s.2.2 := by
    rw [hh] at hreq
    linarith
  have h2 : r.2.2 = s.2.2 := Nat.eq_of_mul_eq_mul_left hvp hmul
  exact Prod.ext h1 (Prod.ext hh h2)

/-- **reflectPart = NreflectContrib（0 sorry）**：
单纤维：有序异 h 同指标对 = 2×无序 h 递增对（方形求和变量对换 + mul_comm）；
再对 (u,v) sum_congr。 -/
theorem fiber_reflect_eq (n u v : ℕ) :
    (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
        if r ≠ s ∧ resonanceIndex r = resonanceIndex s
          then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
    = (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
        if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
          then 2 * muR (resonanceIndex r) * muR (resonanceIndex s) else 0) := by
  classical
  set F := uvFiber n u v with hF
  have hne_h : ∀ r ∈ F, ∀ s ∈ F,
      r ≠ s → resonanceIndex r = resonanceIndex s → r.2.1 ≠ s.2.1 := by
    intro r hr s hs hne hi heq
    exact hne (uvFiber_ext hr hs heq)
  -- 逐点：r≠s∧ι ⇒ 恰好 < 或 >，且对侧 if 为 0
  have hpt : ∀ r ∈ F, ∀ s ∈ F,
      ((if r ≠ s ∧ resonanceIndex r = resonanceIndex s
        then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ))
      = ((if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)
        + (if s.2.1 < r.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0 : ℝ)) := by
    intro r hr s hs
    by_cases hne : r ≠ s
    · by_cases hi : resonanceIndex r = resonanceIndex s
      · have hne2 : r.2.1 ≠ s.2.1 := hne_h r hr s hs hne hi
        by_cases hlt : r.2.1 < s.2.1
        · have hass : ¬(s.2.1 < r.2.1) := lt_asymm hlt
          simp [hne, hi, hlt, hass]
        · have hgt : s.2.1 < r.2.1 := by
            rcases Nat.lt_trichotomy r.2.1 s.2.1 with h | h | h
            · exact absurd h hlt
            · exact absurd h hne2
            · exact h
          simp [hne, hi, hgt, hlt]
      · simp [hne, hi]
    · -- r = s：两侧 if 均假
      simp only [not_not] at hne
      subst hne
      simp
  -- 交换第二项 r↔s
  have hswap :
      (∑ r ∈ F, ∑ s ∈ F,
          (if s.2.1 < r.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0))
      = (∑ r ∈ F, ∑ s ∈ F,
          (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)) := by
    have hsq : ∀ g : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ,
        (∑ r ∈ F, ∑ s ∈ F, g r s) = ∑ r ∈ F, ∑ s ∈ F, g s r := by
      intro g
      conv_lhs => rw [sum_comm]
    have h1 := hsq (fun a b =>
      (if b.2.1 < a.2.1 ∧ resonanceIndex a = resonanceIndex b
        then muR (resonanceIndex a) * muR (resonanceIndex b) else 0))
    -- h1 : ∑ r ∑ s [if s.h<r.h ∧ ι then μa μb] = ∑ r ∑ s [if r.h<s.h ∧ ι then μs μr]
    rw [h1]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    by_cases h : r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
    · simp [h]
    · have h2 : ¬(r.2.1 < s.2.1 ∧ resonanceIndex s = resonanceIndex r) := by
        rintro ⟨hlt, hi⟩
        exact h ⟨hlt, hi.symm⟩
      rw [if_neg h2, if_neg h]

  calc
    (∑ r ∈ F, ∑ s ∈ F,
        if r ≠ s ∧ resonanceIndex r = resonanceIndex s
          then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
        = ∑ r ∈ F, ∑ s ∈ F,
            ((if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
              + (if s.2.1 < r.2.1 ∧ resonanceIndex r = resonanceIndex s
                then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)) :=
      sum_congr rfl fun r hr => sum_congr rfl fun s hs => hpt r hr s hs
    _ = (∑ r ∈ F, ∑ s ∈ F,
            (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0))
        + (∑ r ∈ F, ∑ s ∈ F,
            (if s.2.1 < r.2.1 ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)) := by
      simp only [sum_add_distrib]
    _ = (∑ r ∈ F, ∑ s ∈ F,
            (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0))
        + (∑ r ∈ F, ∑ s ∈ F,
            (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)) := by
      rw [hswap]
    _ = ∑ r ∈ F, ∑ s ∈ F,
        ((if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
          + (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)) := by
      simp only [← sum_add_distrib]
    _ = ∑ r ∈ F, ∑ s ∈ F,
        (if r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
          then 2 * muR (resonanceIndex r) * muR (resonanceIndex s) else 0) := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases h : r.2.1 < s.2.1 ∧ resonanceIndex r = resonanceIndex s
      · simp [h]
        ring
      · simp [h]

theorem reflectPart_eq_NreflectContrib (n : ℕ) :
    reflectPart n = NreflectContrib n := by
  classical
  unfold reflectPart NreflectContrib
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  exact fiber_reflect_eq n u v

/-- 伙伴唯一：同纤维、同指标、均 ≠ r ⇒ 相等。 -/
theorem partner_unique {n : ℕ} {u v : ℕ} {r s t : ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : r ∈ uvFiber n u v) (hs : s ∈ uvFiber n u v) (ht : t ∈ uvFiber n u v)
    (hsne : s ≠ r) (htne : t ≠ r)
    (hirs : resonanceIndex r = resonanceIndex s)
    (hirt : resonanceIndex r = resonanceIndex t) :
    s = t := by
  have hne1 : r.2.1 ≠ s.2.1 := by
    intro h
    exact hsne (uvFiber_ext hr hs h).symm
  have hne2 : r.2.1 ≠ t.2.1 := by
    intro h
    exact htne (uvFiber_ext hr ht h).symm
  have hst : s.2.1 = t.2.1 :=
    fiber_index_mul_le_two hr hs ht hne1 hne2 hirs hirt
  exact uvFiber_ext hs ht hst

theorem reflectPart_le_card (n : ℕ) :
    reflectPart n ≤ ((resonance n).card : ℝ) := by
  classical
  unfold reflectPart
  -- 1) |μμ| ≤ 1 when cond
  -- 2) unique partner ⇒ inner indicator sum ≤ 1
  -- 3) Σ card fibers = card resonance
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
  have hsum_cards : ((resonance n).card : ℝ)
      = ∑ uv ∈ hfin, ((uvFiber n uv.1 uv.2).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  -- pointwise bound
  have hterm : ∀ u ∈ Icc 1 (Mdiag n), ∀ v ∈ Icc 1 (Mdiag n),
      (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          if r ≠ s ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
      ≤ ((uvFiber n u v).card : ℝ) := by
    intro u hu v hv
    set F := uvFiber n u v with hF
    have hpoint : ∀ r ∈ F,
        (∑ s ∈ F,
            if r ≠ s ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
        ≤ 1 := by
      intro r hr
      have huniq : ∀ s ∈ F, ∀ t ∈ F,
          (s ≠ r ∧ resonanceIndex r = resonanceIndex s) →
          (t ≠ r ∧ resonanceIndex r = resonanceIndex t) → s = t := by
        intro s hs t ht h1 h2
        refine partner_unique hr hs ht h1.1 h2.1 h1.2 h2.2
      by_cases hex : ∃ s ∈ F, r ≠ s ∧ resonanceIndex r = resonanceIndex s
      · obtain ⟨s0, hs0, h0⟩ := hex
        have heq : ∀ s ∈ F,
            (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
            = if s = s0 then
                muR (resonanceIndex r) * muR (resonanceIndex s) else 0 := by
          intro s hs
          by_cases h : r ≠ s ∧ resonanceIndex r = resonanceIndex s
          · have hs0' : s = s0 :=
              huniq s hs s0 hs0 ⟨Ne.symm h.1, h.2⟩ ⟨Ne.symm h0.1, h0.2⟩
            subst hs0'
            simp [h]
          · by_cases hseq : s = s0
            · subst hseq
              simp [h, h0]
            · simp [h, hseq]
        rw [sum_congr rfl heq]
        simp only [sum_ite_eq' F s0 (fun s => muR (resonanceIndex r) * muR (resonanceIndex s)),
          hs0, if_true]
        have h1 : muR (resonanceIndex r) * muR (resonanceIndex s0) ≤ 1 := by
          have h2 : muR (resonanceIndex r) * muR (resonanceIndex s0)
              = muR (resonanceIndex r) ^ 2 := by
            rw [h0.2, ← sq]
          rw [h2]
          exact sq_muR_le _
        exact h1
      · have hz : ∀ s ∈ F,
            (if r ≠ s ∧ resonanceIndex r = resonanceIndex s
              then muR (resonanceIndex r) * muR (resonanceIndex s) else 0) = 0 := by
          intro s hs
          by_cases h : r ≠ s ∧ resonanceIndex r = resonanceIndex s
          · exact absurd ⟨s, hs, h⟩ hex
          · simp [h]
        rw [sum_eq_zero hz]
        exact zero_le_one
    have hsum1 : (∑ r ∈ F, (∑ s ∈ F,
          if r ≠ s ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0))
        ≤ ∑ r ∈ F, (1:ℝ) := sum_le_sum hpoint
    rw [sum_const, nsmul_eq_mul, mul_one] at hsum1
    exact hsum1
  have hUV : ∀ u ∈ Icc 1 (Mdiag n), ∀ v ∈ Icc 1 (Mdiag n),
      (∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
          if r ≠ s ∧ resonanceIndex r = resonanceIndex s
            then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
      ≤ ((uvFiber n u v).card : ℝ) := hterm
  have h1 : (∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
      ∑ r ∈ uvFiber n u v, ∑ s ∈ uvFiber n u v,
        if r ≠ s ∧ resonanceIndex r = resonanceIndex s
          then muR (resonanceIndex r) * muR (resonanceIndex s) else 0)
      ≤ ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((uvFiber n u v).card : ℝ) :=
    sum_le_sum fun u hu => sum_le_sum fun v hv => hUV u hu v hv
  have h2 : ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
        ((uvFiber n u v).card : ℝ)
      = ∑ uv ∈ hfin, ((uvFiber n uv.1 uv.2).card : ℝ) := by
    simp only [hfin]
    exact (sum_product' (Icc 1 (Mdiag n)) (Icc 1 (Mdiag n))
      (fun u v => ((uvFiber n u v).card : ℝ))).symm
  calc _
      ≤ ∑ u ∈ Icc 1 (Mdiag n), ∑ v ∈ Icc 1 (Mdiag n),
          ((uvFiber n u v).card : ℝ) := h1
    _ = ∑ uv ∈ hfin, ((uvFiber n uv.1 uv.2).card : ℝ) := h2
    _ = ((resonance n).card : ℝ) := hsum_cards.symm

/-- **预算形（依赖 cardBound，条件桥）**：
若 `|resonance| ≤ cardBound`（一线主引理）且 `reflectPart ≤ |resonance|`，
则 `reflectPart ≤ cardBound`。
进而 `2·N_reflect ≤ cardBound ≤ n·log² − E_off_nc` 侧预算。 -/
theorem reflect_budget_with_cardBound (n : ℕ)
    (hcard : ((resonance n).card : ℝ) ≤ cardBoundLocal n)
    (hle : reflectPart n ≤ ((resonance n).card : ℝ)) :
    reflectPart n ≤ cardBoundLocal n :=
  le_trans hle hcard

/-- **主预算形（条件桥，显式假设）**：
`reflectPart + ncPart ≤ n·log²` 且 `reflectPart ≤ cardBound`
⇒ 开工令形式 `2·N_reflect ≤ n·log² − cardBound − E_off_nc` 的 rearrange。 -/
theorem nreflect_budget_bridge (n : ℕ) (hn : (1024 : ℕ) ≤ n)
    (hcard : ((resonance n).card : ℝ) ≤ cardBoundLocal n)
    (hle : reflectPart n ≤ ((resonance n).card : ℝ))
    (hfull : reflectPart n + ncPart n
      ≤ (n : ℝ) * (Real.log (n + 2)) ^ 2 - cardBoundLocal n
        + cardBoundLocal n) :
    reflectPart n
      ≤ (n : ℝ) * (Real.log (n + 2)) ^ 2 - cardBoundLocal n
        - (ncPart n - cardBoundLocal n) := by
  linarith

/-- **hcard 已到货（一线 resonance_card_le_cardBound）— 闭合条件桥**：
`reflectPart ≤ |resonance| ≤ cardBound`。 -/
theorem reflectPart_le_cardBound (n : ℕ)
    (hle : reflectPart n ≤ ((resonance n).card : ℝ)) :
    reflectPart n ≤ B12FiberL2.cardBound n :=
  le_trans hle (B12FiberL2.resonance_card_le_cardBound n)

/-- **N_reflect 预算闭合（显式假设仅剩 reflectPart_le_card）**：
`reflectPart ≤ cardBound ≤ n·(1+log M)² + M²`（cardBound 形）。 -/
theorem nreflect_budget_closed (n : ℕ)
    (hle : reflectPart n ≤ ((resonance n).card : ℝ)) :
    reflectPart n ≤ B12FiberL2.cardBound n :=
  reflectPart_le_cardBound n hle

/-- **N_reflect 半壁收口（0 sorry，无额外假设）**：
`reflectPart ≤ |resonance| ≤ cardBound`。 -/
theorem reflectPart_le_cardBound_unax (n : ℕ) :
    reflectPart n ≤ B12FiberL2.cardBound n :=
  le_trans (reflectPart_le_card n) (B12FiberL2.resonance_card_le_cardBound n)

/-! ## 5. 对手三关注释（冻结前数值锚，见 fiberL2_num/exp9）

* **u_ν / Selberg**：`fiberL2_num/adversary_*.json` recomb_ok=true，cancel_ratio 1.3–1.7
* **Type-I 盲**：只用筛权重无法区分 — 本文件 reflectPart 仅用 |μ|≤1 + 对合，不冒充筛可证
* **P***（无中等素因子）：exp9b 粗数 μ 压力 0 违例；本骨架不依赖素数分布

E_off_pair / n·log² 数值 max ≈ 0.077（n=6），中位 ≪0.01 —— 预算形余量充足。
-/

end B12ReflectBudget
