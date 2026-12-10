import Mathlib

/-!
# L-goldbach-moving-binary-radix-sparse-digital-exceptions

免 claim 直传 · 首胜 A1。

POC-A：k=4..12 `bad=∅`（`research_local/poc_a/`）。
结构：`n ∈ movingSet k → Even n ∧ 2^k ∣ n ∧ 4 ≤ n`（k ≥ 2）。

层：S0 card（幂和单射）· S1 范围 · S2 偶/整除 · **S5 主 sorry** · 冻结定理。
-/

noncomputable section

open scoped BigOperators

namespace Conjectures.Goldbach

/-- 冻结 statement 中的 `A`。 -/
def movingSet (k : ℕ) : Finset ℕ :=
  let b : ℕ := 2 ^ k
  ((Finset.Icc 1 (k - 1)).powerset).image
    (fun J => b ^ k + ∑ j ∈ J, b ^ j)

/-- 冻结 statement 中的 `bad`。 -/
noncomputable def movingBad (k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
    (Classical.decPred _) (movingSet k)

/-! ### 幂和界 -/

theorem sum_pow_range_lt' (b m : ℕ) (hb : 2 ≤ b) :
    (∑ j ∈ Finset.range m, b ^ j) < b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [Nat.mul_le_mul_right (b ^ m) hb]

theorem sum_pow_subset_lt {b m : ℕ} (hb : 2 ≤ b) {J : Finset ℕ}
    (hJ : J ⊆ Finset.range m) : (∑ j ∈ J, b ^ j) < b ^ m :=
  lt_of_le_of_lt (Finset.sum_le_sum_of_subset hJ) (sum_pow_range_lt' b m hb)

/-! ### 幂和单射 -/

/--
`b ≥ 2`：子集幂和单射。
对 `n` 归纳（`n = max (J1 ∪ J2)` 的上界）：若两边都 `< n` 用 IH；
若一边含 `n` 另一边不含，则含 `n` 侧 `≥ b^n`，另一侧 `≤ ∑_{j<n} b^j < b^n`，矛盾。
-/
theorem sum_pow_injective_le (b n : ℕ) (hb : 2 ≤ b) :
    ∀ J1 J2 : Finset ℕ,
      (∀ j ∈ J1, j ≤ n) → (∀ j ∈ J2, j ≤ n) →
      (∑ j ∈ J1, b ^ j) = (∑ j ∈ J2, b ^ j) → J1 = J2 := by
  induction n with
  | zero =>
    intro J1 J2 h1 h2 hsum
    -- 元皆 ≤ 0 ⇒ J ⊆ {0}；故 J = ∅ 或 {0}
    have hsub1 : J1 ⊆ ({0} : Finset ℕ) := fun j hj => by simpa using h1 j hj
    have hsub2 : J2 ⊆ ({0} : Finset ℕ) := fun j hj => by simpa using h2 j hj
    have h01 : J1 = ∅ ∨ J1 = {0} := by
      rcases Finset.eq_empty_or_nonempty J1 with h | h
      · exact Or.inl h
      · right
        obtain ⟨j, hj⟩ := h
        have hj0 : j = 0 := by simpa using hsub1 hj
        subst hj0
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hj, fun y hy => by simpa using hsub1 hy⟩
    have h02 : J2 = ∅ ∨ J2 = {0} := by
      rcases Finset.eq_empty_or_nonempty J2 with h | h
      · exact Or.inl h
      · right
        obtain ⟨j, hj⟩ := h
        have hj0 : j = 0 := by simpa using hsub2 hj
        subst hj0
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hj, fun y hy => by simpa using hsub2 hy⟩
    rcases h01 with hJ1 | hJ1 <;> rcases h02 with hJ2 | hJ2
    · rw [hJ1, hJ2]
    · rw [hJ1, hJ2] at hsum
      simp at hsum
    · rw [hJ1, hJ2] at hsum
      simp at hsum
    · rw [hJ1, hJ2]
  | succ n ih =>
    intro J1 J2 h1 h2 hsum
    -- 目标绑定 n+1：h1/h2 : j ≤ n+1；消去的是 n+1
    by_cases hn1 : (n + 1) ∈ J1
    · by_cases hn2 : (n + 1) ∈ J2
      · have h1' : ∀ j ∈ J1.erase (n + 1), j ≤ n := by
          intro j hj
          have hj' := h1 j (Finset.mem_of_mem_erase hj)
          simp only [Finset.mem_erase] at hj
          omega
        have h2' : ∀ j ∈ J2.erase (n + 1), j ≤ n := by
          intro j hj
          have hj' := h2 j (Finset.mem_of_mem_erase hj)
          simp only [Finset.mem_erase] at hj
          omega
        have hsum' : (∑ j ∈ J1.erase (n + 1), b ^ j) =
            (∑ j ∈ J2.erase (n + 1), b ^ j) := by
          have cJ1 : J1 = Finset.cons (n + 1) (J1.erase (n + 1)) (by
            simp [Finset.mem_erase]) := by
            ext j
            simp only [Finset.mem_cons, Finset.mem_erase]
            constructor
            · intro hj
              by_cases heq : j = n + 1
              · exact Or.inl heq
              · exact Or.inr ⟨heq, hj⟩
            · rintro (rfl | ⟨_, hj⟩)
              · exact hn1
              · exact hj
          have cJ2 : J2 = Finset.cons (n + 1) (J2.erase (n + 1)) (by
            simp [Finset.mem_erase]) := by
            ext j
            simp only [Finset.mem_cons, Finset.mem_erase]
            constructor
            · intro hj
              by_cases heq : j = n + 1
              · exact Or.inl heq
              · exact Or.inr ⟨heq, hj⟩
            · rintro (rfl | ⟨_, hj⟩)
              · exact hn2
              · exact hj
          rw [cJ1, cJ2, Finset.sum_cons, Finset.sum_cons] at hsum
          linarith
        have heq : J1.erase (n + 1) = J2.erase (n + 1) :=
          ih (J1.erase (n + 1)) (J2.erase (n + 1)) h1' h2' hsum'
        rw [← Finset.insert_erase hn1, ← Finset.insert_erase hn2, heq]
      · have hlt2 : (∑ j ∈ J2, b ^ j) < b ^ (n + 1) := by
          have hsub : J2 ⊆ Finset.range (n + 1) := by
            intro j hj
            simp only [Finset.mem_range]
            have h2j := h2 j hj
            by_cases heq : j = n + 1
            · subst heq; exact absurd hj hn2
            · omega
          exact sum_pow_subset_lt hb hsub
        have hge1 : b ^ (n + 1) ≤ ∑ j ∈ J1, b ^ j := by
          have cJ1 : J1 = Finset.cons (n + 1) (J1.erase (n + 1)) (by
            simp [Finset.mem_erase]) := by
            ext j
            simp only [Finset.mem_cons, Finset.mem_erase]
            constructor
            · intro hj
              by_cases heq : j = n + 1
              · exact Or.inl heq
              · exact Or.inr ⟨heq, hj⟩
            · rintro (rfl | ⟨_, hj⟩)
              · exact hn1
              · exact hj
          rw [cJ1, Finset.sum_cons]
          exact Nat.le_add_right _ _
        linarith
    · by_cases hn2 : (n + 1) ∈ J2
      · have hlt1 : (∑ j ∈ J1, b ^ j) < b ^ (n + 1) := by
          have hsub : J1 ⊆ Finset.range (n + 1) := by
            intro j hj
            simp only [Finset.mem_range]
            have h1j := h1 j hj
            by_cases heq : j = n + 1
            · subst heq; exact absurd hj hn1
            · omega
          exact sum_pow_subset_lt hb hsub
        have hge2 : b ^ (n + 1) ≤ ∑ j ∈ J2, b ^ j := by
          have cJ2 : J2 = Finset.cons (n + 1) (J2.erase (n + 1)) (by
            simp [Finset.mem_erase]) := by
            ext j
            simp only [Finset.mem_cons, Finset.mem_erase]
            constructor
            · intro hj
              by_cases heq : j = n + 1
              · exact Or.inl heq
              · exact Or.inr ⟨heq, hj⟩
            · rintro (rfl | ⟨_, hj⟩)
              · exact hn2
              · exact hj
          rw [cJ2, Finset.sum_cons]
          exact Nat.le_add_right _ _
        linarith
      · have h1n : ∀ j ∈ J1, j ≤ n := by
          intro j hj
          have h1j := h1 j hj
          by_cases heq : j = n + 1
          · subst heq; exact absurd hj hn1
          · omega
        have h2n : ∀ j ∈ J2, j ≤ n := by
          intro j hj
          have h2j := h2 j hj
          by_cases heq : j = n + 1
          · subst heq; exact absurd hj hn2
          · omega
        exact ih J1 J2 h1n h2n hsum

theorem sum_pow_injective (b : ℕ) (hb : 2 ≤ b) :
    Function.Injective (fun J : Finset ℕ => ∑ j ∈ J, b ^ j) := by
  classical
  intro J1 J2 h
  -- 取 n ≥ 所有元（空集时 n = 0）
  set n : ℕ := (J1 ∪ J2).sup id with hn
  have h1 : ∀ j ∈ J1, j ≤ n := by
    intro j hj
    exact Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inl hj))
  have h2 : ∀ j ∈ J2, j ≤ n := by
    intro j hj
    exact Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inr hj))
  exact sum_pow_injective_le b n hb J1 J2 h1 h2 h

theorem card_movingSet (k : ℕ) : (movingSet k).card = 2 ^ (k - 1) := by
  classical
  unfold movingSet
  set b := 2 ^ k with hbdef
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp [hbdef, Finset.Icc_self, Finset.powerset_empty]
  · have h2 : 2 ≤ b := by
      rw [hbdef]
      cases k with
      | zero => exact absurd hkpos (by omega)
      | succ m =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
    rw [Finset.card_image_of_injective _ (fun J1 J2 h => by
      have hs : (∑ j ∈ J1, b ^ j) = (∑ j ∈ J2, b ^ j) := by linarith
      exact sum_pow_injective b h2 hs),
      Finset.card_powerset]
    congr 1
    -- card (Icc 1 (k-1)) = k-1
    simp only [Nat.card_Icc]
    omega

/-! ### 范围 -/

theorem movingSet_mem_pow (k n : ℕ) (hn : n ∈ movingSet k) :
    (2 ^ k) ^ k ≤ n ∧ n < (2 ^ k) ^ k + (2 ^ k) ^ k := by
  classical
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hn
  simp only [Finset.mem_powerset] at hJ
  set b := 2 ^ k
  constructor
  · refine le_add_of_nonneg_right ?_
    positivity
  · have hsub : J ⊆ Finset.range k := by
      intro j hj
      have hjI := hJ hj
      simp only [Finset.mem_Icc] at hjI
      simp only [Finset.mem_range]
      omega
    have hb : 2 ≤ b ∨ b = 1 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · right
        show b = 1
        simp [b, h]
      · left
        show 2 ≤ 2 ^ k
        cases k with
        | zero => exact absurd h (by omega)
        | succ m =>
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          omega
    have hsum : (∑ j ∈ J, b ^ j) < b ^ k := by
      rcases hb with h2 | h1
      · exact sum_pow_subset_lt h2 hsub
      · -- b = 1: J ⊆ Icc 1 (k-1)，当 k=0 时 Icc 1 0 = ∅
        have hk0 : k = 0 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact h
          · have h2k : 2 ≤ b := by
              rw [show b = 2 ^ k from rfl]
              calc 2 ≤ 2 ^ 1 := by norm_num
                _ ≤ 2 ^ k := Nat.pow_le_pow_of_le (by norm_num) h
            omega
        subst hk0
        have hJ0 : J = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro j hj
          have hjI := hJ hj
          simp only [Finset.mem_Icc] at hjI; omega
        simp [hJ0]
    linarith

/-! ### 偶 / 整除 / ≥4 -/

theorem movingSet_even (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : n ∈ movingSet k) :
    Even n := by
  classical
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hn
  simp only [Finset.mem_powerset] at hJ
  set b := 2 ^ k
  have hb : Even b := by
    cases k with
    | zero => exact absurd hk (by omega)
    | succ m =>
      show Even (2 ^ (m + 1))
      exact ⟨2 ^ m, by ring⟩
  have he1 : Even (b ^ k) := by
    exact (Nat.even_pow' (Nat.pos_iff_ne_zero.mp (by omega))).mpr hb
  have he2 : Even (∑ j ∈ J, b ^ j) := by
    classical
    refine Finset.sum_induction (fun j => b ^ j) (fun n => Even n) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.even_add.mpr (iff_of_true ha hb)
    · exact ⟨0, rfl⟩
    · intro j hj
      have hjI := hJ hj
      simp only [Finset.mem_Icc] at hjI
      exact (Nat.even_pow' (Nat.pos_iff_ne_zero.mp (by omega))).mpr hb
  exact Nat.even_add.mpr (iff_of_true he1 he2)

theorem movingSet_dvd (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : n ∈ movingSet k) :
    2 ^ k ∣ n := by
  classical
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hn
  simp only [Finset.mem_powerset] at hJ
  set b := 2 ^ k
  apply dvd_add
  · exact ⟨b ^ (k - 1), by
        rw [show b ^ k = b ^ ((k - 1) + 1) from congrArg (fun m => b ^ m) (Nat.succ_pred_eq_of_pos (by omega)).symm, pow_succ]; ring⟩
  · refine Finset.dvd_sum ?_
    intro j hj
    have hjI := hJ hj
    simp only [Finset.mem_Icc] at hjI
    have hjpos : 0 < j := hjI.1
    exact ⟨b ^ (j - 1), by
        rw [show b ^ j = b ^ ((j - 1) + 1) from congrArg (fun m => b ^ m) (Nat.succ_pred_eq_of_pos hjpos).symm, pow_succ]; ring⟩

theorem movingSet_four_le (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : n ∈ movingSet k) :
    4 ≤ n := by
  have h := (movingSet_mem_pow k n hn).1
  have hb : 4 ≤ (2 ^ k) ^ k := by
    have hk2 : 2 ≤ k := hk
    have hge : 2 ≤ k := hk2
    have h2k : 2 ≤ 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd hk (by omega)
      · calc 2 ≤ 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_of_le (by norm_num) h
    calc
      (4:ℕ) ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_of_le (by norm_num) hge
      _ ≤ (2 ^ k) ^ k := Nat.le_self_pow (by omega) _
  linarith

/-! ### 具体小 k 的完整双素数（无 sorry） -/

/-- `movingSet 2 = {16, 20}`。 -/
theorem movingSet_two_eq : movingSet 2 = {16, 20} := by
  classical
  apply Finset.ext
  intro n
  simp only [movingSet, Finset.mem_image, Finset.mem_powerset, Finset.mem_Icc,
    Finset.mem_singleton]
  constructor
  · rintro ⟨J, hJ, heq⟩
    -- J ⊆ Icc 1 1 = {1}，故 J = ∅ 或 {1}
    have hsub : J ⊆ ({1} : Finset ℕ) := by
      intro x hx
      have hx' := hJ hx
      simp only [Finset.mem_Icc] at hx'
      have hx1 : x = 1 := by omega
      simp [hx1]
    have hJ01 : J = ∅ ∨ J = {1} := by
      rcases Finset.eq_empty_or_nonempty J with h | h
      · exact Or.inl h
      · right
        obtain ⟨x, hx⟩ := h
        have hx1 : x = 1 := by
          have := hsub hx
          simpa using this
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by subst hx1; exact hx, ?_⟩
        intro y hy
        have hy1 : y = 1 := by
          have := hsub hy
          simpa using this
        omega
    rcases hJ01 with hJeq | hJeq
    · subst hJeq; simp at heq; simp [heq]
    · subst hJeq; simp at heq; simp [heq]
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h <;> subst h
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩

/-- `k=2` 全体双素数：`16=3+13`，`20=3+17`。 -/
theorem movingSet_exists_goldbach_two (n : ℕ) (hn : n ∈ movingSet 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [movingSet_two_eq] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with (rfl | rfl)
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num⟩

/-- `movingSet 3 = {512, 520, 576, 584}`。 -/
theorem movingSet_three_eq :
    movingSet 3 = {512, 520, 576, 584} := by
  classical
  apply Finset.ext
  intro n
  simp only [movingSet, Finset.mem_image, Finset.mem_powerset, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨J, hJ, heq⟩
    -- J ⊆ Icc 1 2 = {1,2}，故 4 种可能
    have hsub : J ⊆ ({1, 2} : Finset ℕ) := by
      intro x hx
      have hx' := hJ hx
      simp only [Finset.mem_Icc] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    -- 枚举 J
    by_cases h1 : 1 ∈ J
    · by_cases h2 : 2 ∈ J
      · -- J = {1,2}
        have hle : ({1, 2} : Finset ℕ) ⊆ J := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h1
          · exact h2
        have hJeq : J = {1, 2} :=
          Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hle)
        subst hJeq
        simp at heq
        omega
      · -- J ⊆ {1}，且 1 ∈ J ⇒ J = {1}
        have hJ1 : J ⊆ ({1} : Finset ℕ) := by
          intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · simp [h]
          · subst h; exact absurd hx h2
        have hJeq : J = {1} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, ?_⟩
          intro y hy
          have hy1 : y = 1 := by
            have := hJ1 hy
            simpa using this
          omega
        subst hJeq
        simp at heq
        omega
    · -- 1 ∉ J
      by_cases h2 : 2 ∈ J
      · -- J = {2}
        have hJ2 : J ⊆ ({2} : Finset ℕ) := by
          intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · subst h; exact absurd hx h1
          · simp [h]
        have hJeq : J = {2} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, ?_⟩
          intro y hy
          have hy2 : y = 2 := by
            have := hJ2 hy
            simpa using this
          omega
        subst hJeq
        simp at heq
        omega
      · -- 1,2 ∉ J 且 J ⊆ {1,2} ⇒ J = ∅
        have hJ0 : J = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · subst h; exact h1 hx
          · subst h; exact h2 hx
        subst hJ0
        simp at heq
        omega
  · intro hn
    rcases hn with h | h | h | h <;> subst h
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{2}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{1, 2}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩

/-- `k=3` 全体双素数（显式分解，已核验）。 -/
theorem movingSet_exists_goldbach_three (n : ℕ) (hn : n ∈ movingSet 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [movingSet_three_eq] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with (rfl | rfl | rfl | rfl)
  · exact ⟨3, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by norm_num, by norm_num, by norm_num⟩

/-- `J ⊆ {1,2,3}` 的八种可能（用于 k=4）。 -/
private theorem subset_123_cases (J : Finset ℕ) (hJ : J ⊆ ({1, 2, 3} : Finset ℕ)) :
    J = ∅ ∨ J = {1} ∨ J = {2} ∨ J = {3} ∨
      J = {1, 2} ∨ J = {1, 3} ∨ J = {2, 3} ∨ J = {1, 2, 3} := by
  -- ∨ 右结合：pos1=left, pos k = right^{k-1}; left, pos8 = right^7
  by_cases h1 : 1 ∈ J
  · by_cases h2 : 2 ∈ J
    · by_cases h3 : 3 ∈ J
      · -- pos8 {1,2,3}
        right; right; right; right; right; right; right
        have hle : ({1, 2, 3} : Finset ℕ) ⊆ J := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h1
          · exact h2
          · exact h3
        exact Finset.eq_of_subset_of_card_le hJ (Finset.card_le_card hle)
      · -- pos5 {1,2}
        right; right; right; right; left
        have hle : ({1, 2} : Finset ℕ) ⊆ J := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h1
          · exact h2
        have hsub' : J ⊆ ({1, 2} : Finset ℕ) := by
          intro x hx
          have := hJ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · subst h; simp
          · subst h; simp
          · subst h; exact absurd hx h3
        exact Finset.eq_of_subset_of_card_le hsub' (Finset.card_le_card hle)
    · by_cases h3 : 3 ∈ J
      · -- pos6 {1,3}
        right; right; right; right; right; left
        have hle : ({1, 3} : Finset ℕ) ⊆ J := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h1
          · exact h3
        have hsub' : J ⊆ ({1, 3} : Finset ℕ) := by
          intro x hx
          have := hJ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · subst h; simp
          · subst h; exact absurd hx h2
          · subst h; simp
        exact Finset.eq_of_subset_of_card_le hsub' (Finset.card_le_card hle)
      · -- pos2 {1}
        right; left
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, ?_⟩
        intro y hy
        have := hJ hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · subst h; exact rfl
        · subst h; exact absurd hy h2
        · subst h; exact absurd hy h3
  · by_cases h2 : 2 ∈ J
    · by_cases h3 : 3 ∈ J
      · -- pos7 {2,3}
        right; right; right; right; right; right; left
        have hle : ({2, 3} : Finset ℕ) ⊆ J := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h2
          · exact h3
        have hsub' : J ⊆ ({2, 3} : Finset ℕ) := by
          intro x hx
          have := hJ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · subst h; exact absurd hx h1
          · subst h; simp
          · subst h; simp
        exact Finset.eq_of_subset_of_card_le hsub' (Finset.card_le_card hle)
      · -- pos3 {2}
        right; right; left
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, ?_⟩
        intro y hy
        have := hJ hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · subst h; exact absurd hy h1
        · subst h; exact rfl
        · subst h; exact absurd hy h3
    · by_cases h3 : 3 ∈ J
      · -- pos4 {3}
        right; right; right; left
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h3, ?_⟩
        intro y hy
        have := hJ hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h | h
        · subst h; exact absurd hy h1
        · subst h; exact absurd hy h2
        · subst h; exact rfl
      · -- pos1 ∅
        left
        exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          have := hJ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · subst h; exact h1 hx
          · subst h; exact h2 hx
          · subst h; exact h3 hx

/-- `movingSet 4` 的八个元素。 -/
theorem movingSet_four_eq :
    movingSet 4 =
      {65536, 65552, 65792, 65808, 69632, 69648, 69888, 69904} := by
  classical
  apply Finset.ext
  intro n
  simp only [movingSet, Finset.mem_image, Finset.mem_powerset, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨J, hJ, heq⟩
    have hsub : J ⊆ ({1, 2, 3} : Finset ℕ) := by
      intro x hx
      have hx' := hJ hx
      simp only [Finset.mem_Icc] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rcases subset_123_cases J hsub with hJeq | hJeq | hJeq | hJeq |
      hJeq | hJeq | hJeq | hJeq <;> subst hJeq <;> simp at heq <;> omega
  · intro hn
    rcases hn with h | h | h | h | h | h | h | h <;> subst h
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{2}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{1, 2}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{3}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{1, 3}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{2, 3}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩
    · exact ⟨{1, 2, 3}, by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_Icc]; omega, by simp⟩

/-- `k=4` 全体双素数（显式分解，已核验）。 -/
theorem movingSet_exists_goldbach_four (n : ℕ) (hn : n ∈ movingSet 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [movingSet_four_eq] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨17, 65519, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 65539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 65789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 69493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 69539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 69877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 69899, by norm_num, by norm_num, by norm_num⟩

/-- 低部 `t = n - 2^{k^2}` 为偶数（`n` 偶且高部偶，`k≥1`）。 -/
theorem movingSet_sub_pow_even (k n : ℕ) (hk : 1 ≤ k) (hn : n ∈ movingSet k) :
    Even (n - 2 ^ (k * k)) := by
  rcases Nat.eq_or_lt_of_le hk with h1 | h2
  · have h2n : n = 2 := by
      have hk1 : k = 1 := h1.symm
      subst hk1
      simp only [movingSet, Finset.mem_image] at hn
      obtain ⟨J, hJ, heq⟩ := hn
      simp only [Finset.mem_powerset] at hJ
      have hJ0 : J = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
        have hjI := hJ hj
        simp only [Finset.mem_Icc] at hjI; omega
      subst hJ0
      simp only [Finset.sum_empty] at heq
      norm_num at heq
      first | exact heq | exact heq.symm
    subst h1
    subst h2n
    simp
    try exact ⟨0, rfl⟩
  · have he := movingSet_even k (by omega : 2 ≤ k) n hn
    have hh : Even (2 ^ (k * k)) := by
      have hm : 0 < k * k := by positivity
      exact (Nat.even_pow' hm.ne').mpr ⟨1, rfl⟩
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, hb⟩ := hh
    rw [hb]
    refine ⟨a - b, ?_⟩
    omega

/-! ### S5a · 中点代数分解（无 sorry 的算术层） -/

/-- 任意偶数 `n = 2·half + t` 可写成 `half+a + half+b` 且 `a+b=t`。 -/
theorem midpoint_split (half t a b : ℕ) (h : a + b = t) :
    ∃ p q : ℕ, p = half + a ∧ q = half + b ∧ p + q = 2 * half + t := by
  refine ⟨half + a, half + b, rfl, rfl, ?_⟩
  omega

/-- A_k 元素必为 `2^{k^2} + t` 形（`t` 为 J 上的幂和）。 -/
theorem movingSet_add_form (k n : ℕ) (hn : n ∈ movingSet k) :
    ∃ t : ℕ, n = 2 ^ (k * k) + t := by
  -- 先展开 movingSet，再取原像，避免 let 体阻碍 mem_image
  have hn' : n ∈ movingSet k := hn
  simp only [movingSet] at hn'
  obtain ⟨J, _hJ, heq⟩ := Finset.mem_image.mp hn'
  refine ⟨∑ j ∈ J, (2 ^ k) ^ j, ?_⟩
  rw [← heq]
  simp [pow_mul]

/-- 构造用：低部 `t` 严格小于高部 `2^{k^2}`（故 `n < 2^{k^2+1}`）。 -/
theorem movingSet_add_form_t_lt (k n : ℕ) (_hk : 2 ≤ k) (hn : n ∈ movingSet k) :
    ∃ t : ℕ, n = 2 ^ (k * k) + t ∧ t < 2 ^ (k * k) := by
  obtain ⟨t, ht⟩ := movingSet_add_form k n hn
  refine ⟨t, ht, ?_⟩
  have hpow := (movingSet_mem_pow k n hn).2
  -- n < (2^k)^k + (2^k)^k = 2^{k*k} + 2^{k*k}
  have h2 : (2 ^ k) ^ k = 2 ^ (k * k) := by simp [pow_mul]
  rw [ht, h2] at hpow
  omega

/-- 中点代数：`k≥2` 时 `n = 2^{k^2}+t` ⇒ `n = half+a + half+b`，`half=2^{k^2-1}`，`a+b=t`（不涉素性）。 -/
theorem movingSet_midpoint_algebra (k n : ℕ) (hk : 2 ≤ k) (hn : n ∈ movingSet k) :
    ∃ a b : ℕ, a + b = n - 2 ^ (k * k) ∧
      2 ^ (k * k - 1) + a + (2 ^ (k * k - 1) + b) = n := by
  obtain ⟨t, ht⟩ := movingSet_add_form k n hn
  -- k≥2 ⇒ k*k ≥ 4 ≥ 1，故 succ_pred 合法
  have hm : 0 < k * k := by positivity
  have h2 : 2 * 2 ^ (k * k - 1) = 2 ^ (k * k) := by
    have : 2 ^ (k * k) = 2 ^ ((k * k - 1) + 1) :=
      congrArg (fun m => 2 ^ m) (Nat.succ_pred_eq_of_pos hm).symm
    rw [this, pow_succ]; ring
  -- t = n - 2^{k^2} is even (n even, 2^{k^2} even).
  -- When t >= 2: pick a=1, b=t-1, both odd (needed for half+a/b to be odd, hence possibly prime).
  -- When t = 0 (J=empty): a=b=0; half itself is even > 2, not prime -- handled as separate case in exists_goldbach.
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · refine ⟨0, 0, by omega, ?_⟩
    rw [ht, ht0]
    omega
  · refine ⟨1, t - 1, by omega, ?_⟩
    rw [ht]
    omega

/--
Constructive main hole: Goldbach decomposition for A_k elements.

Algebraic layer is done (movingSet_midpoint_algebra: p+q=n).
Primality splits into two honest open-type holes:
* emptyJ: Goldbach for 2^{k^2} (powers of 2) -- open.
* mid: Goldbach for 2^{k^2}+t (t>=2 even) -- open;
  midpoint a=1 fails (Fermat); POC searches odd splits; J={1} needs small primes.

Density bound allows O(1) exceptions, so emptyJ/J={1} could be exceptions
in a density proof; current chain proves the stronger empty-set statement.

Embedding DigitalSparseWeightSlices rejected (delta(2^k)->0;
see EMBED_OBSTACLE_20261207.md).
-/
-- J=empty case: n = 2^{k^2}. Need 2^{k^2} = p+q, both prime.
-- POC: half=2^{k^2-1}, half±d both prime for k=2..11 (d=3,15,75,...).
-- This is Goldbach for powers of 2 -- OPEN in general.
theorem movingSet_exists_goldbach_emptyJ (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 ^ (k * k) := by
  sorry -- Goldbach for 2^{k^2} (open; POC finds half±d for k<=11)

-- Nonempty-J case: t = n - 2^{k^2} >= 2 even. Need Goldbach for n = 2^{k^2}+t.
-- HONEST HOLE (Goldbach-type, open):
-- * Midpoint a=1 gives 2^{k^2-1}+1, composite for k!=3 (Fermat: 2^m+1 prime => m power of 2).
-- * POC searches odd splits a,b with a+b=t (works k<=8 except J={1}).
-- * J={1} (t=2^k): midpoint fails; small primes work (no general formula).
-- Statement below is the full existential (true conjecturally, open in general),
-- NOT a fixed-pair claim (which would be false for most k).
theorem movingSet_exists_goldbach_mid (k n : ℕ) (hk : 2 ≤ k)
    (hn : n ∈ movingSet k) (_ht : 2 ≤ n - 2 ^ (k * k)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry -- Goldbach for n=2^{k^2}+t (t>=2 even): open; POC finds primes by search, not a=1

theorem movingSet_exists_goldbach (k n : ℕ) (hk : 2 ≤ k) (hn : n ∈ movingSet k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  -- Small k already fully proved (no sorry): wire them in first.
  by_cases hk2 : k = 2
  · subst hk2; exact movingSet_exists_goldbach_two n hn
  by_cases hk3 : k = 3
  · subst hk3; exact movingSet_exists_goldbach_three n hn
  by_cases hk4 : k = 4
  · subst hk4; exact movingSet_exists_goldbach_four n hn
  -- k >= 5: k is not 2,3,4 and k >= 2
  obtain ⟨t, ht⟩ := movingSet_add_form k n hn
  -- t = n - 2^{k^2}. n even, 2^{k^2} even (k>=2) => t even, so t=0 or t>=2.
  have hne : Even n := movingSet_even k hk n hn
  have hn_mod : n % 2 = 0 := Nat.even_iff.mp hne
  have hpow_mod : (2 ^ (k * k)) % 2 = 0 := by
    have : Even (2 ^ (k * k)) := (Nat.even_pow' (Nat.pos_iff_ne_zero.mp (by positivity))).mpr even_two
    exact Nat.even_iff.mp this
  have ht_mod : t % 2 = 0 := by omega
  by_cases ht0 : t = 0
  · -- J=empty: n = 2^{k^2}
    have hn2 : n = 2 ^ (k * k) := by omega
    rw [hn2]
    exact movingSet_exists_goldbach_emptyJ k hk
  · -- t even, nonzero => t >= 2
    have ht2 : 2 ≤ t := by omega
    exact movingSet_exists_goldbach_mid k n hk hn (by omega)

/-- 空集是充分条件；POC 支持，但含幂次 2 的 Goldbach（开放）。 -/
theorem movingBad_eq_empty (k : ℕ) (hk : 2 ≤ k) : movingBad k = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro n hn
  simp only [movingBad, Finset.mem_filter] at hn
  -- hn.1 : n ∈ movingSet k, hn.2 : ¬∃ p q, …
  exact hn.2 (movingSet_exists_goldbach k n hk hn.1)

theorem target :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ((movingBad k).card : ℝ) ≤ C * Real.rpow 2 ((1 - δ) * ((k - 1 : ℕ) : ℝ)) := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, 2, by norm_num, fun k hk => ?_⟩
  have hempty : movingBad k = ∅ := movingBad_eq_empty k hk
  rw [hempty, Finset.card_empty]; simp; positivity

end Conjectures.Goldbach

/-! ### 冻结主定理（prepare 模板） -/

theorem Conjectures.Goldbach.MovingBinaryRadixSparseDigitalExceptions : (by
  classical
  exact
    let A : ℕ → Finset ℕ := fun k =>
      let b := 2 ^ k
      ((Finset.Icc 1 (k - 1)).powerset).image
        (fun J => b ^ k + ∑ j ∈ J, b ^ j)
    let bad : ℕ → Finset ℕ := fun k =>
      (A k).filter (fun n => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        ((bad k).card : ℝ) ≤ C * Real.rpow 2 ((1 - δ) * ((k - 1 : ℕ) : ℝ))) := by
  classical
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, 2, by norm_num, fun k hk => ?_⟩
  -- let 定义与 movingSet/movingBad 相同
  have hempty :
      (fun k =>
        let A : ℕ → Finset ℕ := fun k =>
          let b := 2 ^ k
          ((Finset.Icc 1 (k - 1)).powerset).image (fun J => b ^ k + ∑ j ∈ J, b ^ j)
        (A k).filter fun n => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) k
        = ∅ := by
    simpa [Conjectures.Goldbach.movingBad, Conjectures.Goldbach.movingSet]
      using Conjectures.Goldbach.movingBad_eq_empty k hk
  rw [hempty, Finset.card_empty]; simp; positivity
