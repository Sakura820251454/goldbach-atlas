/-- 莫比乌斯除数和单位脉冲律（实数形式）：`∑_{d ∈ m.divisors} μ(d) = if m = 1 then 1 else 0`。 -/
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

/-- 算术函数 `f` 的除数累加和 `L_f(r) = ∑_{a ∣ r} f(a)`（当 `f = Λ` 时即为 `log r`）。 -/
def divisorSumFn (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ a ∈ r.divisors, f a

/-- Vaughan 第 0 项（极短支集项 `k ≤ V₀`）。 -/
def vaughanTiny (V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ V₀ then f k else 0

/-- Vaughan Type-I 对数光滑项：`∑_{a ∣ k} ∑_{d ∣ (k/a), d ≤ U₀} f(a) μ(d)`。 -/
def vaughanTypeILog (U₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors, ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
    f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-I 常权光滑项：`∑_{a ∣ k, a ≤ V₀} ∑_{d ∣ (k/a), d ≤ U₀} f(a) μ(d)`。 -/
def vaughanTypeIOne (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
    ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- Vaughan Type-II 双线性核项：`∑_{a ∣ k, a > V₀} ∑_{d ∣ (k/a), d > U₀} f(a) μ(d)`。 -/
def vaughanTypeII (U₀ V₀ : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ k.divisors.filter (fun a => V₀ < a),
    ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- **R22-1（精确四项 Vaughan 恒等式，零误差、对一切算术函数 `f` 与正整数 `k ≥ 1` 成立）**：
`f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k - vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k`。 -/
theorem vaughan_exact_identity (U₀ V₀ : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    f k = vaughanTiny V₀ f k + vaughanTypeILog U₀ f k -
      vaughanTypeIOne U₀ V₀ f k + vaughanTypeII U₀ V₀ f k := by
  have hk_ne : k ≠ 0 := by omega
  have hfull : (∑ a ∈ k.divisors, ∑ d ∈ (k / a).divisors,
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = f k := by
    have hinner : ∀ a ∈ k.divisors,
        (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
          = if a = k then f k else 0 := by
      intro a ha
      rw [← Finset.mul_sum, moebius_sum_divisors (k / a)]
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      by_cases hak : a = k
      · subst hak
        rw [Nat.div_self ha_pos]
        simp
      · have hdiv_ne1 : k / a ≠ 1 := by
          intro h1
          have hmul : k / a * a = k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
          rw [h1, one_mul] at hmul
          exact hak hmul
        simp [hak, hdiv_ne1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' k.divisors k]
    have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk_ne⟩
    simp [hk_mem]
  have htiny : (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = vaughanTiny V₀ f k := by
    have hinner : ∀ a ∈ k.divisors.filter (fun a => a ≤ V₀),
        (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
          = if a = k then f k else 0 := by
      intro a ha
      have ha_div : a ∈ k.divisors := (Finset.mem_filter.mp ha).1
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha_div
      rw [← Finset.mul_sum, moebius_sum_divisors (k / a)]
      by_cases hak : a = k
      · subst hak
        rw [Nat.div_self ha_pos]
        simp
      · have hdiv_ne1 : k / a ≠ 1 := by
          intro h1
          have hmul : k / a * a = k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha_div)
          rw [h1, one_mul] at hmul
          exact hak hmul
        simp [hak, hdiv_ne1]
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_ite_eq' (k.divisors.filter (fun a => a ≤ V₀)) k]
    unfold vaughanTiny
    have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk_ne⟩
    by_cases hkV : k ≤ V₀ <;> simp [hk_mem, hkV]
  have hd_split : ∀ a : ℕ,
      (∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
            f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
            f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    intro a
    have hnot : (k / a).divisors.filter (fun d => ¬ (d ≤ U₀))
        = (k / a).divisors.filter (fun d => U₀ < d) := by
      ext d
      simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not (k / a).divisors (fun d => d ≤ U₀) _).symm
  have ha_split : ∀ g : ℕ → ℝ,
      (∑ a ∈ k.divisors, g a)
        = (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀), g a) +
          (∑ a ∈ k.divisors.filter (fun a => V₀ < a), g a) := by
    intro g
    have hnot : k.divisors.filter (fun a => ¬ (a ≤ V₀))
        = k.divisors.filter (fun a => V₀ < a) := by
      ext a
      simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not k.divisors (fun a => a ≤ V₀) g).symm
  unfold vaughanTypeILog vaughanTypeIOne vaughanTypeII
  rw [← hfull, ← htiny]
  have h1 := ha_split (fun a =>
    ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  have h2 : (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
            ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ a ∈ k.divisors.filter (fun a => a ≤ V₀),
            ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hd_split a)
  have h3 : (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
      ∑ d ∈ (k / a).divisors, f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        = (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
            ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) +
          (∑ a ∈ k.divisors.filter (fun a => V₀ < a),
            ∑ d ∈ (k / a).divisors.filter (fun d => U₀ < d),
              f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hd_split a)
  have h4 := ha_split (fun a =>
    ∑ d ∈ (k / a).divisors.filter (fun d => d ≤ U₀),
      f a * ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  linarith [h1, h2, h3, h4]
