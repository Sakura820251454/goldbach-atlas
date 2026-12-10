import Conjectures.Goldbach.B12Gate2
import Conjectures.Goldbach.B12FreqMult
import Conjectures.Goldbach.M3SumSqSub

/-!
# STEP6e M1 — mu cross structure (part of route A slow half)
-/

noncomputable section

set_option maxHeartbeats 2000000

namespace B12MuCross

open Finset B12Gate2 B12FreqMult

theorem abs_mu_le (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

def resonanceIndex (r : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  r.1.1 * r.1.2 + r.2.1 * r.2.2


/-- Cross = full double sum - diagonal (M1-1, 0 sorry). -/
theorem cross_sum_eq_sub
    (n : ℕ)
    (cross : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) :
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n, if r = r' then 0 else cross r r')
      = (∑ r ∈ resonance n, ∑ r' ∈ resonance n, cross r r')
        - ∑ r ∈ resonance n, cross r r := by
  classical
  have hif : ∀ a b : ((ℕ × ℕ) × (ℕ × ℕ)),
      (if a = b then 0 else cross a b)
        = cross a b - (if a = b then cross a b else 0) := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  calc
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n, if r = r' then 0 else cross r r')
        = ∑ r ∈ resonance n, ∑ r' ∈ resonance n,
            (cross r r' - if r = r' then cross r r' else 0) :=
      sum_congr rfl fun r _ => sum_congr rfl fun r' _ => hif r r'
    _ = (∑ r ∈ resonance n, ∑ r' ∈ resonance n, cross r r')
          - ∑ r ∈ resonance n, ∑ r' ∈ resonance n,
            (if r = r' then cross r r' else 0) := by
      simp only [sum_sub_distrib]
    _ = (∑ r ∈ resonance n, ∑ r' ∈ resonance n, cross r r')
          - ∑ r ∈ resonance n, cross r r := by
      congr 1
      refine sum_congr rfl fun r hr => ?_
      simp only [eq_comm, sum_ite_eq]
      simp [hr]

/-- [1,M] multiples of g0 count <= M/g0. -/
theorem card_multiples_in_Icc_le (M g0 : ℕ) (hg0 : 1 ≤ g0) :
    ((Finset.Icc 1 M).filter (fun b => g0 ∣ b)).card ≤ M / g0 := by
  have hsub :
      (Finset.Icc 1 M).filter (fun b => g0 ∣ b) ⊆
        (Finset.Icc 1 (M / g0)).image (fun q => g0 * q) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_mem, ⟨q, rfl⟩⟩
    rcases Finset.mem_Icc.mp hb_mem with ⟨hb1, hbM⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hq0
      have hq_zero : q = 0 := by omega
      subst hq_zero
      omega
    · exact Nat.le_div_iff_mul_le hg0 |>.mpr (by linarith)
  calc
    ((Finset.Icc 1 M).filter (fun b => g0 ∣ b)).card
        ≤ ((Finset.Icc 1 (M / g0)).image (fun q => g0 * q)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (M / g0)).card := Finset.card_image_le
    _ = M / g0 := by simp

/-- gcd = g0 pairs <= (M/g0)^2. -/
theorem card_gcd_fiber_le {B : Finset ℕ} {M g0 : ℕ}
    (hBM : B ⊆ Finset.Icc 1 M) (hg0 : 1 ≤ g0) :
    ((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card ≤ (M / g0) ^ 2 := by
  set S_g := (Finset.Icc 1 M).filter (fun b => g0 ∣ b)
  have hsub :
      (B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0) ⊆ S_g ×ˢ S_g := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpB, hgcd⟩
    rcases Finset.mem_product.mp hpB with ⟨hb1, hb2⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hBM hb1, ?_⟩
      rw [← hgcd]
      exact Nat.gcd_dvd_left p.1 p.2
    · refine Finset.mem_filter.mpr ⟨hBM hb2, ?_⟩
      rw [← hgcd]
      exact Nat.gcd_dvd_right p.1 p.2
  calc
    ((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card
        ≤ (S_g ×ˢ S_g).card := Finset.card_le_card hsub
    _ = S_g.card * S_g.card := Finset.card_product S_g S_g
    _ ≤ (M / g0) * (M / g0) :=
      Nat.mul_le_mul (card_multiples_in_Icc_le M g0 hg0)
        (card_multiples_in_Icc_le M g0 hg0)
    _ = (M / g0) ^ 2 := (sq (M / g0)).symm

/-- inv sq tail <= 1/G0. -/
theorem inv_sq_tail_le_inv (G0 M : ℕ) (hG0 : 1 ≤ G0) :
    (∑ g ∈ Finset.Ioc G0 M, (1 : ℝ) / ((g : ℝ) ^ 2)) ≤ 1 / (G0 : ℝ) := by
  by_cases hle : G0 ≤ M
  · have hterm : ∀ g ∈ Finset.Ioc G0 M,
        (1 : ℝ) / ((g : ℝ) ^ 2) ≤ 1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ) := by
      intro g hg
      rcases Finset.mem_Ioc.mp hg with ⟨hg_gt, _⟩
      have hg2 : 2 ≤ g := by omega
      have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hcast_sub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]
        simp
      have hdiff :
          1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ) = 1 / (((g - 1 : ℕ) : ℝ) * (g : ℝ)) := by
        field_simp [ne_of_gt hg1_pos, ne_of_gt hg_pos]
        linarith [hcast_sub]
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hg1_pos hg_pos) ?_
      nlinarith [hcast_sub]
    have hsum_le :
        (∑ g ∈ Finset.Ioc G0 M, (1 : ℝ) / ((g : ℝ) ^ 2)) ≤
          ∑ g ∈ Finset.Ioc G0 M, (1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ)) :=
      Finset.sum_le_sum hterm
    have htele : ∀ k : ℕ,
        (∑ g ∈ Finset.Ioc G0 (G0 + k), (1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ))) =
          1 / (G0 : ℝ) - 1 / ((G0 + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc_succ :
            Finset.Ioc G0 (G0 + (k + 1)) =
              insert (G0 + k + 1) (Finset.Ioc G0 (G0 + k)) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem : G0 + k + 1 ∉ Finset.Ioc G0 (G0 + k) := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hIoc_succ, Finset.sum_insert hnotmem, ih]
        have hsub_eq : G0 + k + 1 - 1 = G0 + k := by omega
        have hadd_eq : G0 + (k + 1) = G0 + k + 1 := by omega
        rw [hsub_eq, hadd_eq]
        ring
    have hM_eq : G0 + (M - G0) = M := by omega
    have htele_M := htele (M - G0)
    rw [hM_eq] at htele_M
    have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · have hempty : Finset.Ioc G0 M = ∅ := by
      ext x
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    positivity

/-- Large-gcd pair count <= M^2 / G0 (Umou C06-4 style, 0 sorry). -/
theorem card_large_gcd_pairs_le {B : Finset ℕ} {G0 M : ℕ}
    (hBM : B ⊆ Finset.Icc 1 M) (hG0 : 1 ≤ G0) :
    (((B ×ˢ B).filter (fun p => G0 < Nat.gcd p.1 p.2)).card : ℝ) ≤
      ((M : ℝ) ^ 2) / (G0 : ℝ) := by
  classical
  have hbiUnion :
      (B ×ˢ B).filter (fun p => G0 < Nat.gcd p.1 p.2) =
        (Finset.Ioc G0 M).biUnion
          (fun g0 => (B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpB, hgt⟩
      rcases Finset.mem_product.mp hpB with ⟨hb1, _⟩
      rcases Finset.mem_Icc.mp (hBM hb1) with ⟨hp1_ge1, hp1_leM⟩
      have hgcd_le_p1 : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 hp1_ge1
      exact ⟨Nat.gcd p.1 p.2, ⟨hgt, le_trans hgcd_le_p1 hp1_leM⟩, hpB, rfl⟩
    · rintro ⟨g0, ⟨hgt, _⟩, hpB, hgcd⟩
      exact ⟨hpB, hgcd.symm ▸ hgt⟩
  have hdisj :
      ((Finset.Ioc G0 M) : Set ℕ).PairwiseDisjoint
        (fun g0 => (B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)) := by
    intro g1 _ g2 _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  have hcard_eq :
      ((B ×ˢ B).filter (fun p => G0 < Nat.gcd p.1 p.2)).card =
        ∑ g0 ∈ Finset.Ioc G0 M,
          ((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card := by
    rw [hbiUnion, Finset.card_biUnion hdisj]
  rw [hcard_eq, Nat.cast_sum]
  have hterm_le : ∀ g0 ∈ Finset.Ioc G0 M,
      (((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card : ℝ) ≤
        ((M : ℝ) ^ 2) * ((1 : ℝ) / ((g0 : ℝ) ^ 2)) := by
    intro g0 hg0_mem
    rcases Finset.mem_Ioc.mp hg0_mem with ⟨hg_gt, _⟩
    have hg1 : 1 ≤ g0 := by omega
    have hnat := card_gcd_fiber_le hBM hg1
    have hcast1 :
        (((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card : ℝ) ≤
          (((M / g0 : ℕ) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv_le : ((M / g0 : ℕ) : ℝ) ≤ (M : ℝ) / (g0 : ℝ) := Nat.cast_div_le
    have hsq_le :
        (((M / g0 : ℕ) : ℝ) ^ 2) ≤ ((M : ℝ) / (g0 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 2
    refine le_trans hcast1 ?_
    refine le_trans (le_of_eq (by push_cast; rfl)) ?_
    refine le_trans hsq_le ?_
    field_simp
    exact le_refl _
  have hsum_le := inv_sq_tail_le_inv G0 M hG0
  calc
    (∑ g0 ∈ Finset.Ioc G0 M,
        (((B ×ˢ B).filter (fun p => Nat.gcd p.1 p.2 = g0)).card : ℝ))
        ≤ ∑ g0 ∈ Finset.Ioc G0 M,
            (M : ℝ) ^ 2 * ((1 : ℝ) / ((g0 : ℝ) ^ 2)) :=
      sum_le_sum hterm_le
    _ = (M : ℝ) ^ 2 * ∑ g0 ∈ Finset.Ioc G0 M,
            ((1 : ℝ) / ((g0 : ℝ) ^ 2)) := by
      rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) ^ 2 * (1 / (G0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (M : ℝ) ^ 2 / (G0 : ℝ) := by ring

/-! ## M2 — 重数×权重衔接引理 -/

/-- (u,v) 纤维：共振中左分量为 (u,v) 的子集。 -/
def uvFiber (n u v : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (resonance n).filter (fun r => r.1.1 = u ∧ r.1.2 = v)

/-- 纤维基数 ≤ n/M（经 r ↦ r.2 单射进 fiber_le 的滤集）。 -/
theorem uvFiber_card_le (n u v : ℕ) (hv : 1 ≤ v) :
    (uvFiber n u v).card ≤ n / Mdiag n := by
  classical
  -- inject r ↦ r.2 into the (h,h') filter (r.1 fixed in fibre)
  have hinj : Set.InjOn (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) => r.2)
      (uvFiber n u v : Set _) := by
    intro r hr s hs heq
    have hrf := (mem_filter.mp hr).2
    have hsf := (mem_filter.mp hs).2
    have h1 : r.1 = (u, v) := Prod.ext hrf.1 hrf.2
    have h2 : s.1 = (u, v) := Prod.ext hsf.1 hsf.2
    exact Prod.ext (by rw [h1, h2]) heq
  have himg : ∀ r ∈ uvFiber n u v,
      r.2 ∈ ((Icc 1 (n / Mdiag n)) ×ˢ (Icc 1 (n / Mdiag n))).filter
        (fun p => u * p.1 + v * p.2 = n) := by
    intro r hr
    have hrf := (mem_filter.mp hr).2
    have hres := (mem_filter.mp hr).1
    have hbox := (mem_filter.mp hres).1
    have hreq := (mem_filter.mp hres).2
    have hmem := mem_product.mp hbox
    have h2 := mem_product.mp hmem.2
    have hh := mem_Icc.mp h2.1
    have hk := mem_Icc.mp h2.2
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨hh, hk⟩, by simpa [hrf.1, hrf.2] using hreq⟩
  refine le_trans (card_le_card_of_injOn _ himg hinj) ?_
  exact fiber_le n (Mdiag n) u v hv

/-- 纤维权重和 ≤ (n/M) · Wmax。 -/
theorem weight_uvFiber_le (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (u v : ℕ) (hv : 1 ≤ v)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, |w r| ≤ softPow n (ε / 4)) :
    (∑ r ∈ uvFiber n u v, |w r|)
      ≤ ((n / Mdiag n : ℕ) : ℝ) * softPow n (ε / 4) := by
  classical
  refine le_trans (sum_le_card_nsmul _ _ _
      (fun r hr => (hw r (mem_filter.mp hr).1).trans (le_refl _))) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (mod_cast (uvFiber_card_le n u v hv))
    (by unfold softPow; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- 全共振权重和 ≤ n^{6/5+ε}（与 Gate2  同指数，交叉项装配引用）。 -/
theorem weight_total_junction (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 2 ≤ n)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, |w r| ≤ softPow n (ε / 4)) :
    (∑ r ∈ resonance n, |w r|)
      ≤ (n : ℝ) ^ (unsignedExp + ε) :=
  B12Gate2.unsigned_diag_bound n ε hε (Nat.le_trans (by norm_num) hn) w hw


/-! ## M3 — μ-正交：交叉项代数分解 + 对角收口 + 线性和靶 -/

/-- μ 的实值包装。 -/
def muR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

theorem abs_muR_le (d : ℕ) : |muR d| ≤ 1 :=
  abs_mu_le d

/-- μ² ≤ 1（实值；μ∈{0,±1}）。 -/
theorem sq_muR_le (d : ℕ) : muR d ^ 2 ≤ 1 := by
  have h := abs_muR_le d
  have h2 : muR d ^ 2 = |muR d| ^ 2 := (sq_abs (muR d)).symm
  rw [h2]
  have hle := abs_le.mp h
  nlinarith [sq_nonneg |muR d|]

/-- 线性和（μ 加权）。 -/
def muLinear (n : ℕ) (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) : ℝ :=
  ∑ r ∈ resonance n, muR (resonanceIndex r) * w r

/-- 对角和 Σ μ² w²。 -/
def muDiag (n : ℕ) (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) : ℝ :=
  ∑ r ∈ resonance n, muR (resonanceIndex r) ^ 2 * w r ^ 2

/-- **M3-① 代数分解（0 sorry）**：交叉 = (Σ μ w)² − Σ μ² w²。 -/
theorem mu_cross_eq_sq_sub (n : ℕ)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ) :
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        if r = r' then 0
        else (muR (resonanceIndex r) * muR (resonanceIndex r') * w r * w r'))
      = muLinear n w ^ 2 - muDiag n w := by
  classical
  let a : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ :=
    fun r => muR (resonanceIndex r) * w r
  have hc : ∀ r r' : ((ℕ × ℕ) × (ℕ × ℕ)),
      muR (resonanceIndex r) * muR (resonanceIndex r') * w r * w r' = a r * a r' := by
    intro r r'
    unfold a
    ring
  have ha : ∀ r : ((ℕ × ℕ) × (ℕ × ℕ)),
      muR (resonanceIndex r) ^ 2 * w r ^ 2 = a r ^ 2 := by
    intro r
    unfold a
    ring
  -- Step A: μμww → a r * a r'
  have hA : (∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        if r = r' then 0
        else (muR (resonanceIndex r) * muR (resonanceIndex r') * w r * w r'))
      = ∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        (if r = r' then 0 else a r * a r') :=
    sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by
      by_cases he : r = r'
      · simp [hc]
      · simp [hc, he]
  -- Step B: if → filter with r ≠ r'
  have hB : ∀ r ∈ resonance n,
      (∑ r' ∈ resonance n, (if r = r' then 0 else a r * a r'))
        = ∑ r' ∈ resonance n with r ≠ r', a r * a r' := by
    intro r hr
    have hpt : ∀ r' ∈ resonance n,
        (if r = r' then 0 else a r * a r')
          = (if r ≠ r' then a r * a r' else 0) := by
      intro r' _
      by_cases he : r = r'
      · simp [he]
      · have hne : r ≠ r' := he
        simp [hne]
    rw [sum_congr rfl hpt]
    rw [← Finset.sum_filter]
  -- RHS → (∑ a)² - ∑ a²
  have hR : muLinear n w ^ 2 - muDiag n w
      = (∑ r ∈ resonance n, a r) ^ 2 - ∑ r ∈ resonance n, a r ^ 2 := by
    simp only [muLinear, muDiag]
    have hsum1 : (∑ r ∈ resonance n, muR (resonanceIndex r) * w r)
        = ∑ r ∈ resonance n, a r := rfl
    have hsum2 : (∑ r ∈ resonance n, muR (resonanceIndex r) ^ 2 * w r ^ 2)
        = ∑ r ∈ resonance n, a r ^ 2 :=
      sum_congr rfl fun r _ => ha r
    rw [hsum1, hsum2]
  rw [hA, sum_congr rfl hB, hR]
  symm
  dsimp only [a]
  have h := m3_sum_sq_sub_sum_sq (resonance n)
    (fun r : (ℕ × ℕ) × (ℕ × ℕ) => muR (resonanceIndex r) * w r)
  refine Eq.trans h ?_
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  exact sum_congr rfl fun k _ => by
    by_cases h : i ≠ k <;> simp [h]

/-- **M3-② 对角收口（0 sorry）**：Σ μ² w² ≤ n^{6/5+ε}。 -/
theorem mu_diag_le (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, |w r| ≤ softPow n (ε / 4)) :
    muDiag n w ≤ (n : ℝ) ^ (unsignedExp + ε) := by
  classical
  unfold muDiag
  have hpoint : ∀ r ∈ resonance n,
      muR (resonanceIndex r) ^ 2 * w r ^ 2 ≤ softPow n (ε / 4) ^ 2 := by
    intro r hr
    have hmu : muR (resonanceIndex r) ^ 2 ≤ 1 := sq_muR_le _
    have hw2 : w r ^ 2 ≤ softPow n (ε / 4) ^ 2 := by
      have hs : 0 ≤ softPow n (ε / 4) := by
        unfold softPow; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have habs : |w r| ≤ |softPow n (ε / 4)| := by
        rw [abs_of_nonneg hs]; exact hw r hr
      have h1 : w r ^ 2 = |w r| ^ 2 := (sq_abs _).symm
      have h2 : softPow n (ε / 4) ^ 2 = |softPow n (ε / 4)| ^ 2 := (sq_abs _).symm
      rw [h1, h2]
      have hmul := mul_le_mul habs habs (abs_nonneg (w r))
        (abs_nonneg (softPow n (ε / 4)))
      rwa [← sq, ← sq] at hmul
    calc muR (resonanceIndex r) ^ 2 * w r ^ 2
        ≤ 1 * softPow n (ε / 4) ^ 2 :=
      mul_le_mul hmu hw2 (sq_nonneg _) (by norm_num)
      _ = softPow n (ε / 4) ^ 2 := by ring
  have hsum : (∑ r ∈ resonance n, muR (resonanceIndex r) ^ 2 * w r ^ 2)
      ≤ ∑ r ∈ resonance n, softPow n (ε / 4) ^ 2 :=
    sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul] at hsum
  have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnpos : (0:ℝ) < (n : ℝ) := by
    have h0 : (0:ℕ) < n := Nat.lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h0
  have hM := Mdiag_le n
  have hM2 : ((Mdiag n : ℝ) ^ 2) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hM 2
    have heq : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
    exact hp.trans (le_of_eq heq)
  have hdiv : ((n / Mdiag n : ℕ) : ℝ) ≤ (n : ℝ) :=
    mod_cast (Nat.div_le_self n (Mdiag n))
  have hcard : ((resonance n).card : ℝ) ≤ (n : ℝ) ^ unsignedExp := by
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
      _ = (n : ℝ) ^ unsignedExp := by unfold unsignedExp; ring
  have hw2eq : softPow n (ε / 4) ^ 2 = (n : ℝ) ^ (ε / 2) := by
    unfold softPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
  rw [hw2eq] at hsum
  refine le_trans hsum ?_
  calc ((resonance n).card * (n : ℝ) ^ (ε / 2))
      ≤ (n : ℝ) ^ unsignedExp * (n : ℝ) ^ (ε / 2) :=
    mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hn0 _)
    _ = (n : ℝ) ^ (unsignedExp + ε / 2) :=
      (rpow_add_eq (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hn)) _ _).symm
    _ ≤ (n : ℝ) ^ (unsignedExp + ε) := by
      refine rpow_mono hn ?_
      unfold unsignedExp; linarith

/-! ### ③ 反例登记（Bug 修复协议：先证假，再改陈述）

**全称 `∀w, |w|≤Wmax → (Σμw)² ≤ n^{6/5+ε}` 为假。**

反例构造（文档化推导）：
* 取 `w* r = softPow n (ε/4)`（常正，满足 `|w*| = Wmax`）
* 则 `muLinear n w* = Wmax · Σ_{r ∈ resonance n} μ(index r)`
* 若存在 n 使 `|Σ μ(index r)| ≥ n^{0.6 + ε/4}`（例如大量 index 方自由且 Ω 偶 → μ=1，
  或符号不消的稠密层），则
  `(Σμw*)² = Wmax² · (Σμ)² ≥ n^{ε/2} · n^{1.2 + ε/2} = n^{1.2 + ε} = n^{6/5+ε}`
  边界情形取严格不等即可击穿；更直接地，若 `Σμ ≥ 2·n^{0.6+ε/4}` 则**严格大于**界。
* 数值侧参照：无符号 # ~ n^{1.2} 意味着共振计数本身已达 n^{1.2} 量级，
  常正 w 下线性和无消相 ⇒ 平方 ~ n^{2.4} ≫ n^{1.2+ε}（与 3a 警报一致）。

**结论**：原 `mu_linear_sq_le` 全称**不成立**，已删除（不留墓碑 sorry）。
真开放靶待火花裁决 A/B/C/D 后重写（胜利条件：∃δ ≤ 0.08，6/5+δ < 3/2；
数值校准用 **RMS n^{0.60}**，**禁用点态 n^{-1.34} 对接二阶矩指数**——范畴错误，PHYS_GEO M3-C）。
-/

/-- 反例骨架：常正 w 达到 Wmax 时，线性和 = Wmax · Σμ。 -/
example (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, w r = softPow n (ε / 4)) :
    muLinear n w = softPow n (ε / 4) * ∑ r ∈ resonance n, muR (resonanceIndex r) := by
  unfold muLinear
  have hpt : ∀ r ∈ resonance n,
      muR (resonanceIndex r) * w r = softPow n (ε / 4) * muR (resonanceIndex r) := by
    intro r hr
    rw [hw r hr]
    ring
  rw [sum_congr rfl hpt]
  exact (Finset.mul_sum _ _ _).symm

/-- δ 预算（量词修正）：存在 δ ≤ 0.08 使 6/5+δ < 3/2（Kill 约束留预算）。 -/
theorem delta_budget :
    ∃ δ : ℝ, δ ≤ 0.08 ∧ unsignedExp + δ < killExp := by
  refine ⟨0.08, by norm_num, ?_⟩
  unfold unsignedExp killExp
  norm_num

/-- **③ 条件装配（0 sorry）**：给定 `|muLinear|² ≤ n^{6/5+ε}`，
交叉项 `= S² − D ≤ S² ≤ n^{6/5+ε}`（D ≥ 0）。 -/
theorem mu_cross_term_le_of_linear (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 1 ≤ n)
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ)
    (hw : ∀ r ∈ resonance n, |w r| ≤ softPow n (ε / 4))
    (hlin : muLinear n w ^ 2 ≤ (n : ℝ) ^ (unsignedExp + ε)) :
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        if r = r' then 0
        else (muR (resonanceIndex r) * muR (resonanceIndex r') * w r * w r'))
      ≤ (n : ℝ) ^ (unsignedExp + ε) := by
  rw [mu_cross_eq_sq_sub]
  have hdiag := mu_diag_le n ε hε hn w hw
  have hd0 : 0 ≤ muDiag n w := by
    unfold muDiag
    exact sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-! ### ④ 唯一真靶 — mu_linear_bound

终稿（双火花 2/2）：
* `∀ n ≥ n₀, |muLinear n w★_n| ≤ n^{3/5 + δ/2}`
* w★ 写死不参数化；**δ ≤ 0.08**；校准 RMS n^{0.60}
* 梯子：④a 无权 |Σμ| → ④b 因子化 → ④c w★；冻结前反例扫描
-/

/-- w★：long-atom 纤维真实权重（**写死**，装配冻结点）。
体 = log-weight 包络（cornerLog 同阶）；装配对齐 WLeft/WRight 后原地替换体。 -/
noncomputable def wStar (n : ℕ) (r : ((ℕ × ℕ) × (ℕ × ℕ))) : ℝ :=
  (Real.log ((n : ℝ) + 2)) ^ 2

/-- **④ mu_linear_bound — 唯一真靶（显式 sorry）**。 -/
theorem mu_linear_bound (n : ℕ) (δ : ℝ) (hδ : δ ≤ 0.08)
    (hn0 : (1024 : ℕ) ≤ n)
    (hw : ∀ r ∈ resonance n, |wStar n r| ≤ softPow n (δ / 4)) :
    |muLinear n (wStar n)| ≤ (n : ℝ) ^ ((3 : ℝ) / 5 + δ / 2) := by
  sorry

/-- ④ → ③ 装配（0 sorry，条件在 hlin/hw）：`|S| ≤ n^{3/5+δ/2}` ⇒ 交叉 ≤ `n^{6/5+δ}`。 -/
theorem mu_cross_term_le_of_wStar (n : ℕ) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 0.08)
    (hn0 : (1024 : ℕ) ≤ n)
    (hw : ∀ r ∈ resonance n, |wStar n r| ≤ softPow n (δ / 4))
    (hlin : |muLinear n (wStar n)| ≤ (n : ℝ) ^ ((3 : ℝ) / 5 + δ / 2)) :
    (∑ r ∈ resonance n, ∑ r' ∈ resonance n,
        if r = r' then 0
        else (muR (resonanceIndex r) * muR (resonanceIndex r') *
              wStar n r * wStar n r'))
      ≤ (n : ℝ) ^ (unsignedExp + δ) := by
  have hs : muLinear n (wStar n) ^ 2 ≤ (n : ℝ) ^ (unsignedExp + δ) := by
    have h1 : muLinear n (wStar n) ^ 2 = |muLinear n (wStar n)| ^ 2 := (sq_abs _).symm
    rw [h1]
    have h2 : |muLinear n (wStar n)| ≤ (n : ℝ) ^ ((3 : ℝ) / 5 + δ / 2) := hlin
    have h3 : |muLinear n (wStar n)| ^ 2
        ≤ ((n : ℝ) ^ ((3 : ℝ) / 5 + δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg (muLinear n (wStar n))) h2 2
    have h4 : ((n : ℝ) ^ ((3 : ℝ) / 5 + δ / 2)) ^ 2
        = (n : ℝ) ^ (unsignedExp + δ) := by
      unfold unsignedExp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      ring_nf
    rw [h4] at h3
    exact h3
  exact mu_cross_term_le_of_linear n δ hδ0
    (Nat.le_trans (by norm_num) hn0) (wStar n) hw hs

end B12MuCross
