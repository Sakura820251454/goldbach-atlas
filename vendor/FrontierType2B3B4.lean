import Mathlib

/-!
The B3 × B4 cross integral is split at the exponent 55/96. Below the split,
the fourth dyadic sieve case costs at most the square root of n times the
product of the dyadic length and the B4 step cap. This is at most n^(63/64).
Above the split, the complementary factor gives geometric progressions of
step at most n^(47/96), which permits the common-peak estimate for two
independent upper bands. Combining the signed integrals gives o(n).

For the lower part of the third Vaughan band, this proof extends the B1 × B4
argument by xuanyou-li (Goldbach PR #2489, revision
653f53ba55eea5e3ce3bd067ece0d7e30e37cba2, Apache-2.0). The sources and
licenses of the geometric and sieve arguments are recorded below.
-/

/-!
The high band has an expansion in short-step geometric sums.
Away from their rational centres, a weighted square-mean estimate controls the integral.
Near the centres, the Ramanujan-sum expansion reduces the smoothed integral to
primitive Dirichlet characters. The character large sieve on dyadic conductor
intervals gives the needed saving after summing the denominator weights.
-/
section

/- Adapted from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0).
The geometric estimates there adapt openai/math, revision
3344da59991ed94f9ba711217b29c1d760badfa6, module GeometricCharacterBound
(Apache-2.0). These selected estimates use a common grid-neighbourhood radius. -/

namespace DyadicMixedB4Geometric
open Finset MeasureTheory
noncomputable section
def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def wave (u l r : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ Ioc l r, phase ((u*h:ℕ)*t)
/-- Geometric cancellation on the complex unit circle. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]


/-- The chord distance for a phase of period one. -/
theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Geometric cancellation expressed directly in terms of the phase sine. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp
@[simp] theorem norm_phase' (x : ℝ) : ‖phase x‖=1 := by simp [phase, Complex.norm_exp]

theorem wave_cap (u l r : ℕ) (x : ℝ) : ‖wave u l r x‖ ≤ r := by
  unfold wave
  calc
    _ ≤ ∑ h∈Ioc l r,‖phase ((u*h:ℕ)*x)‖ := norm_sum_le _ _
    _ ≤ (r:ℝ) := by simp

theorem wave_sin (u l r : ℕ) (x : ℝ) (hs : Real.sin (Real.pi*(u*x))≠0) :
    ‖wave u l r x‖ ≤ 1/|Real.sin (Real.pi*(u*x))| := by
  let z := Complex.exp (Complex.I*((2*Real.pi*((u:ℝ)*x):ℝ):ℂ))
  have hz : ‖z‖=1 := Complex.norm_exp_I_mul_ofReal _
  have heq : wave u l r x = z^(l+1)*∑ j∈range (r-l),z^j := by
    have hs' : Ioc l r = Ico (l+1) (r+1) := by ext h; simp only [mem_Ioc,mem_Ico]; omega
    rw [wave,hs',sum_Ico_eq_sum_range,Nat.add_sub_add_right,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← pow_add]
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  rw [heq,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact norm_geometric_phase_sum_le hs _
def centers (u v : ℕ) := range (u+1) ×ˢ range (v+1)
def delta (U V : ℕ) (z : ℕ×ℕ) : ℤ := (z.1:ℤ)*V-(z.2:ℤ)*U

private theorem sameMod {U V i j a b : ℕ} (hc : U.Coprime V)
    (h : delta U V (i,j)=delta U V (a,b)) : i ≡ a [MOD U] := by
  apply Nat.ModEq.cancel_right_of_coprime hc
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(b:ℤ)-j,?_⟩
  unfold delta at h;push_cast;dsimp at h;linarith

private theorem codeInj {U V : ℕ} (hU : 0<U) (hc : U.Coprime V) :
    Function.Injective (fun z : ℕ×ℕ => ((decide (0≤delta U V z), (delta U V z).natAbs),z.1/U)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ he
  have hs := congrArg (fun z: (Bool×ℕ)×ℕ => z.1.1) he
  have hm := congrArg (fun z: (Bool×ℕ)×ℕ => z.1.2) he
  have hd := congrArg (fun z: (Bool×ℕ)×ℕ => z.2) he
  change decide (0≤delta U V (i,j))=decide (0≤delta U V (a,b)) at hs
  change (delta U V (i,j)).natAbs=(delta U V (a,b)).natAbs at hm
  change i/U=a/U at hd
  have hD : delta U V (i,j)=delta U V (a,b) := by
    have hsign : 0≤delta U V (i,j) ↔ 0≤delta U V (a,b) := by simpa using hs
    omega
  have hmod := sameMod hc hD
  change i % U = a % U at hmod
  have hie : i=a := by
    have h1 := Nat.mod_add_div i U
    have h2 := Nat.mod_add_div a U
    rw [hd,hmod] at h1;omega
  subst a
  simp only [delta,sub_right_inj] at hD
  have he' : (j:ℤ)=(b:ℤ) := mul_right_cancel₀ (by exact_mod_cast hU.ne') hD
  simp [show j=b by exact_mod_cast he']

theorem latticeSum (g U V : ℕ) (hg : 0<g) (hU : 0<U) (hV : 0<V) (hc : U.Coprime V)
    (f : ℕ→ℝ) (hf : ∀a,0≤f a) :
    (∑ z ∈ centers (g*U) (g*V), f (delta U V z).natAbs) ≤
      2*((g:ℝ)+1)*∑ a ∈ range (g*U*V+1), f a := by
  let code := fun z : ℕ×ℕ => ((decide (0≤delta U V z),(delta U V z).natAbs),z.1/U)
  let T := (univ (α:=Bool) ×ˢ range (g*U*V+1)) ×ˢ range (g+1)
  calc
    _ ≤ ∑ a ∈ T,f a.1.2 := by
      apply Finset.sum_le_sum_of_injOn code (codeInj hU hc).injOn
      · intro a ha
        obtain ⟨⟨i,j⟩,hz,rfl⟩ := mem_image.mp ha
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        have hi' : i≤g*U := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj' : j≤g*V := Nat.le_of_lt_succ (mem_range.mp hj)
        have h1 : (i:ℤ)*V≤(g:ℤ)*U*V := by exact_mod_cast Nat.mul_le_mul_right V hi'
        have h2 : (j:ℤ)*U≤(g:ℤ)*U*V := by
          simpa [mul_comm,mul_assoc,mul_left_comm] using (show (j:ℤ)*U≤(g:ℤ)*V*U by exact_mod_cast Nat.mul_le_mul_right U hj')
        have hf1 : 0≤(i:ℤ)*V := by positivity
        have hf2 : 0≤(j:ℤ)*U := by positivity
        have hL : (delta U V (i,j)).natAbs≤g*U*V := by
          unfold delta;dsimp;zify;push_cast;apply abs_le.mpr;constructor <;> omega
        have hG : i/U≤g := (Nat.div_le_div_right hi').trans_eq (Nat.mul_div_cancel _ hU)
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hL)⟩,mem_range.mpr (Nat.lt_succ_of_le hG)⟩
      · intro _ _;exact le_rfl
      · intro a _ _;exact hf _
    _ = _ := by
      simp [T,sum_product,sum_mul,mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem commonCenter (u v i j : ℕ) (hu : 0<u) (hv : 0<v) (hi : i≤u)
    (h : (i:ℝ)/u=(j:ℝ)/v) : ∃ k≤u.gcd v, (i:ℝ)/u=(k:ℝ)/(u.gcd v) := by
  let g := u.gcd v
  let U := u/g
  let V := v/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g*U=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hgv : g*V=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hU : 0<U := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hc : U.Coprime V := Nat.coprime_div_gcd_div_gcd hg
  have h' := (div_eq_div_iff (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')).mp h
  have hnat : i*v=j*u := by exact_mod_cast h'
  rw [←hgu,←hgv] at hnat
  have hev : i*V=j*U := Nat.eq_of_mul_eq_mul_left hg (by simpa [mul_comm,mul_assoc,mul_left_comm] using hnat)
  have hdiv : U ∣ i := hc.dvd_of_dvd_mul_right (hev ▸ dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hdiv
  have hle : U*k ≤ U*g := by rw [←hk,Nat.mul_comm U g,hgu]; exact hi
  have hkg : k≤g := Nat.le_of_mul_le_mul_left hle hU
  refine ⟨k,hkg,?_⟩
  change (i:ℝ)/u=(k:ℝ)/g
  rw [←hgu,hk];push_cast;field_simp
def sep (u v : ℕ) (z : ℕ×ℕ) : ℝ := |(z.1:ℝ)/u-(z.2:ℝ)/v|

private theorem sep_reduced (g U V : ℕ) (hg : 0<g) (hU : 0<U) (hV : 0<V) (z : ℕ×ℕ) :
    sep (g*U) (g*V) z=((delta U V z).natAbs:ℝ)/(g*U*V) := by
  have hdelta : ((delta U V z).natAbs:ℝ) = |(z.1:ℝ)*V-z.2*U| := by
    calc
      _ = |((delta U V z:ℤ):ℝ)| := by simp only [Nat.cast_natAbs,Int.cast_abs]
      _ = _ := by simp [delta]
  rw [hdelta,←abs_of_pos (show (0:ℝ)<g*U*V by positivity),←abs_div]
  unfold sep
  congr 1;push_cast;field_simp

private theorem inverse_sum (m : ℕ) : (∑ j ∈ range (m+1),(j:ℝ)⁻¹) ≤ 1+Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have he : range (m+1)=insert 0 (Icc 1 m) := by ext j;simp;omega
  simpa [he] using h

theorem spacingSum (n u v : ℕ) (hu : 0<u) (hv : 0<v) (hun : u≤n) (hvn : v≤n) :
    (∑ z ∈ centers u v, (sep u v z)⁻¹) ≤ 8*((u:ℝ)*v)*(1+Real.log ((n:ℝ)+2)) := by
  let g := u.gcd v
  let U := u/g
  let V := v/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g*U=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hgv : g*V=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hU : 0<U := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hV : 0<V := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  have hc : U.Coprime V := Nat.coprime_div_gcd_div_gcd hg
  have hL := latticeSum g U V hg hU hV hc (fun m => (m:ℝ)⁻¹) (fun m => by positivity)
  let N := g*U*V
  have hN : 0<N := by dsimp [N];positivity
  have hNn : N≤n*n := by
    dsimp [N];rw [hgu];exact Nat.mul_le_mul hun ((Nat.div_le_self ..).trans hvn)
  have hlog : 1+Real.log (N:ℝ) ≤ 2*(1+Real.log ((n:ℝ)+2)) := by
    have he : (N:ℝ) ≤ ((n:ℝ)+2)^2 := by
      calc _ ≤ (n:ℝ)*n := by exact_mod_cast hNn
           _ ≤ _ := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have h := Real.log_le_log (by exact_mod_cast hN) he
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hgr : (1:ℝ)≤g := by exact_mod_cast hg
  have hlogpos : 0≤1+Real.log ((n:ℝ)+2) := by linarith [Real.log_nonneg (show 1≤(n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])]
  have hmul := (inverse_sum N).trans hlog
  rw [←hgu,←hgv]
  simp_rw [sep_reduced g U V hg hU hV, inv_div,div_eq_mul_inv,←Finset.mul_sum]
  push_cast
  have hcore := (hL.trans (mul_le_mul_of_nonneg_left hmul (by positivity)))
  calc
    _ ≤ ((g:ℝ)*U*V)*(2*((g:ℝ)+1)*(2*(1+Real.log ((n:ℝ)+2)))) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_right hgr (show 0≤(g:ℝ)*U*V*(1+Real.log ((n:ℝ)+2)) by positivity)
      nlinarith only [hx]

theorem coincidentCount (u v : ℕ) (hu : 0<u) (hv : 0<v) :
    (∑ z ∈ centers u v, if sep u v z=0 then (1:ℝ) else 0) ≤ 4*(u.gcd v:ℝ) := by
  let g := u.gcd v
  let U := u/g
  let V := v/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g*U=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hgv : g*V=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hU : 0<U := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) hg
  have hV : 0<V := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_right u v)) hg
  have hc : U.Coprime V := Nat.coprime_div_gcd_div_gcd hg
  have h := latticeSum g U V hg hU hV hc (fun m => if m=0 then (1:ℝ) else 0) (fun m => by split_ifs <;> norm_num)
  change _≤4*(g:ℝ)
  conv_lhs => rw [←hgu,←hgv]
  simp_rw [sep_reduced g U V hg hU hV]
  have hgr : (1:ℝ)≤g := by exact_mod_cast hg
  simp [show (g:ℝ)*U*V≠0 by positivity] at h ⊢
  linarith

def smoothKernel (a c t : ℝ) := 1/(a+|t-c|)
theorem cont_smoothKernel {a c : ℝ} (ha : 0<a) : Continuous (smoothKernel a c) := by
  unfold smoothKernel; fun_prop (disch := intro t; positivity)
theorem nonneg_smoothKernel {a c t : ℝ} (ha : 0≤a) : 0 ≤ smoothKernel a c t := by
  unfold smoothKernel;positivity

private theorem shift_center (f : ℝ→ℝ) (hc : Continuous f) (hf : ∀t,0≤f t)
    (hev : ∀t,f (-t)=f t) (c : ℝ) (hc0 : 0≤c) (hc1 : c≤1) :
    (∫ t in (0:ℝ)..1, f (t-c)) ≤ 2 * ∫ t in (0:ℝ)..1, f t := by
  have hh := intervalIntegral.integral_comp_neg f (a:=0) (b:=1)
  simp only [hev,neg_zero] at hh
  rw [intervalIntegral.integral_comp_sub_right]
  calc
    _ ≤ ∫ t in (-1:ℝ)..1, f t := by
      apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall hf) (hc.intervalIntegrable _ _)
    _ = _ := by
      rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),←hh]
      ring

theorem integral_smoothKernel {a c : ℝ} (ha : 0<a) (hc0 : 0≤c) (hc1 : c≤1) :
    (∫ t in (0:ℝ)..1,smoothKernel a c t) ≤ 2*Real.log ((1+a)/a) := by
  let f := fun x:ℝ => 1/(a+|x|)
  have hcont : Continuous f := by dsimp [f];fun_prop (disch := intro t; positivity)
  have h := shift_center f hcont (fun t => by dsimp [f];positivity) (fun t => by simp [f]) c hc0 hc1
  have hid : (∫ t in (0:ℝ)..1,f t) = Real.log ((1+a)/a) := by
    calc
      _ = ∫ t in (0:ℝ)..1, 1/(t+a) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp [f,abs_of_nonneg ht.1,add_comm]
      _ = ∫ t in a..1+a, 1/t := by simpa using intervalIntegral.integral_comp_add_right (fun x:ℝ=>1/x) a (a:=0) (b:=1)
      _ = _ := integral_one_div_of_pos ha (by positivity)
  rwa [hid] at h

theorem integral_smoothKernel_sq {a c : ℝ} (ha : 0<a) (hc0 : 0≤c) (hc1 : c≤1) :
    (∫ t in (0:ℝ)..1,(smoothKernel a c t)^2) ≤ 2/a := by
  let f := fun x:ℝ => (1/(a+|x|))^2
  have hcont : Continuous f := by dsimp [f];fun_prop (disch := intro t; positivity)
  have h := shift_center f hcont (fun t => sq_nonneg _) (fun t => by simp [f]) c hc0 hc1
  have he : (∫ t in (0:ℝ)..1,f t) ≤ 1/a := by
    calc
      _ = ∫ t in (0:ℝ)..1, (t+a)^(-2:ℤ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp [f,abs_of_nonneg ht.1,add_comm,one_div,zpow_neg,pow_two]
      _ = ∫ t in a..1+a,t^(-2:ℤ) := by simpa using intervalIntegral.integral_comp_add_right (fun x:ℝ=>x^(-2:ℤ)) a (a:=0) (b:=1)
      _ ≤ _ := by
        rw [integral_zpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt ha (by positivity)⟩)]
        norm_num
        have hh : 0≤(1+a)⁻¹ := by positivity
        linarith
  change _≤2*(∫ t in (0:ℝ)..1, f t) at h
  exact h.trans (by rw [div_eq_mul_one_div 2 a]; linarith)

theorem distinct_kernel {a x y t : ℝ} (ha : 0<a) (hxy : x≠y) :
    smoothKernel a x t*smoothKernel a y t ≤
      (smoothKernel a x t+smoothKernel a y t)/|x-y| := by
  have hx : 0<a+|t-x| := by positivity
  have hy : 0<a+|t-y| := by positivity
  have h := abs_sub_le x t y
  rw [abs_sub_comm x t] at h
  unfold smoothKernel
  apply (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr
  field_simp
  linarith

theorem nearestCenter (u : ℕ) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    ∃ i ∈ range (u+1), |(u:ℝ)*t-i|≤1/2 := by
  let i := ⌊(u:ℝ)*t+1/2⌋₊
  have hlow : (i:ℝ) ≤ (u:ℝ)*t+1/2 := Nat.floor_le (by positivity)
  have hhigh : (u:ℝ)*t+1/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : (u:ℝ)*t≤u := by simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg u)
  have hi : (i:ℝ)<(u:ℝ)+1 := by linarith
  refine ⟨i,mem_range.mpr (by exact_mod_cast hi),abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem waveBound {n u l r i : ℕ} {t : ℝ} (hu : 0<u) (hr : r≤n/u)
    (hi : |(u:ℝ)*t-i|≤1/2) :
    ‖wave u l r t‖ ≤ (2/(u:ℝ))*smoothKernel (1/((n:ℝ)+1)) ((i:ℝ)/u) t := by
  have hur : (0:ℝ)<u := by exact_mod_cast hu
  let a : ℝ := 1/((n:ℝ)+1)
  let c : ℝ := (i:ℝ)/u
  le