# -*- coding: utf-8 -*-
"""Clean reflect_involution proof in B12HfibVaughan."""
from pathlib import Path

p = Path(r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\B12HfibVaughan.lean")
t = p.read_text(encoding="utf-8")

# Remove junk if present
junk = """theorem off_eq_two_reflect_add_nc (n : ℕ)
    (Nreflect Nreflect nc : ℕ) (hnc : fiberOffDiag n
      = (2 : ℝ) * Nreflect - (nc : ℝ)) :
    True := trivial

"""
if junk in t:
    t = t.replace(junk, "", 1)

# Find and replace from idx_diff or reflect_involution through layer comment
start = t.find("/-- 二次指标差公式")
if start < 0:
    start = t.find("theorem idx_diff_eq")
    if start >= 0:
        start = t.rfind("/--", 0, start)
if start < 0:
    start = t.find("theorem reflect_involution")
    if start >= 0:
        start = t.rfind("/--", 0, start)

end = t.find("/-- **Ω≤4 层恒等")
if end < 0:
    end = t.find("theorem layer_identity_omega4")
    if end >= 0:
        end = t.rfind("/--", 0, end)

if start < 0 or end < 0:
    raise SystemExit(f"markers {start} {end}")

new = r'''/-- **碰撞对合（数值结构 1(a)）**：
同纤维、不同 h、同指标 ⇒ `u ∣ n` 且 `h₁ + h₂ = n / u`。 -/
theorem reflect_involution {n u v h₁ h₂ : ℕ}
    (hn : 1 ≤ n) (hv : 0 < v)
    (hdiv1 : v ∣ n - u * h₁) (hdiv2 : v ∣ n - u * h₂)
    (hne : h₁ ≠ h₂)
    (hsame : u * v + h₁ * ((n - u * h₁) / v)
        = u * v + h₂ * ((n - u * h₂) / v)) :
    u ∣ n ∧ h₁ + h₂ = n / u := by
  have hd1 : (n - u * h₁) / v * v = n - u * h₁ := Nat.div_mul_cancel hdiv1
  have hd2 : (n - u * h₂) / v * v = n - u * h₂ := Nat.div_mul_cancel hdiv2
  have hmul : h₁ * ((n - u * h₁) / v) = h₂ * ((n - u * h₂) / v) := by
    linarith
  -- Cross-multiply by v: h₁(n−u h₁) = h₂(n−u h₂)
  have hc : h₁ * (n - u * h₁) = h₂ * (n - u * h₂) := by
    calc h₁ * (n - u * h₁)
        = h₁ * (((n - u * h₁) / v) * v) := by rw [hd1]
      _ = (h₁ * ((n - u * h₁) / v)) * v := by ring
      _ = (h₂ * ((n - u * h₂) / v)) * v := by rw [hmul]
      _ = h₂ * (((n - u * h₂) / v) * v) := by ring
      _ = h₂ * (n - u * h₂) := by rw [hd2]
  -- In ℤ: n(h₁−h₂) = u(h₁−h₂)(h₁+h₂)
  have hz : (n : ℤ) * ((h₁ : ℤ) - h₂)
      = (u : ℤ) * ((h₁ : ℤ) - h₂) * ((h₁ : ℤ) + h₂) := by
    have hcI : (h₁ : ℤ) * (n - u * h₁) = (h₂ : ℤ) * (n - u * h₂) := by
      exact_mod_cast hc
    -- expand both sides in ℤ
    have h1 : (h₁ : ℤ) * (n - u * h₁)
        = (h₁ : ℤ) * n - (u : ℤ) * (h₁ : ℤ) ^ 2 := by ring
    have h2 : (h₂ : ℤ) * (n - u * h₂)
        = (h₂ : ℤ) * n - (u : ℤ) * (h₂ : ℤ) ^ 2 := by ring
    rw [h1, h2] at hcI
    have h3 : (n : ℤ) * (h₁ - h₂)
        = (u : ℤ) * (h₁ ^ 2 - h₂ ^ 2) := by
      have h4 : (h₁ : ℤ) * n - (u : ℤ) * h₁ ^ 2
          - ((h₂ : ℤ) * n - (u : ℤ) * h₂ ^ 2) = 0 := by linarith
      have h5 : (h₁ : ℤ) * n - (h₂ : ℤ) * n
          - ((u : ℤ) * h₁ ^ 2 - (u : ℤ) * h₂ ^ 2) = 0 := by linarith
      have h6 : (n : ℤ) * (h₁ - h₂) = (h₁ : ℤ) * n - (h₂ : ℤ) * n := by ring
      have h7 : (u : ℤ) * (h₁ ^ 2 - h₂ ^ 2)
          = (u : ℤ) * h₁ ^ 2 - (u : ℤ) * h₂ ^ 2 := by ring
      linarith [h5, h6, h7]
    have h8 : (u : ℤ) * (h₁ ^ 2 - h₂ ^ 2)
        = (u : ℤ) * ((h₁ : ℤ) - h₂) * ((h₁ : ℤ) + h₂) := by ring
    linarith [h3, h8]
  -- Since h₁ ≠ h₂, (h₁−h₂) ≠ 0 in ℤ, cancel to get n = u(h₁+h₂)
  have hneI : ((h₁ : ℤ) - h₂) ≠ 0 := by
    intro h0
    apply hne
    exact_mod_cast (by linarith : (h₁ : ℤ) = h₂)
  have hn_eq : (n : ℤ) = (u : ℤ) * ((h₁ : ℤ) + h₂) :=
    eq_of_mul_eq_mul_left hneI (by linarith [hz])
  -- Transfer: n = u * (h₁ + h₂) in ℕ
  have hn_nat : n = u * (h₁ + h₂) := by
    exact_mod_cast hn_eq
  have hu0 : 0 < u := by
    by_contra hz
    have hu0' : u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hz)
    rw [hu0'] at hsame hn_nat
    -- u=0 ⇒ hsame: h1*(n/v)=h2*(n/v); n≥1,v≥1 ⇒ n/v≥1 ⇒ h1=h2
    have hvle : 0 < n / v := Nat.div_pos (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hn)
      (Nat.pos_of_lt hv)
    have hmul0 : h₁ * (n / v) = h₂ * (n / v) := by
      simpa [hu0'] using hsame
    have heq : h₁ = h₂ := Nat.eq_of_mul_eq_mul_left hvle hmul0
    exact hne heq
  refine ⟨⟨h₁ + h₂, hn_nat.symm⟩, ?_⟩
  have : n / u = h₁ + h₂ := by
    rw [hn_nat, Nat.mul_div_cancel_left _ (Nat.pos_of_lt hu0)]
  exact this.symm

'''

text = t[:start] + new + t[end:]
p.write_text(text, encoding="utf-8")
print("wrote reflect proof, chars", len(text))
