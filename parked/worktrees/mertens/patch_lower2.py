#!/usr/bin/env python3
"""Install lower_12_14_int + real transfer; keep remainder_nonpos proof."""
from pathlib import Path

p = Path(r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\MertensTailJs32.lean")
t = p.read_text(encoding="utf-8")

# Keep everything up to (but not including) the old lower_12_14 doc/lemma
marker = "/-- Lower bound on `(10^12, 10^14]` via 0.94ψ"
idx = t.find(marker)
if idx < 0:
    idx = t.find("lemma lower_12_14")
if idx < 0:
    raise SystemExit("lower_12_14 not found")
end = t.find("end MertensTail12")
if end < 0:
    raise SystemExit("end not found")

new = r"""lemma lower_12_14_int {n : ℕ} (hlo : (10 : ℝ) ^ (12 : ℕ) < n)
    (hhi : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ)) :
    MertensLowerTransferCheck.mainTerm n ≤
      MertensLowerTransferCheck.intSum n := by
  have hpsi := psi_sub_le_094_high n hlo hhi
  have hge : (10 : ℝ) ^ (12 : ℕ) ≤ n := le_of_lt hlo
  have hrem := remainder_nonpos_of_094 hge hpsi
  have hsigned : MertensConditionalCompletion.SignedEstimate n :=
    MertensSmoothedMid.closed_signed_estimate riemannHypothesis (by
      exact_mod_cast (by norm_num : (10 : ℕ) ^ 9 ≤ (10 : ℕ) ^ 12))
  obtain ⟨link, hlim, hbound⟩ := hsigned
  have hDom : ∀ᶠ b in Filter.atTop,
      link b ≤ MertensLowerTransferCheck.intSum n -
        MertensLowerTransferCheck.mainTerm n := by
    filter_upwards [hbound] with b hb
    exact hb.trans (add_le_of_nonpos_right hrem)
  exact sub_nonneg.mp (le_of_tendsto hlim hDom)

lemma lower_12_14 (x : ℝ) (hlo : (10 : ℝ) ^ (12 : ℕ) < x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    MertensLowerTransferCheck.mainTerm x ≤
      MertensLowerTransfer.strictSum x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  set n : ℕ := Nat.ceil x with hn
  have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
  have hnlo : (10 : ℝ) ^ (12 : ℕ) < n := by
    have h10 : (10 : ℝ) ^ (12 : ℕ) < x := hlo
    -- x ≤ ceil x = n, and x > 10^12 ⇒ n ≥ ceil(10^12+ε) ≥ 10^12+1 > 10^12
    have h10' : (10 : ℝ) ^ (12 : ℕ) < (n : ℝ) := lt_of_lt_of_le h10 hxn
    exact_mod_cast h10'
  have hnhi : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := by
    have h := Nat.ceil_le.mpr (by exact_mod_cast hhi)
    exact_mod_cast h
  have hint := lower_12_14_int hnlo hnhi
  have hmono := MertensLowerTransferCheck.mainTerm_mono hx1 hxn
  have hss : MertensLowerTransfer.strictSum x =
      MertensLowerTransferCheck.intSum n := by
    unfold MertensLowerTransfer.strictSum MertensLowerTransferCheck.intSum
    rw [hn]
  rw [hss]
  exact le_trans hmono hint

"""

t2 = t[:idx] + new + t[end:]
p.write_text(t2, encoding="utf-8")
print("bytes", p.stat().st_size, "lines", t2.count("\n") + 1)
print("sorry", t2.count("sorry"))
for i, line in enumerate(t2.splitlines(), 1):
    if "sorry" in line:
        print(f"L{i}: {line.strip()[:120]}")

# main 定理里 lower 分支现在期望 mainTerm 形式还是 log 形式？
# main 的 goal 是 log log + M0 - ... ≤ sum
# lower_12_14 现在是 mainTerm x ≤ strictSum x
# 需要在 main 里做转换
main_i = t2.find("theorem Conjectures.Goldbach.MertensTailJs32")
print("==== MAIN lower branch ====")
print(t2[main_i:main_i + 1200])
