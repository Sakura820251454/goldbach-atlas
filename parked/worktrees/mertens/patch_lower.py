#!/usr/bin/env python3
"""Replace lower_12_14 block in MertensTailJs32.lean."""
from pathlib import Path

p = Path(r"D:\AIproject\goldbach\goldbach-work\lean\Conjectures\Goldbach\MertensTailJs32.lean")
t = p.read_text(encoding="utf-8")

start = t.find("/-- ψ lower on the open band")
if start < 0:
    start = t.find("lemma psi_sub_le_094_high")
if start < 0:
    start = t.find("lemma lower_12_14")
end = t.find("end MertensTail12")
print("start", start, "end", end)
if start < 0 or end < 0:
    raise SystemExit("markers not found")

new_block = r"""lemma psi_sub_le_094_high (n : Nat) (hlo : (10 : Real) ^ (12 : Nat) < n)
    (hhi : (n : Real) <= (10 : Real) ^ (14 : Nat)) :
    (n : Real) - Chebyshev.psi n <= 0.94 * Real.sqrt n := by
  sorry

lemma remainder_nonpos_of_094 {n : Nat} (hn : (10 : Real) ^ (12 : Nat) <= n)
    (hpsi : (n : Real) - Chebyshev.psi n <= 0.94 * Real.sqrt (n : Real)) :
    MertensConditionalCompletion.remainder n <= 0 := by
  sorry

lemma lower_12_14_int {n : Nat} (hlo : (10 : Real) ^ (12 : Nat) < n)
    (hhi : (n : Real) <= (10 : Real) ^ (14 : Nat)) :
    MertensLowerTransferCheck.mainTerm n <=
      MertensLowerTransferCheck.intSum n := by
  sorry

lemma lower_12_14 (x : Real) (hlo : (10 : Real) ^ (12 : Nat) < x)
    (hhi : x <= (10 : Real) ^ (14 : Nat)) :
    Real.log (Real.log x) + MertensLowerTransfer.M -
      (2.964e-6 : Real) / Real.log x <=
      MertensLowerTransfer.strictSum x := by
  sorry

"""
# Note: Lean uses Unicode ℝ ℕ ≤ etc. Fix the block to proper Lean syntax.
new_block = """lemma psi_sub_le_094_high (n : ℕ) (hlo : (10 : ℝ) ^ (12 : ℕ) < n)
    (hhi : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ)) :
    (n : ℝ) - Chebyshev.psi n ≤ 0.94 * Real.sqrt n := by
  sorry

lemma remainder_nonpos_of_094 {n : ℕ} (hn : (10 : ℝ) ^ (12 : ℕ) ≤ n)
    (hpsi : (n : ℝ) - Chebyshev.psi n ≤ 0.94 * Real.sqrt (n : ℝ)) :
    MertensConditionalCompletion.remainder n ≤ 0 := by
  sorry

lemma lower_12_14_int {n : ℕ} (hlo : (10 : ℝ) ^ (12 : ℕ) < n)
    (hhi : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ)) :
    MertensLowerTransferCheck.mainTerm n ≤
      MertensLowerTransferCheck.intSum n := by
  sorry

lemma lower_12_14 (x : ℝ) (hlo : (10 : ℝ) ^ (12 : ℕ) < x)
    (hhi : x ≤ (10 : ℝ) ^ (14 : ℕ)) :
    Real.log (Real.log x) + MertensLowerTransfer.M -
      (2.964e-6 : ℝ) / Real.log x ≤
      MertensLowerTransfer.strictSum x := by
  sorry

"""

t2 = t[:start] + new_block + t[end:]
p.write_text(t2, encoding="utf-8")
print("bytes", p.stat().st_size, "lines", t2.count("\n") + 1)
print("sorry", t2.count("sorry"))
for i, line in enumerate(t2.splitlines(), 1):
    if "sorry" in line:
        print(f"L{i}: {line.strip()[:120]}")
