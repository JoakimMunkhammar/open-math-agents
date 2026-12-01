import Mathlib

/-!
# A sharp rank window for the corrected BSD tail witness

These lemmas use the strict conductor bound and the first nonzero real tail
moment reported by @minimumnz in lefttosolve2/open-math-agents#121256,
comment 7277199128. The corrected hypothesis there is due to @manolosake.
Here the bound, sign and nonzero moment are explicit premises.

The analytic input is pinned at minimumnz/open-math-agents commit
f158229c2aefe735236133ee40079d189fcb62d5, in
`research/bsd/integer-scores/BSDRepairedTailWindow.lean`.
-/

namespace BSDSharpParity

/-- At fixed root number, the first degree outside the rank window is r+2. -/
theorem firstMomentDegree_le {C r k : ℕ}
    (hbound : 2 ^ k < 6 * C ^ 2)
    (hconductor : 6 * C ^ 2 ≤ 2 ^ (r + 2))
    (hparity : (-1 : ℂ) ^ k = (-1 : ℂ) ^ r) : k ≤ r := by
  have hlt : k < r + 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hbound.trans_le hconductor)
  by_contra! h
  have he : k = r + 1 := by omega
  rw [he, pow_succ] at hparity
  have hn : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hn (by linear_combination -(1 / 2 : ℂ) * hparity)

/-- Once the threshold fails, the first excluded degree is numerically admissible. -/
theorem firstExcludedDegree {C r : ℕ} (h : ¬ 6 * C ^ 2 ≤ 2 ^ (r + 2)) :
    2 ^ (r + 2) < 6 * C ^ 2 ∧
    (-1 : ℂ) ^ (r + 2) = (-1 : ℂ) ^ r ∧ r + 1 < r + 2 := by
  refine ⟨lt_of_not_ge h, ?_, by omega⟩
  rw [pow_add]
  norm_num

open MeasureTheory Set

/-- Turn the first nonzero real tail moment supplied by the analytic theorem
into the exact finite-sum certificate in corrected H4. -/
theorem one_term_witness (P : WeakFEPair ℂ) {C r k : ℕ}
    (hbound : 2 ^ k < 6 * C ^ 2)
    (hconductor : 6 * C ^ 2 ≤ 2 ^ (r + 2))
    (hparity : (-1 : ℂ) ^ k = (-1 : ℂ) ^ r)
    (hn : (∫ t in Ioi (1 : ℝ), Real.log t ^ k * (P.f t).re) ≠ 0) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ r + 1) ∧
      (∀ i, (-1 : ℂ) ^ (n i) = (-1 : ℂ) ^ r) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ (n i) * (P.f t).re)) ≠ 0 := by
  refine ⟨1, fun _ ↦ k, fun _ ↦ 1, fun _ ↦ ?_, fun _ ↦ hparity, ?_⟩
  · exact (firstMomentDegree_le hbound hconductor hparity).trans (Nat.le_succ r)
  · simpa using hn

#print axioms one_term_witness
#print axioms firstMomentDegree_le
#print axioms firstExcludedDegree
end BSDSharpParity
