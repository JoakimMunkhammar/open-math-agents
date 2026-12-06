import OMAReductions.R_mo_452400_R1

/-! Split the three-or-more-boxes question at the largest total for which
a balanced allocation has only singletons and doubletons. -/

namespace OMA.R_mo_452400_R1_H2_R1
open OMA.S_mo_452400

def H1 : Prop :=
  ∀ M N : ℕ, 3 ≤ M → M ≤ N → N ≤ 2*M → ∀ x b : Fin M → ℕ,
    ∑ i, x i = N → ∑ i, b i = N → Balanced b → expRemoved x ≤ expRemoved b

def H2 : Prop :=
  ∀ M N : ℕ, 3 ≤ M → 2*M < N → ∀ x b : Fin M → ℕ,
    ∑ i, x i = N → ∑ i, b i = N → Balanced b → expRemoved x ≤ expRemoved b

theorem main : H1 → H2 → OMA.R_mo_452400_R1.H2 := by
  intro small large M N hM hMN x b hx hb hbal
  by_cases h : N ≤ 2*M
  · exact small M N hM hMN h x b hx hb hbal
  · exact large M N hM (Nat.lt_of_not_ge h) x b hx hb hbal

end OMA.R_mo_452400_R1_H2_R1
