import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
namespace OMA.S_mo_452400

/-- The boxes that still contain balls in the allocation `x` (box `i` holds `x i` balls). -/
def occupied {M : ℕ} (x : Fin M → ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i => 0 < x i

/-- The allocation obtained from `x` by removing one ball from box `i`. -/
def removeBall {M : ℕ} (x : Fin M → ℕ) (i : Fin M) : Fin M → ℕ :=
  Function.update x i (x i - 1)

/-- `removedWithin n x` is the expected number of balls removed during at most `n` further steps
of the game started from the allocation `x`. If at most one box is occupied the game is over.
Otherwise one ball is removed from an occupied box chosen with equal probability, and the game
goes on from the new allocation. -/
def removedWithin {M : ℕ} : ℕ → (Fin M → ℕ) → ℚ
  | 0, _ => 0
  | n + 1, x =>
      if (occupied x).card ≤ 1 then 0
      else 1 + (∑ i ∈ occupied x, removedWithin n (removeBall x i)) / (occupied x).card

/-- The expected number of balls removed in the game started from the allocation `x`. Every step
removes one ball, so the game lasts at most `∑ i, x i` steps. -/
def expRemoved {M : ℕ} (x : Fin M → ℕ) : ℚ :=
  removedWithin (∑ i, x i) x

/-- An allocation is balanced when any two boxes differ by at most one ball. -/
def Balanced {M : ℕ} (x : Fin M → ℕ) : Prop :=
  ∀ i j, x i ≤ x j + 1


end OMA.S_mo_452400
namespace BallAllocation.Discrete
open OMA.S_mo_452400

variable {M : ℕ}
private abbrev total (x : Fin M → ℕ) := ∑ j, x j

private theorem dec_total (x : Fin M → ℕ) (j : Fin M) (hj : j ∈ occupied x) :
    total (removeBall x j) + 1 = total x := by
  have hj' : 0 < x j := (Finset.mem_filter.mp hj).2
  calc
    _ = ∑ h, (removeBall x j h + if h = j then 1 else 0) := by
      simp [total, Finset.sum_add_distrib]
    _ = total x := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h = j
      · subst h; simp [removeBall]; omega
      · simp [removeBall, hh]

private theorem remove_comm (x : Fin M → ℕ) (i j : Fin M) :
    removeBall (removeBall x i) j = removeBall (removeBall x j) i := by
  by_cases hij : i = j
  · rw [hij]
  ext k
  by_cases hki : k = i
  · subst k; simp [removeBall, hij]
  by_cases hkj : k = j
  · subst k; simp [removeBall, Ne.symm hij]
  simp [removeBall, hki, hkj]

def residue (x : Fin M → ℕ) : ℚ := (total x : ℚ) - expRemoved x

private theorem exp_first (x : Fin M → ℕ) (hq : 1 < (occupied x).card) :
    expRemoved x = 1 + (∑ j ∈ occupied x, expRemoved (removeBall x j)) / (occupied x).card := by
  have hex : (occupied x).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hex
  obtain ⟨t,ht⟩ : ∃ t, total x = t+1 := ⟨_,(dec_total x i hi).symm⟩
  unfold expRemoved
  change removedWithin (total x) x = _
  rw [ht, removedWithin, if_neg (by omega : ¬ (occupied x).card ≤ 1)]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have h := dec_total x j hj
  have : total (removeBall x j) = t := by omega
  rw [show (∑ h, removeBall x j h) = t from this]

private theorem residue_eq_total (x : Fin M → ℕ) (hq : (occupied x).card ≤ 1) :
    residue x = total x := by
  unfold residue expRemoved
  change _ - removedWithin (total x) x = _
  cases total x <;> simp [removedWithin, hq]

/-- At every removal one unit of reward is collected if precisely one box remains. -/
private theorem residue_rec (x : Fin M → ℕ) :
    ((occupied x).card : ℚ) * residue x =
      (∑ j ∈ occupied x, residue (removeBall x j)) + if (occupied x).card = 1 then 1 else 0 := by
  have sumtotal : (∑ j ∈ occupied x, (total (removeBall x j) : ℚ)) =
      (occupied x).card * ((total x : ℚ)-1) := by
    calc
      _ = ∑ _j ∈ occupied x, ((total x : ℚ)-1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have h : (total (removeBall x j) : ℚ)+1 = total x := by exact_mod_cast dec_total x j hj
        linarith
      _ = _ := by simp; ring
  by_cases hq : (occupied x).card ≤ 1
  · rw [residue_eq_total x hq]
    have hchild (j) (hj : j ∈ occupied x) :
        residue (removeBall x j) = total (removeBall x j) := by
      apply residue_eq_total
      refine (Finset.card_le_card (show occupied (removeBall x j) ⊆ occupied x from ?_)).trans hq
      intro k hk
      have hk' : 0 < removeBall x j k := (Finset.mem_filter.mp hk).2
      simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases he : k = j
      · subst k; exact (Finset.mem_filter.mp hj).2
      · simpa [removeBall,he] using hk'
    rw [Finset.sum_congr rfl hchild, sumtotal]
    interval_cases h : (occupied x).card <;> simp
  · have hpos : (0 : ℚ) < (occupied x).card := by exact_mod_cast (show 0<(occupied x).card by omega)
    simp only [residue, Finset.sum_sub_distrib, sumtotal, exp_first x (by omega),
      if_neg (by omega : (occupied x).card ≠ 1), add_zero]
    field_simp
    ring

private theorem rec_superset (x : Fin M → ℕ) (s : Finset (Fin M)) (hs : occupied x ⊆ s) :
    (s.card : ℚ) * residue x = (∑ j ∈ s, residue (removeBall x j)) +
      if (occupied x).card = 1 then 1 else 0 := by
  have h := residue_rec x
  have hh (j) (hj : j ∈ s \ occupied x) : removeBall x j = x := by
    have hz : x j = 0 := by
      have h' := (Finset.mem_sdiff.mp hj).2
      simp [occupied] at h'; omega
    ext k
    by_cases hkj : k = j
    · subst k; simp [removeBall,hz]
    · simp [removeBall,hkj]
  have sums := Finset.sum_sdiff hs (f := fun j => residue (removeBall x j))
  have card := Finset.card_sdiff_add_card_eq_card hs
  have hrw : (∑ j ∈ s \ occupied x, residue (removeBall x j)) =
      ((s \ occupied x).card : ℚ) * residue x := by
    calc
      _ = ∑ _j ∈ s \ occupied x, residue x := Finset.sum_congr rfl (fun j hj => congrArg residue (hh j hj))
      _ = _ := by simp
  rw [hrw] at sums
  have hc : ((s \ occupied x).card : ℚ)+(occupied x).card = s.card := by exact_mod_cast card
  linear_combination h + sums - residue x * hc

/-- The signed payoff for choosing h as the next removal. It is +1 if that
removal empties the last box and -1 if it empties the second-to-last box. -/
def rankPay (x : Fin M → ℕ) (h : Fin M) : ℚ :=
  if x h = 1 then
    if (occupied x).card = 1 then 1 else if (occupied x).card = 2 then -1 else 0
  else 0

/-- Expected signed finishing rank of h over at most t removals. -/
def rankWithin : ℕ → (Fin M → ℕ) → Fin M → ℚ
  | 0, _, _ => 0
  | t+1, x, h =>
      ((∑ j ∈ occupied x, rankWithin t (removeBall x j) h) + rankPay x h) /
        (occupied x).card

private theorem occ_mem (x : Fin M → ℕ) (j : Fin M) : j ∈ occupied x ↔ 0 < x j := by simp [occupied]

private theorem occ_child (x : Fin M → ℕ) (h : Fin M) :
    occupied (removeBall x h) = if x h = 1 then (occupied x).erase h else occupied x := by
  by_cases hh : x h = 1
  · rw [if_pos hh]
    ext j
    rw [Finset.mem_erase, occ_mem, occ_mem]
    by_cases hj : j=h
    · subst j; simp [removeBall,hh]
    · simp [removeBall,hj]
  · rw [if_neg hh]
    ext j
    rw [occ_mem,occ_mem]
    by_cases hj : j=h
    · subst j; simp only [removeBall,Function.update_self]; omega
    · simp [removeBall,hj]

private theorem reward_diff (x : Fin M → ℕ) (h : Fin M) :
    (if (occupied x).card = 1 then (1:ℚ) else 0) -
    (if (occupied (removeBall x h)).card = 1 then (1:ℚ) else 0) = rankPay x h := by
  rw [occ_child,rankPay]
  by_cases hh : x h = 1
  · have hm : h ∈ occupied x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hc : 0 < (occupied x).card := Finset.card_pos.mpr ⟨h,hm⟩
    simp only [hh, if_true, Finset.card_erase_of_mem hm]
    split_ifs <;> norm_num <;> omega
  · simp [hh]

theorem rank_marginal {t : ℕ} (x : Fin M → ℕ) (h : Fin M) (ht : total x ≤ t) :
    rankWithin t x h = residue x - residue (removeBall x h) := by
  induction t generalizing x with
  | zero =>
    have hh : x h = 0 := by
      have hh := Finset.single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
      change x h ≤ total x at hh
      omega
    have he : removeBall x h = x := by ext j; by_cases eq : j = h <;> simp [eq,removeBall,hh]
    simp [rankWithin,he]
  | succ t ih =>
    by_cases hc : (occupied x).card = 0
    · have he := Finset.card_eq_zero.mp hc
      have hh : x h = 0 := by
        by_contra! hpos
        have hm : h ∈ occupied x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hpos⟩
        simp [he] at hm
      have heq : removeBall x h = x := by ext j; by_cases eq : j = h <;> simp [eq,removeBall,hh]
      simp [rankWithin, heq, hc]
    have hsub : occupied (removeBall x h) ⊆ occupied x := by
      rw [occ_child]; split_ifs
      · exact Finset.erase_subset _ _
      · rfl
    have hL := residue_rec x
    have hR := rec_superset (removeBall x h) (occupied x) hsub
    have hrec (j : Fin M) (hj : j ∈ occupied x) :
        rankWithin t (removeBall x j) h =
        residue (removeBall x j) - residue (removeBall (removeBall x h) j) := by
      rw [ih (removeBall x j) (by have := dec_total x j hj; omega), remove_comm x]
    rw [rankWithin, Finset.sum_congr rfl hrec, Finset.sum_sub_distrib,
      ←reward_diff, div_eq_iff (by exact_mod_cast hc)]
    linear_combination hR - hL

end BallAllocation.Discrete
