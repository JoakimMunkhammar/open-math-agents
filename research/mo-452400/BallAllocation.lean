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


section
variable {M : ℕ} (x : Fin M → ℕ)


def heavy (x : Fin M → ℕ) : Finset (Fin M) := Finset.univ.filter fun i => 2 ≤ x i

@[simp] theorem mem_occupied_iff (i : Fin M) : i ∈ occupied x ↔ 0 < x i := by simp [occupied]
@[simp] theorem mem_heavy_iff (i : Fin M) : i ∈ heavy x ↔ 2 ≤ x i := by simp [heavy]

theorem sum_remove_add_one {i : Fin M} (hi : i ∈ occupied x) :
    (∑ j, removeBall x i j) + 1 = ∑ j, x j := by
  have h := (mem_occupied_iff x i).mp hi
  calc
    (∑ j, removeBall x i j) + 1 = ∑ j, (removeBall x i j + if j = i then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp [removeBall]; omega
      · simp [removeBall, hj]

theorem occupied_remove_one {i : Fin M} (hi : x i = 1) :
    occupied (removeBall x i) = (occupied x).erase i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [removeBall, hi]
  · simp [removeBall, hj]

theorem occupied_remove_heavy {i : Fin M} (hi : 2 ≤ x i) :
    occupied (removeBall x i) = occupied x := by
  ext j
  by_cases hj : j = i
  · subst j; simp [removeBall]; omega
  · simp [removeBall, Function.update_of_ne hj]

theorem heavy_subset_occupied : heavy x ⊆ occupied x := by
  intro i hi
  exact (mem_occupied_iff x i).mpr (by have := (mem_heavy_iff x i).mp hi; omega)

theorem heavy_card_le_occupied : (heavy x).card ≤ (occupied x).card :=
  Finset.card_le_card (heavy_subset_occupied x)

theorem occupied_add_heavy_le_sum : (occupied x).card + (heavy x).card ≤ ∑ j, x j := by
  simp only [occupied, heavy, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

theorem heavy_card_le_excess : (heavy x).card ≤ (∑ j, x j) - (occupied x).card := by
  have := occupied_add_heavy_le_sum x; omega

theorem occupied_add_heavy_eq_sum (h : ∀ i, x i ≤ 2) :
    (occupied x).card + (heavy x).card = ∑ j, x j := by
  simp only [occupied, heavy, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have := h j
  split_ifs <;> omega

theorem balanced_one_two (h : Balanced x) (hlo : M ≤ ∑ j, x j) (hhi : (∑ j, x j) ≤ 2*M) :
    ∀ i, 1 ≤ x i ∧ x i ≤ 2 := by
  intro i
  constructor
  · by_contra! hlt
    have bound (j : Fin M) : x j ≤ 1 := by have := h j i; omega
    have hs := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin M => 1)
      (fun j _ => bound j) ⟨i, Finset.mem_univ _, hlt⟩
    simp at hs
    omega
  · by_contra! hgt
    have bound (j : Fin M) : 2 ≤ x j := by have := h i j; omega
    have hs := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Fin M => 2)
      (fun j _ => bound j) ⟨i, Finset.mem_univ _, hgt⟩
    simp at hs
    omega


theorem sum_le_two_card (hx : ∀ i, x i ≤ 2) : (∑ i, x i) ≤ 2*(occupied x).card := by
  have := occupied_add_heavy_eq_sum x hx
  have := heavy_card_le_occupied x
  omega

theorem occupied_card_le_sum : (occupied x).card ≤ ∑ j, x j := by
  have := occupied_add_heavy_le_sum x; omega

theorem occupied_eq_univ (h : ∀ i, 1 ≤ x i) : occupied x = Finset.univ := by
  ext i
  simp only [mem_occupied_iff, Finset.mem_univ, iff_true]
  have := h i
  omega

theorem occupied_sum_eq_sum : (∑ i ∈ occupied x, x i) = ∑ i, x i := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  have := (mem_occupied_iff x i).not.mp h
  omega

theorem sum_eq_unique_load {i : Fin M} (h : occupied x = {i}) : (∑ j, x j) = x i := by
  rw [← occupied_sum_eq_sum x, h, Finset.sum_singleton]


end


/-- Ideal expected number of balls left at stopping, minus one, for excess `r`
    over the number `B` of occupied boxes. Only `B > 0` is used in the game. -/
def pot : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _+1, 0 => 1
  | _+1, 1 => 1
  | r+1, b+2 =>
      let g := min (r+1) (b+2)
      ((g : ℚ) * pot r (b+2) + ((b+2-g : ℕ) : ℚ) * pot (r+1) (b+1)) / (b+2 : ℕ)
termination_by r B => r+B

/-- The two neighboring entries bound their weighted average. -/
private theorem between (r b : ℕ) (h : pot r (b+2) ≤ pot (r+1) (b+1)) :
    pot r (b+2) ≤ pot (r+1) (b+2) ∧ pot (r+1) (b+2) ≤ pot (r+1) (b+1) := by
  let g := min (r+1) (b+2)
  have hg : g ≤ b+2 := Nat.min_le_right ..
  have hd : (0 : ℚ) < ((b+2 : ℕ) : ℚ) := by positivity
  have hw : (g : ℚ) + ((b+2-g : ℕ) : ℚ) = ((b+2 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hg
  rw [pot]
  change _ ≤ ((g : ℚ) * _ + _ * _) / _ ∧ ((g : ℚ) * _ + _ * _) / _ ≤ _
  constructor
  · apply (le_div_iff₀ hd).mpr
    have H := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ ((b+2-g : ℕ) : ℚ) by positivity)
    rw [← hw]
    linarith only [H]
  · apply (div_le_iff₀ hd).mpr
    have H := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ (g : ℚ) by positivity)
    rw [← hw]
    linarith only [H]

private theorem rowStep (r : ℕ) (prev : ∀ B, pot r (B+1) ≤ pot r B) (B : ℕ) :
    pot r (B+1) ≤ pot (r+1) (B+1) ∧ pot (r+1) (B+1) ≤ pot (r+1) B := by
  induction B with
  | zero => cases r <;> norm_num [pot]
  | succ b ih => exact between r b ((prev (b+1)).trans ih.1)

private theorem rowAnti (r B : ℕ) : pot r (B+1) ≤ pot r B := by
  induction r generalizing B with
  | zero => simp [pot]
  | succ r ih => exact (rowStep r ih B).2

theorem pot_mono_r {a b k : ℕ} (hab : a ≤ b) : pot a k ≤ pot b k := by
  apply monotone_nat_of_le_succ (f := fun x => pot x k) _ hab
  intro r
  cases k with
  | zero => cases r <;> norm_num [pot]
  | succ B => exact (rowStep r (rowAnti r) B).1

theorem pot_anti_B {a b k : ℕ} (hab : a ≤ b) : pot k b ≤ pot k a :=
  antitone_nat_of_succ_le (rowAnti k) hab

theorem pot_nonneg (r B : ℕ) : 0 ≤ pot r B := by
  simpa [pot] using (pot_mono_r (k := B) (Nat.zero_le r))

theorem pot_le_one (r B : ℕ) : pot r B ≤ 1 := by
  have h := pot_anti_B (k := r) (Nat.zero_le B)
  cases r <;> simpa only [pot] using h.trans (by norm_num [pot])

theorem pot_rec {r B : ℕ} (hB : 2 ≤ B) :
    pot r B = ((min r B : ℕ) * pot (r-1) B + ((B-min r B : ℕ) : ℚ) * pot r (B-1)) / B := by
  obtain ⟨b,rfl⟩ : ∃ b, B = b+2 := ⟨B-2, by omega⟩
  cases r with
  | zero => simp [pot]
  | succ r => rw [pot]; simp


private theorem split_sum {ι : Type*} [DecidableEq ι] (s d : Finset ι) (hd : d ⊆ s)
    (u v : ℚ) : ∑ i ∈ s, (if i ∈ d then u else v) =
      (d.card : ℚ) * u + ((s.card - d.card : ℕ) : ℚ) * v := by
  classical
  rw [← Finset.sum_sdiff hd]
  have hv : ∑ i ∈ s \ d, (if i ∈ d then u else v) = ((s \ d).card : ℚ) * v := by
    calc
      _ = ∑ _i ∈ s \ d, v := Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
      _ = _ := by simp
  rw [hv, Finset.card_sdiff_of_subset hd]
  have hu : ∑ i ∈ d, (if i ∈ d then u else v) = (d.card : ℚ) * u := by
    calc
      _ = ∑ _i ∈ d, u := Finset.sum_congr rfl fun i hi => if_pos hi
      _ = _ := by simp
  rw [hu, add_comm]

private theorem weighted_step {r B h : ℕ} (hB : 2 ≤ B) (hhr : h ≤ r) (hhB : h ≤ B) :
    pot r B ≤ ((h : ℚ)*pot (r-1) B + ((B-h : ℕ) : ℚ)*pot r (B-1))/(B:ℚ) := by
  have hmin : h ≤ min r B := le_min hhr hhB
  have hchildren : pot (r-1) B ≤ pot r (B-1) :=
    (pot_mono_r (Nat.sub_le r 1)).trans (pot_anti_B (Nat.sub_le B 1))
  have hnonneg : 0 ≤ (min r B : ℕ) - (h : ℚ) := by exact sub_nonneg.mpr (by exact_mod_cast hmin)
  rw [pot_rec hB, Nat.cast_sub (min_le_right r B), Nat.cast_sub hhB]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_nonneg hnonneg (sub_nonneg.mpr hchildren)]

/-- After subtracting the one ball that always remains, the function pot
bounds the expected residue below. It is exact whenever all loads are at most two. -/
theorem residue_bound {M : ℕ} (n : ℕ) (x : Fin M → ℕ)
    (ht : ∑ i, x i = n) (ho : 0 < (occupied x).card) :
    let b := (occupied x).card
    let r := n-b
    let l := (n : ℚ) - removedWithin n x - 1
    pot r b ≤ l ∧ ((∀ i, x i ≤ 2) → pot r b = l) := by
  induction n generalizing x with
  | zero =>
    have := occupied_card_le_sum x
    omega
  | succ n ih =>
    let b := (occupied x).card
    let r := n+1-b
    let d := heavy x
    change pot r b ≤ ((n+1 : ℕ) : ℚ) - removedWithin (n+1) x - 1 ∧
      ((∀ i, x i ≤ 2) → pot r b = ((n+1 : ℕ) : ℚ) - removedWithin (n+1) x - 1)
    by_cases hstop : b ≤ 1
    · have hbone : b = 1 := by dsimp [b] at hstop ⊢; omega
      have hocc : (occupied x).card ≤ 1 := hstop
      have hr : r = n := by simp [r, hbone]
      simp only [hr, hbone, removedWithin, if_pos hocc, sub_zero, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      cases n with
      | zero => simp [pot]
      | succ k =>
        constructor
        · have := pot_le_one (k+1) 1
          exact this.trans (by exact_mod_cast Nat.succ_pos k)
        · intro hx
          have hsmall := sum_le_two_card x hx
          have hb1 : (occupied x).card = 1 := hbone
          have hk : k = 0 := by omega
          subst k; norm_num [pot]
    · have hb2 : 2 ≤ b := by omega
      have hocc : ¬ (occupied x).card ≤ 1 := hstop
      have hbpos : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
      let val : Fin M → ℚ := fun i =>
        if i ∈ d then pot (r-1) b else pot r (b-1)
      let res : Fin M → ℚ := fun i => (n : ℚ) - removedWithin n (removeBall x i) - 1
      have child (i : Fin M) (hi : i ∈ occupied x) :
          val i ≤ res i ∧ ((∀ j, x j ≤ 2) → val i = res i) := by
        have hsum : ∑ j, removeBall x i j = n := by
          have := sum_remove_add_one x hi
          omega
        have hremove (hx : ∀ j, x j ≤ 2) (j : Fin M) : removeBall x i j ≤ 2 := by
          by_cases h : j=i
          · subst j; simpa only [removeBall, Function.update_self] using (Nat.sub_le (x i) 1).trans (hx i)
          · simpa [removeBall, Function.update_of_ne h] using hx j
        by_cases hh : i ∈ d
        · have hload : 2 ≤ x i := (mem_heavy_iff x i).1 hh
          have hb' : (occupied (removeBall x i)).card = b := by rw [occupied_remove_heavy x hload]
          have hp : 0 < (occupied (removeBall x i)).card := by rw [hb']; omega
          have hchild := ih (removeBall x i) hsum hp
          dsimp only at hchild
          rw [hb'] at hchild
          have he : n-b = r-1 := by dsimp [r]; omega
          rw [he] at hchild
          simp only [val, if_pos hh]
          exact ⟨hchild.1, fun hx => hchild.2 (hremove hx)⟩
        · have hload : x i = 1 := by
            have := (mem_occupied_iff x i).1 hi
            have := mt (mem_heavy_iff x i).2 hh
            omega
          have hb' : (occupied (removeBall x i)).card = b-1 := by
            rw [occupied_remove_one x hload, Finset.card_erase_of_mem hi]
          have hp : 0 < (occupied (removeBall x i)).card := by rw [hb']; omega
          have hchild := ih (removeBall x i) hsum hp
          dsimp only at hchild
          rw [hb'] at hchild
          have he : n-(b-1) = r := by dsimp [r]; omega
          rw [he] at hchild
          simp only [val, if_neg hh]
          exact ⟨hchild.1, fun hx => hchild.2 (hremove hx)⟩
      have hweighted := split_sum (occupied x) d (heavy_subset_occupied x)
        (pot (r-1) b) (pot r (b-1))
      change ∑ i ∈ occupied x, val i = (d.card : ℚ) * pot (r-1) b +
        ((b - d.card : ℕ) : ℚ) * pot r (b-1) at hweighted
      have hl : ((n+1 : ℕ) : ℚ) - removedWithin (n+1) x - 1 =
          (∑ i ∈ occupied x, res i) / (b : ℚ) := by
        simp only [removedWithin, if_neg hocc, res, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        change (n:ℚ)+1-(1+_/b)-1 = ((b:ℚ)*n-_-(b:ℚ)*1)/b
        field_simp
        ring
      rw [hl]
      have hd' : d.card ≤ r := by simpa [r, b, d, ht] using heavy_card_le_excess x
      have hdB : d.card ≤ b := heavy_card_le_occupied x
      constructor
      · calc
          _ ≤ (∑ i ∈ occupied x, val i) / (b:ℚ) := by
            rw [hweighted]; exact weighted_step hb2 hd' hdB
          _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => (child i hi).1) hbpos.le
      · intro hx
        have hsumEq : ∑ i ∈ occupied x, val i = ∑ i ∈ occupied x, res i :=
          Finset.sum_congr rfl fun i hi => (child i hi).2 hx
        have he : d.card = r := by
          have eq := occupied_add_heavy_eq_sum x hx
          dsimp [d,r,b]
          omega
        have hemin : min r b = d.card := by rw [← he, min_eq_left hdB]
        rw [← hsumEq, hweighted]
        change pot r b = _
        rw [pot_rec hb2, hemin]

/-- For at most two balls per box on average, the balanced allocation
maximises the expected number removed. The competitor can have arbitrary loads. -/
theorem balanced_optimal_up_to_two (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) (hNM : N ≤ 2*M)
    (x b : Fin M → ℕ) (hx : ∑ i, x i = N) (hb : ∑ i, b i = N) (hbal : Balanced b) :
    expRemoved x ≤ expRemoved b := by
  have b12 := balanced_one_two b hbal (by simpa only [hb] using hMN) (by simpa only [hb] using hNM)
  have hc : (occupied b).card = M := by
    rw [occupied_eq_univ b (fun i => (b12 i).1), Finset.card_univ, Fintype.card_fin]
  have hxpos : 0 < (occupied x).card := by
    apply Finset.card_pos.mpr
    by_contra h
    have hz (i : Fin M) : x i = 0 := by
      by_contra! hn
      exact h ⟨i, (mem_occupied_iff x i).2 (by omega)⟩
    simp [hz] at hx
    omega
  have c := residue_bound N x hx hxpos
  have hbp : 0 < (occupied b).card := by rw [hc]; omega
  have d := (residue_bound N b hb hbp).2 fun i => (b12 i).2
  have ca := Finset.card_le_univ (occupied x)
  simp only [Fintype.card_fin] at ca
  have hp : pot (N-M) M ≤ pot (N-(occupied x).card) (occupied x).card :=
    (pot_mono_r (Nat.sub_le_sub_left ca N)).trans (pot_anti_B ca)
  rw [hc] at d
  have hcomp := hp.trans c.1
  unfold expRemoved
  rw [hx, hb]
  rw [d] at hcomp
  linarith only [hcomp]

end OMA.S_mo_452400