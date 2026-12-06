import OMAStatements.S_oeis_a389940
import Mathlib

namespace OMA.S_oeis_a389940

/-- Two spheres with equal radius are placed symmetrically on the horizontal axis.
The projections of the other two centers lie on its perpendicular bisector. -/
private theorem family (a c q : ℕ) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    (hrel : (q : ℝ) = a^2 - 3*a*c + 3*c^2)
    (hcop : ∃ U V W : ℤ, U*(3*(a:ℤ)^2*(c:ℤ)^2) + V*(a^2*(q:ℤ)) +
           W*(3*(c:ℤ)^2*(q:ℤ)) = 1) :
    a^2*q ∈ admissibleRadii ∧ 3*c^2*q ∈ admissibleRadii := by
  let r : Fin 4 → ℕ := ![3*a^2*c^2, 3*a^2*c^2, a^2*q, 3*c^2*q]
  have hpos : ∀ i, 0 < r i := by
    intro i
    fin_cases i <;> dsimp [r] <;> positivity
  have hg : Finset.univ.gcd r = 1 := by
    let d := Finset.univ.gcd r
    have hd (i : Fin 4) : (d : ℤ) ∣ (r i : ℤ) := by
      exact_mod_cast Finset.gcd_dvd (Finset.mem_univ i)
    obtain ⟨U, V, W, h⟩ := hcop
    have dr := hd 0
    have ds := hd 2
    have dt := hd 3
    dsimp [r] at dr ds dt
    have hone : (d : ℤ) ∣ 1 := h ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right dr U)
      (dvd_mul_of_dvd_right ds V)) (dvd_mul_of_dvd_right dt W)
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast hone)
  let x : Fin 4 → ℝ := ![(3:ℝ)*a^2*c^2, -(3*a^2*c^2), 0, 0]
  let y : Fin 4 → ℝ := ![0, 0, Real.sqrt 3*a^2*c*(2*a-3*c),
                            3*Real.sqrt 3*a*c^2*(a-2*c)]
  have heq : ∀ i j, i ≠ j →
      (x i - x j)^2 + (y i - y j)^2 = 4*(r i : ℝ)*(r j : ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals dsimp [x, y, r]
    all_goals push_cast
    all_goals try rw [hrel]
    all_goals ring_nf
    all_goals norm_num [Real.sq_sqrt]
    all_goals ring
  exact ⟨⟨r, hpos, hg, ⟨2, rfl⟩, x, y, heq⟩,
         ⟨r, hpos, hg, ⟨3, rfl⟩, x, y, heq⟩⟩


theorem lower_mem (k : ℕ) : 27*k^2+45*k+19 ∈ admissibleRadii := by
  let c := 3*k+3
  let q := 27*k^2 + 45*k + 19
  have hrel : (q : ℝ) = (1:ℝ)^2 - 3*1*(c:ℝ) + 3*(c:ℝ)^2 := by
    dsimp [c, q]
    push_cast
    ring
  have hcop : ∃ U V W : ℤ, U*(3*(1:ℤ)^2*(c:ℤ)^2) + V*(1^2*(q:ℤ)) +
           W*(3*(c:ℤ)^2*(q:ℤ)) = 1 := by
    refine ⟨2-3*c, 1+3*c, 0, ?_⟩
    dsimp [c, q]
    push_cast
    ring
  have h := (family 1 c q (by decide) (by dsimp [c]; positivity)
      (by dsimp [q]; positivity) (by simpa only [Nat.cast_one] using hrel)
      (by simpa only [Nat.cast_one] using hcop)).1
  simpa [q] using h

theorem upper_mem (k : ℕ) : 27*k^2+45*k+19+2 ∈ admissibleRadii := by
  let a := 3*k+4
  let q := 9*k^2+15*k+7
  have hrel : (q : ℝ) = (a:ℝ)^2 - 3*(a:ℝ)*1 + 3*(1:ℝ)^2 := by
    dsimp [a, q]
    push_cast
    ring
  have hcop : ∃ U V W : ℤ, U*(3*(a:ℤ)^2*(1:ℤ)^2) + V*((a:ℤ)^2*(q:ℤ)) +
           W*(3*(1:ℤ)^2*(q:ℤ)) = 1 := by
    -- First express q by means of a² q and 3 q, using a² ≡ 1 modulo 3.
    -- The following Bézout identity for 3 a² and q uses q = 3 h + 1
    -- and a (3 - a) = 3 - q.
    let h : ℤ := 3*(k:ℤ)^2 + 5*k + 2
    let b : ℤ := 9*h^2 - 3*h + 1 - 18*h^3 + 3*h^3*q
    refine ⟨-h^3*(3-(a:ℤ))^2, b, -b*(3*(k:ℤ)^2 + 8*k+5), ?_⟩
    dsimp [b, h, a, q]
    push_cast
    ring
  have h := (family a 1 q (by dsimp [a]; positivity) (by decide)
      (by dsimp [q]; positivity) (by simpa only [Nat.cast_one] using hrel)
      (by simpa only [Nat.cast_one] using hcop)).2
  convert h using 1
  dsimp [q]
  ring

end OMA.S_oeis_a389940

private theorem refuteGrowingGaps (S : Set ℕ)
    (pairs : ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ a ∈ S ∧ a + 2 ∈ S) :
    ¬ (S.Infinite ∧ ∀ B : ℕ, ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → a < b → a ∈ S → b ∈ S →
      Disjoint (Set.Ioo a b) S → B < b - a) := by
  classical
  rintro ⟨_, hgaps⟩
  obtain ⟨N, hN⟩ := hgaps 2
  obtain ⟨a, haN, ha, ha2⟩ := pairs N
  have hex : ∃ b : ℕ, a < b ∧ b ∈ S := ⟨a + 2, by omega, ha2⟩
  have hb := Nat.find_spec hex
  have hle : Nat.find hex ≤ a + 2 := Nat.find_min' hex ⟨by omega, ha2⟩
  have hnone : Disjoint (Set.Ioo a (Nat.find hex)) S := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hS
    exact (Nat.find_min hex hx.2) ⟨hx.1, hS⟩
  have := hN a (Nat.find hex) haN hb.1 ha hb.2 hnone
  omega


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := by
  apply refuteGrowingGaps OMA.S_oeis_a389940.admissibleRadii
  intro N
  refine ⟨27*N^2+45*N+19, ?_, OMA.S_oeis_a389940.lower_mem N, OMA.S_oeis_a389940.upper_mem N⟩
  omega
