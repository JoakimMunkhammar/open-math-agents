import OMAStatements.S_oeis_a237840

/-! Classify when arbitrarily large inputs have a square-count witness, for
either family of prime pairs in OEIS A237840. -/
namespace SunSquareVisits

/-- Count starting points satisfying `P` whose endpoints are at most `x`. -/
def endpoints (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p => P p ∧ f p ≤ x).card

def ArbitrarilyOften (c : ℕ → ℕ) : Prop :=
  ∀ N, ∃ n ≥ N, ∃ k, 1 ≤ k ∧ k ≤ n ∧ IsSquare (c (k*n))

theorem stabilizes {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
    (hf : ∀ p, p ≤ f p) (h : {p | P p}.Finite) :
    ∃ B, ∀ x ≥ B, endpoints P f x = h.toFinset.card := by
  refine ⟨h.toFinset.sup f, fun x hx => ?_⟩
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · exact fun hp => hp.2.1
  · intro hp
    have hm : p ∈ h.toFinset := h.mem_toFinset.mpr hp
    have hfx := (Finset.le_sup (f := f) hm).trans hx
    exact ⟨by have := hf p; omega, hp, hfx⟩

theorem single_multiplier_of_infinite {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
    (hf : StrictMono f) (h : {p | P p}.Infinite) (N : ℕ) :
    ∃ n ≥ N, IsSquare (endpoints P f n) := by
  let s := N+2
  obtain ⟨t, ht⟩ := Nat.surjective_count_of_infinite_setOfPred h (s*s)
  have htbig := Nat.count_le (p := P) (n := t)
  have htpos : N+1 ≤ t := by dsimp [s] at ht; nlinarith
  have hex : ∀ i, i ≤ f i := fun i => hf.id_le i
  have hfpos := hex t
  refine ⟨f t - 1, by omega, s, ?_⟩
  rw [← ht, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hone⟩
    exact ⟨hf.lt_iff_lt.mp (by omega), hp⟩
  · rintro ⟨hp, hP⟩
    have hfp := hf hp
    have := hex p
    exact ⟨by omega, hP, by omega⟩

theorem classify {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ} (hf : StrictMono f) :
    ArbitrarilyOften (endpoints P f) ↔
      {p | P p}.Infinite ∨ ∃ h : {p | P p}.Finite, IsSquare h.toFinset.card := by
  constructor
  · intro visits
    rcases Set.finite_or_infinite {p | P p} with h | h
    · right
      obtain ⟨B,hB⟩ := stabilizes hf.id_le h
      obtain ⟨n,hn,k,hk,_,hs⟩ := visits B
      have hb : B ≤ k*n := hn.trans (by simpa using Nat.mul_le_mul_right n hk)
      exact ⟨h,hB _ hb ▸ hs⟩
    · exact Or.inl h
  · rintro (hinf | ⟨hfin,hsq⟩) N
    · obtain ⟨n,hn,hs⟩ := single_multiplier_of_infinite hf hinf (N+1)
      exact ⟨n,by omega,1,by omega,by omega,by simpa using hs⟩
    · obtain ⟨B,hB⟩ := stabilizes hf.id_le hfin
      let n := B+N+1
      refine ⟨n,by dsimp [n]; omega,1,by omega,by dsimp [n]; omega,?_⟩
      simpa only [one_mul,hB n (by dsimp [n]; omega)] using hsq

abbrev TwinStart (p : ℕ) := p.Prime ∧ (p+2).Prime
abbrev GermainStart (p : ℕ) := p.Prime ∧ (2*p+1).Prime

open OMA.S_oeis_a237840

theorem twin_visits : ArbitrarilyOften twinCount ↔
    {p | TwinStart p}.Infinite ∨ ∃ h : {p | TwinStart p}.Finite, IsSquare h.toFinset.card := by
  simpa only [ArbitrarilyOften,twinCount,endpoints,TwinStart,and_assoc] using
    (classify (P := TwinStart) (f := fun p => p+2) (by intro a b hab; dsimp; omega))

theorem germain_visits : ArbitrarilyOften sgCount ↔
    {p | GermainStart p}.Infinite ∨ ∃ h : {p | GermainStart p}.Finite, IsSquare h.toFinset.card := by
  simpa only [ArbitrarilyOften,sgCount,endpoints,GermainStart,and_assoc] using
    (classify (P := GermainStart) (f := fun p => 2*p+1) (by intro a b hab; dsimp; omega))

/-- In the finite twin case the whole sequence eventually equals n or zero. -/
theorem finite_twin_tail (h : {p | TwinStart p}.Finite) :
    ∃ B, ∀ n ≥ B, a n = if IsSquare h.toFinset.card then n else 0 := by
  obtain ⟨B,hB⟩ := stabilizes (P := TwinStart) (f := fun p => p+2) (fun p => by omega) h
  refine ⟨B,fun n hn => ?_⟩
  have ht (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : twinCount (k*n) = h.toFinset.card := by
    have H := hB (k*n) (hn.trans (by simpa using Nat.mul_le_mul_right n (Finset.mem_Icc.mp hk).1))
    simpa only [twinCount,endpoints,TwinStart,and_assoc] using H
  classical
  by_cases hs : IsSquare h.toFinset.card
  · rw [if_pos hs,a, Finset.filter_eq_self.mpr (fun k hk => (ht k hk) ▸ hs)]
    simp
  · rw [if_neg hs,a, Finset.filter_eq_empty_iff.mpr (fun k hk H => hs ((ht k hk) ▸ H))]
    simp

/-- The arithmetic obstruction implied by the universal statement on the desk. -/
theorem necessary_for_Sun (h : type_of% @OMA.S_oeis_a237840.main) :
    ({p | TwinStart p}.Infinite ∨
      ∃ hf : {p | TwinStart p}.Finite, IsSquare hf.toFinset.card) ∧
    ({p | GermainStart p}.Infinite ∨
      ∃ hf : {p | GermainStart p}.Finite, IsSquare hf.toFinset.card) := by
  constructor
  · apply twin_visits.mp
    intro N
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (h.1 (N+1) (by omega))
    obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hk
    exact ⟨N+1,by omega,k,(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,hs⟩
  · apply germain_visits.mp
    intro N
    exact ⟨N+1,by omega,h.2.2 (N+1) (by omega)⟩

/-- A nondecreasing unit-jump count attains each square without skipping it.
The right side counts the distinct positive inputs with a square value. -/
theorem square_visits_lower_bound (c : ℕ → ℕ) (hz : c 0 = 0)
    (hu : ∀ n, c (n+1) ≤ c n + 1) (X : ℕ) :
    (c X).sqrt ≤ Nat.count (fun t => IsSquare (c (t+1))) X := by
  induction X with
  | zero => simp [hz]
  | succ x ih =>
    rw [Nat.count_succ]
    by_cases h : IsSquare (c (x+1))
    · rw [if_pos h]
      exact (Nat.sqrt_le_sqrt (hu x)).trans
        ((Nat.sqrt_succ_le_succ_sqrt (c x)).trans (Nat.succ_le_succ ih))
    · rw [if_neg h,Nat.add_zero]
      by_contra! hlt
      have ha : c x < (c (x+1)).sqrt * (c (x+1)).sqrt :=
        Nat.sqrt_lt.mp (lt_of_le_of_lt ih hlt)
      have hb := Nat.sqrt_le (c (x+1))
      have hc := hu x
      exact h ⟨(c (x+1)).sqrt,by omega⟩

private theorem as_count {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
    (hf : StrictMono f) (x : ℕ) :
    endpoints P f x = @Nat.count (fun q => ∃ p, P p ∧ f p = q) (Classical.decPred _) (x+1) := by
  classical
  rw [Nat.count_eq_card_filter_range]
  unfold endpoints
  rw [← Finset.card_image_of_injective _ hf.injective]
  apply congrArg Finset.card
  ext q
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨p,⟨_,hp,hq⟩,rfl⟩
    exact ⟨by omega, p,hp,rfl⟩
  · rintro ⟨hq,p,hp,rfl⟩
    exact ⟨p,⟨lt_of_le_of_lt (hf.id_le p) hq,hp,by omega⟩,rfl⟩

private theorem endpoint_step {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
    (hf : StrictMono f) (x : ℕ) :
    endpoints P f (x+1) ≤ endpoints P f x + 1 := by
  classical
  rw [as_count hf, as_count hf, Nat.count_succ]
  split <;> omega

theorem twin_square_lower_bound (X : ℕ) :
    (twinCount X).sqrt ≤ Nat.count (fun t => IsSquare (twinCount (t+1))) X := by
  apply square_visits_lower_bound
  · decide
  · intro x
    simpa only [twinCount,endpoints,TwinStart,and_assoc] using
      (endpoint_step (P := TwinStart) (f := fun p => p+2) (by intro a b hab; dsimp; omega) x)

theorem germain_square_lower_bound (X : ℕ) :
    (sgCount X).sqrt ≤ Nat.count (fun t => IsSquare (sgCount (t+1))) X := by
  apply square_visits_lower_bound
  · decide
  · intro x
    simpa only [sgCount,endpoints,GermainStart,and_assoc] using
      (endpoint_step (P := GermainStart) (f := fun p => 2*p+1) (by intro a b hab; dsimp; omega) x)

#print axioms twin_square_lower_bound
#print axioms germain_square_lower_bound

#print axioms necessary_for_Sun
#print axioms finite_twin_tail
#print axioms twin_visits
#print axioms germain_visits
end SunSquareVisits
