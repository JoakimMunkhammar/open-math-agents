import OMAStatements.S_oeis_a237840

/-! The finite-prime-pair branch of Sun's conjecture, OEIS A237840.
The counts include the larger endpoint of each pair. The source statement is
used for its definitions and type only. -/

namespace SunPrimePairTails

open OMA.S_oeis_a237840

def TwinBound (B : ℕ) : Prop := ∀ p : ℕ, p.Prime → (p + 2).Prime → p + 2 ≤ B

def GermainBound (B : ℕ) : Prop := ∀ p : ℕ, p.Prime → (2*p+1).Prime → 2*p+1 ≤ B

def GermainWitness (n : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ IsSquare (sgCount (k * n))

theorem twin_stable {B x : ℕ} (h : TwinBound B) (hx : B ≤ x) :
    twinCount x = twinCount B := by
  unfold twinCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hq, _⟩
    have := h p hp hq
    exact ⟨by omega, hp, hq, this⟩
  · rintro ⟨_, hp, hq, hle⟩
    exact ⟨by omega, hp, hq, by omega⟩

theorem germain_stable {B x : ℕ} (h : GermainBound B) (hx : B ≤ x) :
    sgCount x = sgCount B := by
  unfold sgCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hq, _⟩
    have := h p hp hq
    exact ⟨by omega, hp, hq, this⟩
  · rintro ⟨_, hp, hq, hle⟩
    exact ⟨by omega, hp, hq, by omega⟩

private theorem le_sample {k n : ℕ} (hk : 1 ≤ k) : n ≤ k*n := by
  simpa using Nat.mul_le_mul_right n hk

theorem twin_samples {B n : ℕ} (h : TwinBound B) (hn : B ≤ n) :
    a n = if IsSquare (twinCount B) then n else 0 := by
  unfold a
  classical
  by_cases hs : IsSquare (twinCount B)
  · rw [if_pos hs, Finset.filter_eq_self.mpr]
    · simp
    · intro k hk
      rw [twin_stable h (hn.trans (le_sample (Finset.mem_Icc.mp hk).1))]
      exact hs
  · rw [if_neg hs, Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro k hk
      rw [twin_stable h (hn.trans (le_sample (Finset.mem_Icc.mp hk).1))]
      exact hs

theorem germain_samples {B n : ℕ} (h : GermainBound B) (hn : B ≤ n) (hn' : 0 < n) :
    GermainWitness n ↔ IsSquare (sgCount B) := by
  constructor
  · rintro ⟨k, hk, _, hs⟩
    rwa [germain_stable h (hn.trans (le_sample hk))] at hs
  · intro hs
    exact ⟨1, le_rfl, hn', by simpa [germain_stable h hn] using hs⟩

/-- If all pairs lie below B, Sun's three universal statements are exactly
the square tests at B together with the original claims strictly below B. -/
theorem finite_branch {B : ℕ} (ht : TwinBound B) (hg : GermainBound B) :
    (type_of% @OMA.S_oeis_a237840.main) ↔
      IsSquare (twinCount B) ∧ IsSquare (sgCount B) ∧
      (∀ n < B, 0 < n → 0 < a n) ∧
      (∀ n < B, 159 < n → a n ≠ 1) ∧
      (∀ n < B, 0 < n → GermainWitness n) := by
  constructor
  · rintro ⟨hp, ht', hg'⟩
    have hpos := hp (B+1) (by omega)
    rw [twin_samples ht (Nat.le_succ B)] at hpos
    have hsq : IsSquare (twinCount B) := by
      by_contra hn
      simp [hn] at hpos
    exact ⟨hsq, (germain_samples hg (Nat.le_succ B) (by omega)).mp (hg' _ (by omega)),
      fun n _ ↦ hp n, fun n _ ↦ ht' n, fun n _ ↦ hg' n⟩
  · rintro ⟨hs, hs', hpos, htwo, hsg⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      rcases lt_or_ge n B with hb|hb
      · exact hpos n hb hn
      · simpa [twin_samples ht hb, hs] using hn
    · intro n hn
      rcases lt_or_ge n B with hb|hb
      · exact htwo n hb hn
      · rw [twin_samples ht hb, if_pos hs]
        omega
    · intro n hn
      rcases lt_or_ge n B with hb|hb
      · exact hsg n hb hn
      · exact (germain_samples hg hb hn).mpr hs'

theorem finite_pair_bounds
    (ht : Set.Finite {p : ℕ | p.Prime ∧ (p+2).Prime})
    (hg : Set.Finite {p : ℕ | p.Prime ∧ (2*p+1).Prime}) :
    ∃ B, TwinBound B ∧ GermainBound B := by
  obtain ⟨t, htb⟩ := ht.bddAbove
  obtain ⟨g, hgb⟩ := hg.bddAbove
  refine ⟨max (t+2) (2*g+1), ?_, ?_⟩
  · intro p hp hq
    have hpt : p ≤ t := htb (show p ∈ {p : ℕ | p.Prime ∧ (p+2).Prime} from ⟨hp,hq⟩)
    omega
  · intro p hp hq
    have hpg : p ≤ g := hgb (show p ∈ {p : ℕ | p.Prime ∧ (2*p+1).Prime} from ⟨hp,hq⟩)
    omega

#print axioms finite_branch
#print axioms finite_pair_bounds
end SunPrimePairTails
