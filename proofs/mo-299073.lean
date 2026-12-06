import OMAStatements.S_mo_299073

namespace OMA.S_mo_299073

private theorem coprime_primorial_iff_minFac {v y : ℕ} (hv : 1 < v) :
    Nat.Coprime v (primorial y) ↔ y < v.minFac := by
  constructor
  · intro hc
    by_contra! h
    have hp := Nat.minFac_prime hv.ne'
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨v.minFac, hp, Nat.minFac_dvd _, hp.dvd_primorial_iff.mpr h⟩) hc
  · intro h
    by_contra hn
    obtain ⟨p,hp,hpv,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (not_lt_of_ge ((Nat.minFac_le_of_dvd hp.two_le hpv).trans
      (hp.dvd_primorial_iff.mp hpy))) h

private theorem surviving_count (a : ℕ → ℕ) (x y : ℕ) :
    (surviving a x y).card =
      ∑ p ∈ Finset.Ioc y ((Finset.Icc 1 x).sup a),
        ((Finset.Icc 1 x).filter (fun n => 1 < a n ∧ (a n).minFac = p)).card := by
  let I := Finset.Icc 1 x
  let S := I.filter fun n => 1 < a n
  let P := Finset.Ioc y (I.sup a)
  have he : surviving a x y = S.filter (fun n => (a n).minFac ∈ P) := by
    ext n
    simp only [surviving, S, P, I, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn, hv, hc⟩
      exact ⟨⟨hn,hv⟩, (coprime_primorial_iff_minFac hv).mp hc,
        (Nat.minFac_le (by omega)).trans (Finset.le_sup hn)⟩
    · rintro ⟨⟨hn,hv⟩, hc, _⟩
      exact ⟨hn, hv, (coprime_primorial_iff_minFac hv).mpr hc⟩
  rw [he, ← Finset.sum_card_fiberwise_eq_card_filter S P (fun n => (a n).minFac)]
  simp [S, P, I, Finset.filter_filter]

private theorem realize (x y : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 x) :
    ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧
        (∀ N, ∃ n ≥ N, a n = 1) ∧ surviving a x y = S := by
  let a := fun n => if n ∈ S then primorial y + 1 else 1
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n
    dsimp [a]
    split <;> omega
  · intro N
    refine ⟨x + N + 1, by omega, ?_⟩
    have h : x + N + 1 ∉ S := fun hn => by
      have := (Finset.mem_Icc.mp (hS hn)).2
      omega
    simp [a, h]
  · ext n
    by_cases hn : n ∈ S
    · have hp : 1 < primorial y + 1 := by have := primorial_pos y; omega
      simp [surviving, a, hn, hS hn, hp, Nat.coprime_self_add_left]
    · simp [surviving, a, hn]

end OMA.S_mo_299073

open OMA.S_mo_299073 in
theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  exact ⟨surviving_count, realize⟩
