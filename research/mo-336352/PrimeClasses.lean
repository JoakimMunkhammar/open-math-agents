import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
namespace OMA.S_mo_336352


/-- At every even argument, the family with c = 2 works precisely when
4n² + 3 has a positive divisor congruent to 7 modulo 8. -/
theorem c_two_iff (n : ℕ) (hn : 2 ∣ n) :
    (∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      (n : ℤ)^2 = 2 * (4*a*b-a-b)-b) ↔
    ∃ d : ℕ, d % 8 = 7 ∧ d ∣ 4*n^2+3 := by
  obtain ⟨m, rfl⟩ := hn
  let T : ℤ := 2*(m:ℤ)^2
  have he : 4*((2*m : ℕ):ℤ)^2+3 = 8*T+3 := by dsimp [T]; push_cast; ring
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    let D : ℤ := 4*b-1
    let Q : ℤ := 8*a-3
    have hD : 0 < D := by dsimp [D]; omega
    have hQ : 0 < Q := by dsimp [Q]; omega
    have hprod : 4*((2*m:ℕ):ℤ)^2+3 = D*Q := by
      dsimp only [D,Q]; linear_combination 4*h
    have hlin : 3*D = 8*(D*a-T)-3 := by
      dsimp only [Q] at hprod
      linear_combination hprod - he
    refine ⟨D.toNat, ?_, Q.toNat, ?_⟩
    · omega
    · zify
      rw [Int.toNat_of_nonneg hD.le, Int.toNat_of_nonneg hQ.le]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hprod
  · rintro ⟨d,hdr,k,hp⟩
    have Dpos : 0 < d := by omega
    have Kpos : 0 < k := by
      by_contra! h
      have hk : k=0 := by omega
      rw [hk,Nat.mul_zero] at hp
      omega
    let D : ℤ := d
    let K : ℤ := k
    have hprod : 4*((2*m:ℕ):ℤ)^2+3 = D*K := by dsimp only [D,K]; exact_mod_cast hp
    have hD : 0 < D := by dsimp only [D]; exact_mod_cast Dpos
    have hK : 0 < K := by dsimp only [K]; exact_mod_cast Kpos
    have hres : D%8=7 := by dsimp only [D]; exact_mod_cast hdr
    let j := D/8
    have hdj : D = 8*j+7 := by dsimp [j]; omega
    have hlin : K+3 = 8*((j+1)*K-T) := by
      rw [hdj] at hprod
      linear_combination hprod-he
    have hk5 : K%8=5 := by omega
    refine ⟨(K+3)/8, (D+1)/4, by omega, by omega, ?_⟩
    have hk : K = 8*((K+3)/8)-3 := by omega
    have hd : D = 4*((D+1)/4)-1 := by omega
    rw [hk,hd] at hprod
    nlinarith only [hprod]


private theorem offending_prime (d : ℕ) (H : d%8=5 ∨ d%8=7) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ d ∧ (p%8=5 ∨ p%8=7) := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,H⟩
  | mul a b ha hb =>
    by_cases h : a%8=5 ∨ a%8=7
    · obtain ⟨p,hp,hpa,hq⟩ := ha h
      exact ⟨p,hp,dvd_mul_of_dvd_left hpa b,hq⟩
    · have h' : b%8=5 ∨ b%8=7 := by
        by_contra v
        rw [Nat.mul_mod] at H
        have h₁ := Nat.mod_lt a (by decide : 0<8)
        have h₂ := Nat.mod_lt b (by decide : 0<8)
        interval_cases a%8 <;> interval_cases b%8 <;> norm_num at *
      obtain ⟨p,hp,hpb,hq⟩ := hb h'
      exact ⟨p,hp,dvd_mul_of_dvd_right hpb a,hq⟩

/-- In a multiple of three the existence of a divisor seven modulo eight
is exactly detected by prime factors in the residue classes five and seven. -/
theorem divisor_seven_iff_prime (D : ℕ) (hD : 3 ∣ D) :
    (∃ d : ℕ, d%8=7 ∧ d ∣ D) ↔
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ D ∧ (p%8=5 ∨ p%8=7) := by
  constructor
  · rintro ⟨d,hdr,hd⟩
    obtain ⟨p,hp,hpd,hr⟩ := offending_prime d (Or.inr hdr)
    exact ⟨p,hp,hpd.trans hd,hr⟩
  · rintro ⟨p,hp,hpd,hr|hr⟩
    · have hne : 3 ≠ p := by omega
      refine ⟨3*p, ?_, ((Nat.coprime_primes Nat.prime_three hp).mpr hne).mul_dvd_of_dvd_of_dvd hD hpd⟩
      rw [Nat.mul_mod,hr]
    · exact ⟨p,hr,hpd⟩

/-- Away from three, odd prime factors of 4n²+3 split in the Eisenstein field. -/
theorem prime_one_mod_three {n p : ℕ} (hp : Nat.Prime p) (hlarge : 3 < p)
    (hd : p ∣ 4*n^2+3) : p%3=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have twoN : ¬ p ∣ 2 := fun h => (Nat.le_of_dvd (by decide : 0<2) h).not_gt (by omega)
  have threeN : ¬ p ∣ 3 := fun h => (Nat.le_of_dvd (by decide : 0<3) h).not_gt hlarge
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff ..).mp twoN
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3:ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff ..).mp threeN
  have hpoly : 4*(n:ZMod p)^2+3=0 := by
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr hd
  let u := (n : ZMod p) - 1/2
  have hu : u^2+u+1=0 := by
    dsimp [u]
    field_simp
    linear_combination hpoly
  have hunit : u ≠ 0 := by intro h; simp [h] at hu
  have hne : u ≠ 1 := by
    intro h
    apply h3
    rw [h] at hu
    linear_combination hu
  have hu3 : u^3=1 := by linear_combination (u-1)*hu
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have horder := orderOf_eq_prime hu3 hne
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hunit)
  rw [horder] at hdvd
  omega
theorem c_two_iff_prime_class (n : ℕ) (hn : 6 ∣ n) :
    (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (n:ℤ)^2=2*(4*a*b-a-b)-b) ↔
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ 4*n^2+3 ∧ (p%24=7 ∨ p%24=13) := by
  have he : 2 ∣ n := dvd_trans (by decide : 2∣6) hn
  have h3 : 3 ∣ 4*n^2+3 := by
    have H := dvd_trans (by decide : 3∣6) hn
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow H (by decide : 2≠0)) _) (dvd_refl _)
  rw [c_two_iff n he, divisor_seven_iff_prime _ h3]
  constructor
  · rintro ⟨p,hp,hd,hr⟩
    have H := prime_one_mod_three hp (by omega) hd
    refine ⟨p,hp,hd,?_⟩
    have H1 : p%24%8 = p%8 := Nat.mod_mod_of_dvd _ (by decide)
    have H2 : p%24%3 = p%3 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  · rintro ⟨p,hp,hd,hr⟩
    have H1 : p%24%8 = p%8 := Nat.mod_mod_of_dvd _ (by decide)
    exact ⟨p,hp,hd,by omega⟩
end OMA.S_mo_336352
#print axioms OMA.S_mo_336352.c_two_iff_prime_class
