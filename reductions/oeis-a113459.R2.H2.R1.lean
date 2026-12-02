import OMAReductions.R_oeis_a113459_R2
import Mathlib

/-! Reduce the composite-start obstruction to prime gaps near prime squares.
The congruence obstruction is due to thejaytang. The additional
two-prime exponent argument eliminates every higher-power case. -/
-- uses note #609220
namespace OMA.R_oeis_a113459_R2_H2_R1

open OMA.S_oeis_a113459

/-- Prime gap at a twin-prime product. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (p+2).Prime →
  ∃ t : ℕ, t.Prime ∧ p^2 - p ≤ t ∧ t ≤ p*(p+2)

/-- Prime gap at products of primes farther apart. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p+2 < q →
  ∃ t : ℕ, t.Prime ∧ p^2 - p ≤ t ∧ t ≤ p*q

theorem gap (h1 : H1) (h2 : H2) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ∃ t : ℕ, t.Prime ∧ p^2 - p ≤ t ∧ t ≤ p*q := by
  by_cases he : p = 2
  · subst p
    exact ⟨2, by norm_num, by norm_num, by omega⟩
  have := hp.two_le
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two he
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  by_cases ht : q = p+2
  · rw [ht] at hq ⊢
    exact h1 p hp hq
  · exact h2 p q hp hq (by omega)

/-- With no change of signature the first forced excess valuation must
lie past the progression. Both the index and modulus are multiples of p. -/
private theorem ceiling {p k s d n : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hps : p ∣ s) (hcop : Nat.Coprime s d)
    (hmax : ∀ q ∈ s.primeFactors, s.factorization q ≤ k)
    (hall : ∀ i < n, signature (s+i*d) = signature s) :
    n ≤ p^(k+1)-p := by
  let M := p^(k+1)
  have hM : 0 < M := pow_pos hp.pos _
  have : NeZero M := ⟨hM.ne'⟩
  have hpd := Nat.Coprime.of_dvd_left hps hcop
  let u := ZMod.unitOfCoprime d (show Nat.Coprime d M from hpd.symm.pow_right _)
  let z : ZMod M := -(s : ZMod M) * (↑(u⁻¹) : ZMod M)
  let i := z.val
  have hi : i < M := ZMod.val_lt z
  have hm : M ∣ s+i*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, show (i : ZMod M) = z from ZMod.natCast_zmod_val z]
    change (s : ZMod M) + -(s : ZMod M) * (↑(u⁻¹) : ZMod M) * (u : ZMod M) = 0
    simp [mul_assoc]
  have hpM : p ∣ M := dvd_pow_self p (by omega)
  have hpx := hpM.trans hm
  have hpi : p ∣ i := hpd.dvd_of_dvd_mul_right ((Nat.dvd_add_iff_right hps).mpr hpx)
  have hle := Nat.le_of_dvd (show 0 < M - i by omega) (Nat.dvd_sub hpM hpi)
  change n ≤ M-p
  by_contra! hbad
  have hx : s+i*d ≠ 0 := by omega
  have he := hall i (by omega)
  have hmemb : (s+i*d).factorization p ∈ signature (s+i*d) :=
    Multiset.mem_map.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpx,hx⟩, rfl⟩
  rw [he] at hmemb
  obtain ⟨q,hq,heq⟩ := Multiset.mem_map.mp hmemb
  have := hmax q hq
  have hh : k+1 ≤ (s+i*d).factorization p :=
    (hp.pow_dvd_iff_le_factorization hx).mp hm
  change s.factorization q = (s+i*d).factorization p at heq
  omega

/-- Two specified distinct prime divisors use up the whole support. There
are only two ways to assign the two exponents to these divisors. -/
private theorem rigid {p q k y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hk : 2 ≤ k) (hy : 0 < y) (hp' : p ∣ y) (hq' : q ∣ y)
    (he : signature y = signature (p^k*q)) : y = p^k*q ∨ y = p*q^k := by
  have hfac : (p^k*q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
        Nat.primeFactors_prime_pow (by omega) hp, hq.primeFactors]
    simp
  have hsub : {p, q} ⊆ y.primeFactors := by
    simp [Finset.insert_subset_iff, hp, hq, hp', hq', hy.ne']
  have hcard : y.primeFactors.card = ({p, q} : Finset ℕ).card := by
    simpa only [signature, Multiset.card_map, hfac, Finset.card] using congrArg Multiset.card he
  have hset := (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hprod : p ^ y.factorization p * q ^ y.factorization q = y := by
    simpa [hset, hne] using (Nat.prod_primeFactors_pow_factorization hy.ne').symm
  have hvalues : (p^k*q).factorization =
      Finsupp.single p k + Finsupp.single q 1 := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
        hp.factorization_pow, hq.factorization]
  have hsum : y.factorization p + y.factorization q = k + 1 := by
    have hh := congrArg Multiset.sum he
    change (∑ j ∈ y.primeFactors, y.factorization j) =
      ∑ j ∈ (p^k*q).primeFactors, (p^k*q).factorization j at hh
    simpa [hset, hfac, hvalues, hne, hne.symm] using hh
  have hmem : y.factorization p ∈ signature (p^k*q) := by
    rw [← he, signature, Multiset.mem_map]
    exact ⟨p, by simp [hset], rfl⟩
  have hor : y.factorization p = k ∨ y.factorization p = 1 := by
    simp [signature, hfac, hvalues, hne, hne.symm] at hmem
    omega
  rcases hor with h | h
  · left
    have : y.factorization q = 1 := by omega
    simpa [h, this] using hprod.symm
  · right
    have : y.factorization q = k := by omega
    simpa [h, this] using hprod.symm

/-- For sufficiently many terms, two different terms after the start
would both need to have the swapped exponents. -/
private theorem pairs {p q k s d n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hk : 2 ≤ k) (he : s = p^k*q)
    (hd : 0 < d) (hn : 2*(p*q) < n)
    (hall : ∀ i < n, signature (s+i*d) = signature s) : False := by
  have hpos := Nat.mul_pos hp.pos hq.pos
  have force : ∀ i < n, 0 < i → p*q ∣ i → s+i*d = p*q^k := by
    intro i hi hit hdiv
    have hlt := Nat.mul_pos hit hd
    have hp' : p ∣ s+i*d := dvd_add
      (by rw [he]; exact (dvd_pow_self p (by omega)).trans (dvd_mul_right _ _))
      ((dvd_mul_right p q).trans (hdiv.trans (dvd_mul_right i d)))
    have hq' : q ∣ s+i*d := dvd_add (by rw [he]; exact dvd_mul_left _ _)
      ((dvd_mul_left q p).trans (hdiv.trans (dvd_mul_right i d)))
    have heq := hall i hi
    have hsig : signature (s+i*d) = signature (p^k*q) := heq.trans (congrArg signature he)
    rcases rigid hp hq hne hk (by omega) hp' hq' hsig with hbad | hgood
    · omega
    · exact hgood
  have ha := force (p*q) (by omega) hpos (dvd_refl _)
  have hb := force (2*(p*q)) hn (by omega) (dvd_mul_left _ _)
  have := Nat.mul_lt_mul_of_pos_right (show p*q < 2*(p*q) by omega) hd
  omega

/-- Unconditionally, the only possible exceptional starts are squarefree
semiprimes. Their smaller prime bounds the length of the progression. -/
theorem exceptional_start {n s d : ℕ} (hn : 1 < n) (hns : n ≤ s)
    (hg : s < leastPrimeGe n) (hc : ¬ IsPrimePow s) (hd : 0 < d)
    (hcop : Nat.Coprime s d)
    (hall : ∀ i < n, signature (s+i*d) = signature s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ s = p*q ∧ n ≤ p^2-p := by
  have hs : 1 < s := by omega
  have hs0 : s ≠ 0 := by omega
  have noPrime : ∀ t : ℕ, t.Prime → n ≤ t → s < t := by
    intro t ht hnt
    exact hg.trans_le (Nat.sInf_le (s := {t : ℕ | t.Prime ∧ n ≤ t}) ⟨ht, hnt⟩)
  obtain ⟨b, hb, hnb, hbn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hber : s < 2*n := (noPrime b hb hnb.le).trans_le hbn
  have hnon := Nat.nonempty_primeFactors.mpr hs
  have hcard : 1 < s.primeFactors.card := by
    have := Finset.card_pos.mpr hnon
    have : s.primeFactors.card ≠ 1 := fun h => hc (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
    omega
  obtain ⟨p,hpm,hmax⟩ := s.primeFactors.exists_max_image (fun p => s.factorization p) hnon
  obtain ⟨q,hqm,hqp⟩ := Finset.exists_mem_ne hcard p
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hps := Nat.dvd_of_mem_primeFactors hpm
  have hqs := Nat.dvd_of_mem_primeFactors hqm
  generalize hkdef : s.factorization p = k at hmax
  have hk : 1 ≤ k := hkdef ▸ (hp.dvd_iff_one_le_factorization hs0).mp hps
  have hpks : p^k ∣ s := (hp.pow_dvd_iff_le_factorization hs0).mpr hkdef.ge
  have hprod : p^k*q ∣ s :=
    (((Nat.coprime_primes hp hq).mpr hqp.symm).pow_left k).mul_dvd_of_dvd_of_dvd hpks hqs
  have hlo : p^k*q ≤ s := Nat.le_of_dvd (by omega) hprod
  have hn1 : n ≤ p^(k+1)-p := ceiling hp (by omega) hps hcop hmax hall
  have hn2 : n ≤ q^(k+1)-q := ceiling hq (by omega) hqs hcop hmax hall
  have hnprod : n ≤ p^k*q := by
    rcases le_total p q with h | h
    · rw [pow_succ] at hn1
      have := Nat.mul_le_mul_left (p^k) h
      omega
    · rw [pow_succ] at hn2
      have := Nat.mul_le_mul_right q (Nat.pow_le_pow_left h k)
      omega
  have he : s = p^k*q := by
    obtain ⟨m,hm⟩ := hprod
    by_cases hm2 : 2 ≤ m
    · have := Nat.mul_le_mul_left (p^k*q) hm2
      omega
    have hm0 : m ≠ 0 := by rintro rfl; exact hs0 hm
    rw [show m = 1 by omega, mul_one] at hm
    exact hm
  by_cases hk1 : k = 1
  · rw [hk1, pow_one] at he
    rw [hk1] at hn1 hn2
    rcases lt_or_gt_of_ne hqp with h | h
    · exact ⟨q,p,hq,hp,h,he.trans (mul_comm p q),hn2⟩
    · exact ⟨p,q,hp,hq,h,he,hn1⟩
  exfalso
  have hk2 : 2 ≤ k := by omega
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  by_cases hsmall : p < 4 ∧ k = 2
  · rcases hsmall with ⟨hp4, hk'⟩
    rw [hk'] at he hn1 hn2
    interval_cases p
    · norm_num at hn1 he
      omega
    · norm_num at hn1 he
      by_cases hq' : q = 2
      · rw [hq'] at hn2
        norm_num at hn2
        omega
      have := noPrime 29 (by norm_num) (by omega)
      omega
  have hpow : 4*p ≤ p^k := by
    by_cases hp4 : 4 ≤ p
    · calc
        4*p ≤ p^2 := by nlinarith
        _ ≤ p^k := Nat.pow_le_pow_right hp.pos hk2
    · have := Nat.mul_le_mul_right p (show 4 ≤ p^2 by nlinarith)
      rw [← pow_succ] at this
      exact this.trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hbig := Nat.mul_le_mul_right q hpow
  rw [mul_assoc] at hbig
  exact pairs hp hq hqp.symm hk2 he hd (by omega) hall

/-- Legendre at prime arguments alone suffices for the composite branch. -/
theorem of_legendre_at_primes
    (h : ∀ p : ℕ, p.Prime → ∃ t : ℕ, t.Prime ∧ p^2 < t ∧ t < (p+1)^2) :
    OMA.R_oeis_a113459_R2.H2 := by
  intro n s d hn hns hg hc hd hcop
  by_contra! hall
  obtain ⟨p,q,hp,hq,hlt,he,hbound⟩ := exceptional_start hn hns hg hc hd hcop hall
  by_cases hp' : p = 2
  · rw [hp'] at hbound
    have hh : leastPrimeGe n ≤ 2 := Nat.sInf_le ⟨Nat.prime_two, by omega⟩
    omega
  have hp2 := hp.two_le
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp'
  obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
  have hh := Nat.mul_le_mul_left p (show p+2 ≤ q by omega)
  obtain ⟨t,ht,hlo,hhi⟩ := h p hp
  have hupper : leastPrimeGe n ≤ t := Nat.sInf_le ⟨ht, by omega⟩
  rw [show (p+1)^2 = p*(p+2)+1 by ring] at hhi
  omega

theorem main : H1 → H2 → OMA.R_oeis_a113459_R2.H2 := by
  intro h1 h2 n s d hn hns hg hc hd hcop
  by_contra! hall
  obtain ⟨p,q,hp,hq,hlt,he,hbound⟩ := exceptional_start hn hns hg hc hd hcop hall
  obtain ⟨t,ht,hlo,hhi⟩ := gap h1 h2 hp hq hlt
  have hh : leastPrimeGe n ≤ t := Nat.sInf_le ⟨ht, hbound.trans hlo⟩
  omega

end OMA.R_oeis_a113459_R2_H2_R1
