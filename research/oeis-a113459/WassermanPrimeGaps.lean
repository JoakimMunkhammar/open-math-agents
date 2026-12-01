import OMAStatements.S_oeis_a113459
import Mathlib

/-!
# Prime-signature progressions and primes between squares

For Wasserman's OEIS A113459, a progression beginning strictly below the
next prime would give an explicit interval between consecutive squares
without a prime. The closing theorem deduces A113459 from the stated
forms of Dickson's and Legendre's conjectures.

The baseline reduction is included from lefttosolve2/open-math-agents PR
171952, commit 1fde6f0b1d01405e97a827ddee22f94ad6f5695c. It builds on
the statement by @poyih and the desk arguments by @thejaytang.
-/

/-! Separate prime progressions with prescribed first term from composite
starts in a prime gap. A start sharing a factor with the common difference
forces a proper multiple of the start to appear too soon. -/
-- uses note #609220
-- The proper-multiple obstruction and prime-start argument were recorded
-- by @thejaytang in desk notes #609220 and #609343.
namespace OMA.R_oeis_a113459_R2

open OMA.S_oeis_a113459
open ArithmeticFunction

/-- A prime progression of length p starting at p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ d : ℕ, 0 < d ∧
  ∀ i < p, (p + i * d).Prime

/-- In the gap from n to the next prime, every coprime progression
starting at an integer with at least two distinct prime factors changes
signature within its first n terms. -/
def H2 : Prop := ∀ n s d : ℕ, 1 < n → n ≤ s → s < leastPrimeGe n →
  ¬ IsPrimePow s → 0 < d → Nat.Coprime s d →
  ∃ i < n, signature (s + i * d) ≠ signature s

theorem sum_signature (a : ℕ) : (signature a).sum = cardFactors a := by
  rw [cardFactors_eq_sum_factorization]
  rfl

theorem signature_proper_multiple {s u : ℕ} (hs : 0 < s) (hu : 1 < u) :
    signature (s * u) ≠ signature s := by
  intro h
  have hsum := congrArg Multiset.sum h
  rw [sum_signature, sum_signature, cardFactors_mul (by omega) (by omega)] at hsum
  have := cardFactors_pos_iff_one_lt.mpr hu
  omega

theorem length_le_start {s d n : ℕ} (hs : 0 < s) (hd : 0 < d)
    (h : ∀ i < n, signature (s + i*d) = signature s) : n ≤ s := by
  by_contra! hlt
  have hbad := h s hlt
  rw [show s + s*d = s*(1+d) by ring] at hbad
  exact signature_proper_multiple hs (by omega) hbad

theorem step_coprime {s d n : ℕ} (hs : 0 < s) (hd : 0 < d) (hlt : s < 2*n)
    (h : ∀ i < n, signature (s + i*d) = signature s) : Nat.Coprime s d := by
  by_contra hn
  have hg : 2 ≤ s.gcd d := by
    change ¬ s.gcd d = 1 at hn
    have := Nat.gcd_pos_of_pos_left d hs
    omega
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left s d
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right s d
  have hb' : b < n := by
    have := Nat.mul_le_mul_right b hg
    omega
  have hc' : c ≠ 0 := by rintro rfl; simp at hc; omega
  have he : s + b * d = s * (1+c) := by
    calc s + b * d = s + b * (s.gcd d * c) := by rw [← hc]
         _ = s + (s.gcd d * b) * c := by ring
         _ = s * (1+c) := by rw [← hb]; ring
  exact signature_proper_multiple hs (by omega) (he ▸ h b hb')

/-- A progression with a prime-power start cannot run beyond its base prime:
its term at that index has the same prime support only if it repeats the start. -/
theorem base_bound {p k n d : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hd : 0 < d)
    (h : ∀ i < n, signature (p^k + i*d) = signature (p^k)) : n ≤ p := by
  by_contra! hpn
  let x := p^k + p*d
  have he : signature x = signature (p^k) := h p hpn
  have hone : x.primeFactors.card = 1 := by
    have hc := congrArg Multiset.card he
    simpa [signature, Nat.primeFactors_prime_pow hk hp] using hc
  obtain ⟨q, j, hq, _, hj⟩ := (isPrimePow_nat_iff x).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hone)
  have hdiv : p ∣ x := dvd_add (dvd_pow_self p hk) (dvd_mul_right p d)
  rw [← hj] at hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv)
  subst q
  have hs := congrArg Multiset.sum he
  rw [sum_signature, sum_signature, ← hj, cardFactors_apply_prime_pow hp, cardFactors_apply_prime_pow hp] at hs
  rw [hs] at hj
  dsimp [x] at hj
  have := Nat.mul_pos hp.pos hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113459.main := by
  intro hPrime hComposite n hn
  let p := leastPrimeGe n
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hmem : p.Prime ∧ n ≤ p := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨q, hq, hnq.le⟩
  have hpq : p ≤ q := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hq, hnq.le⟩
  obtain ⟨d, hd, hap⟩ := hPrime p hmem.1
  have hstart : Begins n p := by
    refine ⟨hmem.1.one_le, d, hd, fun i hi => ?_⟩
    simp [signature, (hap i (hi.trans_le hmem.2)).primeFactors, hmem.1.primeFactors,
      (hap i (hi.trans_le hmem.2)).factorization_self, hmem.1.factorization_self]
  apply le_antisymm (Nat.sInf_le hstart)
  apply le_csInf ⟨p, hstart⟩
  rintro s ⟨hs, e, he, hall⟩
  by_contra! hlt
  have hsn := length_le_start hs he hall
  have hnot : ¬ IsPrimePow s := by
    intro hpow
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hpow
    have hb := base_bound hq hk.ne' he hall
    have hqp : p ≤ q := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hq, hb⟩
    have hpw := Nat.le_of_dvd (pow_pos hq.pos k) (dvd_pow_self q hk.ne')
    omega
  have cop := step_coprime hs he (show s < 2*n by omega) hall
  obtain ⟨i, hi, hdiff⟩ := hComposite n s e hn hsn hlt hnot he cop
  exact hdiff (hall i hi)

end OMA.R_oeis_a113459_R2


/-! A square-divisibility obstruction for Wasserman's conjecture (OEIS A113459).
In a block of at least p² terms with step coprime to p, a squarefree
signature cannot persist. In particular this rules out every squarefree
start having three or more prime factors in the gap before the next prime. -/

namespace A113459Squarefree

open OMA.S_oeis_a113459

/-- A complete block of residues modulo a prime power contains a term whose
prime exponent exceeds every exponent allowed by the starting signature. -/
theorem changes_of_small_prime_power {s d n p e : ℕ} (hs : 0 < s) (hp : p.Prime)
    (hcop : d.Coprime p) (hsize : p ^ (e + 1) ≤ n)
    (hbound : ∀ q, s.factorization q ≤ e) :
    ∃ i < n, signature (s + i * d) ≠ signature s := by
  let m := p ^ (e + 1)
  have hm : 0 < m := pow_pos hp.pos _
  let _ : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := -(s : ZMod m) * (d : ZMod m)⁻¹
  have hinv : (d : ZMod m)⁻¹ * d = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one _ (hcop.pow_right _)]
  have hdvd : m ∣ s + x.val * d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [x]
    rw [mul_assoc, hinv, mul_one, add_neg_cancel]
  let t := s + x.val * d
  have ht : t ≠ 0 := by dsimp [t]; omega
  have hexp : e + 1 ≤ t.factorization p := (hp.pow_dvd_iff_le_factorization ht).mp hdvd
  have hmem : t.factorization p ∈ signature t := by
    apply Multiset.mem_map.mpr
    exact ⟨p, hp.mem_primeFactors ((dvd_pow_self p (Nat.succ_ne_zero _)).trans hdvd) ht, rfl⟩
  refine ⟨x.val, x.val_lt.trans_le hsize, ?_⟩
  intro heq
  change signature t = signature s at heq
  rw [heq] at hmem
  obtain ⟨q, _, he⟩ := Multiset.mem_map.mp hmem
  have hle := hbound q
  change s.factorization q = t.factorization p at he
  omega

open ArithmeticFunction

/-- Two prime factors of slack compared with the total number of
prime factors force a change before a composite starter can beat the next prime. -/
theorem changes_of_exponent_slack {s d n e : ℕ} (hn : 1 < n) (hns : n ≤ s)
    (hgap : s < leastPrimeGe n) (hcop : s.Coprime d)
    (hbound : ∀ q, s.factorization q ≤ e) (hslack : e + 2 ≤ cardFactors s) :
    ∃ i < n, signature (s + i * d) ≠ signature s := by
  let p := s.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p ^ (cardFactors s) ≤ s := by
    calc
      p ^ (cardFactors s) ≤ s.primeFactorsList.prod := by
        rw [cardFactors_apply]
        exact List.pow_card_le_prod _ _ (fun q hq ↦
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
            (Nat.dvd_of_mem_primeFactorsList hq))
      _ = s := Nat.prod_primeFactorsList (by omega)
  have hpow := (Nat.pow_le_pow_right hp.pos hslack).trans he
  obtain ⟨q, hq, hnq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hleast : leastPrimeGe n ≤ q := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hq, hnq.le⟩
  have hm := Nat.mul_le_mul_left (p ^ (e+1)) hp.two_le
  rw [show e+2=(e+1)+1 by omega, pow_succ] at hpow
  have hlen : p ^ (e+1) ≤ n := by omega
  exact changes_of_small_prime_power (by omega) hp
    (Nat.Coprime.of_dvd_left (Nat.minFac_dvd s) hcop).symm hlen hbound

/-- With three distinct prime factors, erasing any prime from the
factorization leaves at least two other exponents, both positive. -/
theorem changes_of_three_factors {n s d : ℕ} (hn : 1 < n) (hns : n ≤ s)
    (hgap : s < leastPrimeGe n) (hcard : 3 ≤ s.primeFactors.card) (hcop : s.Coprime d) :
    ∃ i < n, signature (s + i * d) ≠ signature s := by
  have hsum : cardFactors s = ∑ q ∈ s.primeFactors, s.factorization q := by
    rw [cardFactors_eq_sum_factorization]; rfl
  have hpos : ∀ q ∈ s.primeFactors, 1 ≤ s.factorization q := by
    intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hq)
  have hcount : s.primeFactors.card ≤ cardFactors s := by
    simpa [hsum] using (Finset.sum_le_sum (f := fun _ ↦ 1) hpos)
  apply changes_of_exponent_slack hn hns hgap hcop (e := cardFactors s - 2)
  · intro q
    by_cases hq : q ∈ s.primeFactors
    · have hrest : (s.primeFactors.erase q).card ≤
          ∑ r ∈ s.primeFactors.erase q, s.factorization r := by
        simpa using (Finset.sum_le_sum (s := s.primeFactors.erase q) (f := fun _ ↦ (1 : ℕ))
          (g := fun r ↦ s.factorization r) (fun r hr ↦ hpos r (Finset.mem_of_mem_erase hr)))
      rw [Finset.card_erase_of_mem hq] at hrest
      have htwo : 2 ≤ s.primeFactors.card - 1 := by omega
      have sum_bound := Nat.add_le_add_right (htwo.trans hrest) (s.factorization q)
      rw [Finset.sum_erase_add _ _ hq, ← hsum] at sum_bound
      omega
    · have hz : s.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact hq
      omega
  · omega

/-- The only mixed starts compatible with an unchanged signature in the
prime gap are a prime power times one further prime to the first power. -/
theorem shape_of_constant_signature {n s d : ℕ} (hn : 1 < n) (hns : n ≤ s)
    (hgap : s < leastPrimeGe n) (hnpow : ¬ IsPrimePow s) (hcop : s.Coprime d)
    (hall : ∀ i < n, signature (s + i * d) = signature s) :
    ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ s = p^a*q := by
  have hcard : s.primeFactors.card = 2 := by
    have hpos := (Nat.nonempty_primeFactors.mpr (show 1 < s by omega)).card_pos
    have hne : s.primeFactors.card ≠ 1 := fun h ↦ hnpow (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
    by_contra ht
    obtain ⟨i, hi, hbad⟩ := changes_of_three_factors hn hns hgap (by omega) hcop
    exact hbad (hall i hi)
  obtain ⟨p, q, hpq, hsupport⟩ := Finset.card_eq_two.mp hcard
  have hpm : p ∈ s.primeFactors := by simp [hsupport]
  have hqm : q ∈ s.primeFactors := by simp [hsupport]
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hp' := hp.factorization_pos_of_dvd (by omega : s ≠ 0) (Nat.dvd_of_mem_primeFactors hpm)
  have hq' := hq.factorization_pos_of_dvd (by omega : s ≠ 0) (Nat.dvd_of_mem_primeFactors hqm)
  have hmul : s = p^(s.factorization p) * q^(s.factorization q) := by
    have hf := Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0)
    change (∏ r ∈ s.primeFactors, r^(s.factorization r)) = s at hf
    simpa [hsupport, hpq] using hf.symm
  by_cases hp1 : s.factorization p = 1
  · exact ⟨q, p, s.factorization q, hq, hp, hpq.symm, hq', by simpa [hp1,mul_comm] using hmul⟩
  by_cases hq1 : s.factorization q = 1
  · exact ⟨p, q, s.factorization p, hp, hq, hpq, hp', by simpa [hq1] using hmul⟩
  have hsum : cardFactors s = s.factorization p + s.factorization q := by
    rw [cardFactors_eq_sum_factorization]
    change (∑ r ∈ s.primeFactors, s.factorization r) = _
    simp [hsupport, hpq]
  have hmax : ∀ r, s.factorization r ≤ max (s.factorization p) (s.factorization q) := by
    intro r
    by_cases hr : r ∈ s.primeFactors
    · rw [hsupport] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp
    · have hz := Finsupp.notMem_support_iff.mp (show r ∉ s.factorization.support from hr)
      simp [hz]
  obtain ⟨i, hi, hbad⟩ := changes_of_exponent_slack hn hns hgap hcop hmax (by omega)
  exact (hbad (hall i hi)).elim

end A113459Squarefree


namespace PrimeSignatureWindow

open OMA.S_oeis_a113459

/-- At index p^j the new term has valuation exactly j whenever the start
is divisible by p^(j+1) and the step is coprime to the start. -/
theorem exponent_at_index {s d p j : ℕ} (hs : 0 < s) (hp : p.Prime)
    (hj : 0 < j) (hdiv : p^(j+1) ∣ s) (hc : Nat.Coprime s d) :
    j ∈ signature (s + p^j * d) := by
  obtain ⟨u, rfl⟩ := hdiv
  have hp0 := hp.ne_zero
  have hpu : p ∣ p^(j+1) * u := (dvd_pow_self p (by omega : j+1 ≠ 0)).trans (dvd_mul_right _ _)
  have hpd : ¬ p ∣ d := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpu h hc
  have ht : 0 < p*u+d := by
    have hu : u ≠ 0 := by rintro rfl; simp at hs
    positivity
  have he : p^(j+1)*u + p^j*d = p^j*(p*u+d) := by rw [pow_succ]; ring
  rw [he]
  have hv : (p^j*(p*u+d)).factorization p = j := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp0) ht.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_remainder u hpd, add_zero]
  apply Multiset.mem_map.mpr
  refine ⟨p, ?_, hv⟩
  apply Nat.mem_primeFactors.mpr
  exact ⟨hp, (dvd_pow_self p hj.ne').trans (dvd_mul_right _ _), Nat.mul_ne_zero (pow_ne_zero _ hp0) ht.ne'⟩

/-- Every positive exponent strictly below a valuation of the start must occur
in its signature if s < 2n and the progression has constant signature. -/
theorem exponent_downward {s d n p j : ℕ} (hs : 0 < s) (hwindow : s < 2*n)
    (hp : p.Prime) (hj : 0 < j) (hdiv : p^(j+1) ∣ s) (hc : Nat.Coprime s d)
    (hall : ∀ i < n, signature (s+i*d) = signature s) : j ∈ signature s := by
  have hle : 2*p^j ≤ s := calc
    2*p^j ≤ p*p^j := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(j+1) := by rw [pow_succ, mul_comm]
    _ ≤ s := Nat.le_of_dvd hs hdiv
  rw [← hall (p^j) (by omega)]
  exact exponent_at_index hs hp hj hdiv hc

/-- For a start p^M q with M ≥ 3 the index p² exhibits a changed signature. -/
theorem mixed_large_exponent {p q M n d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (_hpq : p ≠ q) (hM : 3 ≤ M) (hwindow : p^M*q < 2*n)
    (hc : Nat.Coprime (p^M*q) d) :
    p^2 < n ∧ signature (p^M*q + p^2*d) ≠ signature (p^M*q) := by
  have hs : 0 < p^M*q := Nat.mul_pos (pow_pos hp.pos _) hq.pos
  have hdiv : p^(2+1) ∣ p^M*q :=
    (pow_dvd_pow p hM).trans (dvd_mul_right _ _)
  have hb : 2*p^2 ≤ p^M*q := calc
    2*p^2 ≤ p*p^2 := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(2+1) := by ring
    _ ≤ p^M*q := Nat.le_of_dvd hs hdiv
  refine ⟨by omega, ?_⟩
  intro heq
  have hmem := exponent_at_index hs hp (by decide : 0 < 2) hdiv hc
  rw [heq] at hmem
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp hmem
  simp only [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    Finsupp.add_apply, hp.factorization_pow, hq.factorization, Finsupp.single_apply] at hr
  split_ifs at hr <;> omega

end PrimeSignatureWindow



namespace A113459Mixed
open OMA.S_oeis_a113459 ArithmeticFunction

private theorem sum_signature (a : ℕ) : (signature a).sum = cardFactors a := by
  rw [cardFactors_eq_sum_factorization]
  rfl

/-- Among multiples p*q*t with the signature of p²q, only t = p or t = q is possible. -/
theorem cofactor_eq {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ht : 0 < t) (h : signature (p*q*t) = signature (p^2*q)) : t = p ∨ t = q := by
  have hpq0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hs := congrArg Multiset.sum h
  rw [sum_signature, sum_signature, cardFactors_mul hpq0 ht.ne',
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq, cardFactors_apply_prime_pow hp] at hs
  have ht' : t.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
  by_contra! hne
  have hc := congrArg Multiset.card h
  have hc' : (p*q*t).primeFactors.card = (p^2*q).primeFactors.card := by
    simpa [signature] using hc
  rw [Nat.primeFactors_mul hpq0 ht.ne', Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp, hp.primeFactors, hq.primeFactors,
    ht'.primeFactors] at hc'
  simp [hpq, hne.1.symm, hne.2.symm] at hc'

/-- Terms at positions p*q and 2*p*q force two distinct larger cofactors. -/
theorem changes_of_two_multiples {p q d n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hd : 0 < d) (hlen : 2*(p*q) < n) :
    ∃ i < n, signature (p^2*q+i*d) ≠ signature (p^2*q) := by
  by_contra! hall
  have h1 := hall (p*q) (by omega)
  have h2 := hall (2*(p*q)) hlen
  rw [show p^2*q+p*q*d=p*q*(p+d) by ring] at h1
  rw [show p^2*q+2*(p*q)*d=p*q*(p+2*d) by ring] at h2
  obtain h1 | h1 := cofactor_eq hp hq hpq (by omega) h1 <;>
    obtain h2 | h2 := cofactor_eq hp hq hpq (by omega) h2 <;> omega

theorem changes_for_large_repeated_prime {p q d n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hd : 0 < d) (hlarge : 5 ≤ p) (hn : 1 < n)
    (hgap : p^2*q < leastPrimeGe n) :
    ∃ i < n, signature (p^2*q+i*d) ≠ signature (p^2*q) := by
  obtain ⟨r, hr, hnr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hleast : leastPrimeGe n ≤ r := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hr, hnr.le⟩
  have hsize := Nat.mul_le_mul_right (p*q) hlarge
  rw [show p*(p*q)=p^2*q by ring] at hsize
  exact changes_of_two_multiples hp hq hpq hd (by omega)

end A113459Mixed


namespace PrimeSignatureProgressions

open OMA.S_oeis_a113459

/-- Each prime at or below a putative start in the prime gap lies below the length. -/
theorem prime_lt_length {r s n : ℕ} (hr : r.Prime) (hrs : r ≤ s)
    (hgap : s < leastPrimeGe n) : r < n := by
  by_contra! hnr
  have hle : leastPrimeGe n ≤ r :=
    Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ q}) ⟨hr, hnr⟩
  omega

/-- At the two smallest repeated primes, either a full block modulo the cube
fits in the progression or both positive multiples of the radical fit. -/
theorem small_prime_cutoffs {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hsmall : p ≤ 3) (hgap : p^2*q < leastPrimeGe n) :
    p^3 ≤ n ∨ 2*p*q < n := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
  · have hq3 : 3 ≤ q := by omega
    have := prime_lt_length (r := 11) (by decide)
      (show 11 ≤ 2^2*q by norm_num; omega) hgap
    left; norm_num; omega
  · by_cases eq : q = 2
    · subst q
      have := prime_lt_length (r := 17) (by decide)
        (show 17 ≤ 3^2*2 by decide) hgap
      right; norm_num; omega
    · have hq4 : 4 ≤ q := by omega
      have := prime_lt_length (r := 29) (by decide)
        (show 29 ≤ 3^2*q by norm_num; omega) hgap
      left; norm_num; omega

/-- All factorization exponents of a mixed square-prime product are at most two. -/
theorem square_prime_factorization_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (r : ℕ) : (p^2*q).factorization r ≤ 2 := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    hp.factorization_pow, hq.factorization, Finsupp.add_apply]
  by_cases h : r = p
  · subst r
    simp [hne]
  · by_cases h' : r = q
    · subst r
      simp [Ne.symm hne]
    · simp [h, h']


end PrimeSignatureProgressions

namespace PrimeSignatureProgressions

open OMA.S_oeis_a113459

/-- Eliminate every mixed start with one exponent two and another one. -/
theorem changes_of_square_times_prime {p q d n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : 0 < d) (hn : 1 < n) (hgap : p^2*q < leastPrimeGe n)
    (hcop : (p^2*q).Coprime d) :
    ∃ i < n, signature (p^2*q+i*d) ≠ signature (p^2*q) := by
  by_cases hsmall : p ≤ 3
  · rcases small_prime_cutoffs hp hq hne hsmall hgap with hcube | htwo
    · have hdiv : p ∣ p^2*q := dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) q
      exact A113459Squarefree.changes_of_small_prime_power (e := 2)
        (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hp
        (Nat.Coprime.of_dvd_left hdiv hcop).symm hcube
        (square_prime_factorization_le_two hp hq hne)
    · apply A113459Mixed.changes_of_two_multiples hp hq hne hd
      simpa only [Nat.mul_assoc] using htwo
  · have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    exact A113459Mixed.changes_for_large_repeated_prime hp hq hne hd (by omega) hn hgap

end PrimeSignatureProgressions

namespace WassermanBridge

open OMA.S_oeis_a113459

/-- An uncancelled composite competitor for the least-start problem must be a
product of two different primes. The smaller prime's square lies above n. -/
theorem semiprime_only {n s d : ℕ} (hn : 1 < n) (hns : n ≤ s)
    (hgap : s < leastPrimeGe n) (hnpow : ¬ IsPrimePow s) (hd : 0 < d)
    (hcop : s.Coprime d) (hall : ∀ i < n, signature (s + i*d) = signature s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ s = p*q ∧ n < p^2 := by
  obtain ⟨p,q,a,hp,hq,hpq,ha,rfl⟩ :=
    A113459Squarefree.shape_of_constant_signature hn hns hgap hnpow hcop hall
  obtain ⟨t, ht, hnt, ht2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hleast : leastPrimeGe n ≤ t :=
    Nat.sInf_le (s := {u : ℕ | u.Prime ∧ n ≤ u}) ⟨ht, hnt.le⟩
  have ha1 : a = 1 := by
    by_contra he
    by_cases htwo : a = 2
    · subst a
      obtain ⟨i,hi,hbad⟩ := PrimeSignatureProgressions.changes_of_square_times_prime hp hq hpq hd hn hgap hcop
      exact hbad (hall i hi)
    · obtain ⟨hi,hbad⟩ := PrimeSignatureWindow.mixed_large_exponent hp hq hpq
          (show 3 ≤ a by omega) (show p^a*q < 2*n by omega) hcop
      exact hbad (hall _ hi)
  subst a
  simp only [pow_one] at hall hcop ⊢
  have short {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (hne : u ≠ v)
      (hs : p*q = u*v) : n < u^2 := by
    by_contra! hlen
    have hc := hs ▸ hcop
    have ub : ∀ r : ℕ, (u*v).factorization r ≤ 1 := by
      intro r
      rw [Nat.factorization_mul hu.ne_zero hv.ne_zero, Finsupp.add_apply,
        hu.factorization, hv.factorization, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega
    obtain ⟨i,hi,hbad⟩ := A113459Squarefree.changes_of_small_prime_power
      (Nat.mul_pos hu.pos hv.pos) hu
      (Nat.Coprime.of_dvd_left (dvd_mul_right u v) hc).symm hlen ub
    exact hbad (hs ▸ hall i hi)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ⟨p,q,hp,hq,h,rfl,short hp hq hpq rfl⟩
  · exact ⟨q,p,hq,hp,h,Nat.mul_comm _ _,short hq hp hpq.symm (Nat.mul_comm _ _)⟩

end WassermanBridge


/-!
# The prime-start hypothesis for OEIS A113459 under Dickson's conjecture

The local residue choices for this family were given by @thejaytang in
Left to Solve desk note #609343. Dickson's conjecture is an explicit premise.
-/
namespace PrimeStartDickson

/-- For every prime there is a parameter where all forms avoid zero modulo that prime. -/
def Admissible {t : ℕ} (a b : Fin t → ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ d : ℕ, ∀ i, ¬ ℓ ∣ b i + a i * d

/-- Dickson's conjecture for finite systems of positive slopes and natural
constant terms, expressed by simultaneous prime values above every bound. -/
def Dickson : Prop :=
  ∀ (t : ℕ) (a b : Fin t → ℕ), (∀ i, 0 < a i) → Admissible a b →
    ∀ B : ℕ, ∃ d > B, ∀ i, (b i + a i * d).Prime

/-- The nonconstant forms p+i*d with 1 ≤ i < p are locally admissible. -/
theorem admissible_prime_start {p : ℕ} (hp : p.Prime) :
    Admissible (fun i : Fin (p - 1) ↦ i.val + 1) (fun _ ↦ p) := by
  intro ℓ hℓ
  by_cases he : ℓ = p
  · subst ℓ
    refine ⟨1, ?_⟩
    intro i hdvd
    have hdiv : p ∣ i.val + 1 := by simpa using hdvd
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ i.val) hdiv
    have := i.isLt
    omega
  · refine ⟨0, ?_⟩
    intro i hdvd
    exact he ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (by simpa using hdvd))

theorem unbounded_prime_steps (hD : Dickson) {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∃ d > B, ∀ i < p, (p + i * d).Prime := by
  obtain ⟨d, hd, hprime⟩ := hD (p - 1) (fun i ↦ i.val + 1) (fun _ ↦ p)
    (fun i ↦ Nat.zero_lt_succ i.val) (admissible_prime_start hp) B
  refine ⟨d, hd, ?_⟩
  intro i hi
  cases i with
  | zero => simpa using hp
  | succ j =>
    have hj : j < p - 1 := by omega
    exact hprime ⟨j, hj⟩

/-- This targets the H1 definition in the submitted reduction. -/
theorem H1_of_Dickson (hD : Dickson) : OMA.R_oeis_a113459_R2.H1 :=
  fun _ hp ↦ unbounded_prime_steps hD hp 0


end PrimeStartDickson
namespace WassermanBridge
/-- Legendre's conjecture about primes between consecutive positive squares. -/
def Legendre : Prop :=
  ∀ m : ℕ, 0 < m → ∃ t : ℕ, t.Prime ∧ m ^ 2 < t ∧ t < (m + 1) ^ 2

end WassermanBridge

namespace WassermanBridge

open OMA.S_oeis_a113459

/-- A constant-signature progression starting below the next prime produces
a specific counterexample to Legendre's conjecture at its smaller prime factor. -/
theorem below_next_prime {n s : ℕ} (hn : 1 < n) (hb : Begins n s)
    (hlt : s < leastPrimeGe n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ s = p*q ∧ n < p^2 ∧
      ∀ t : ℕ, p^2 < t → t < (p+1)^2 → ¬t.Prime := by
  obtain ⟨hs,d,hd,hall⟩ := hb
  have hns := OMA.R_oeis_a113459_R2.length_le_start hs hd hall
  obtain ⟨t, ht, hnt, ht2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hleast : leastPrimeGe n ≤ t :=
    Nat.sInf_le (s := {u : ℕ | u.Prime ∧ n ≤ u}) ⟨ht, hnt.le⟩
  have cop := OMA.R_oeis_a113459_R2.step_coprime hs hd (show s < 2*n by omega) hall
  have hnot : ¬ IsPrimePow s := by
    rintro h
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp h
    have hnp := OMA.R_oeis_a113459_R2.base_bound hp hk.ne' hd hall
    have := Nat.sInf_le (s := {u : ℕ | u.Prime ∧ n ≤ u}) (m := p) ⟨hp, hnp⟩
    change leastPrimeGe n ≤ p at this
    have := Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')
    omega
  obtain ⟨p,q,hp,hq,hpq,rfl,hl⟩ := semiprime_only hn hns hlt hnot hd cop hall
  have noPrime {u : ℕ} (hu : n ≤ u) (hv : u ≤ p*q) : ¬u.Prime := by
    intro h
    have := Nat.sInf_le (s := {r : ℕ | r.Prime ∧ n ≤ r}) (m := u) ⟨h,hu⟩
    change leastPrimeGe n ≤ u at this
    omega
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    have : p = 2 := by omega
    subst p
    exact noPrime (u := 5) (by norm_num at hl; omega) (by omega) (by decide)
  refine ⟨p,q,hp,hq,hp2,hpq,rfl,hl,?_⟩
  intro u hlo hhi
  obtain ⟨x,hx⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := hq.odd_of_ne_two (by omega)
  have hsep : p+2 ≤ q := by omega
  exact noPrime (by omega) (by nlinarith only [hhi,Nat.mul_le_mul_left p hsep])

theorem H2_of_legendre (hL : Legendre) : OMA.R_oeis_a113459_R2.H2 := by
  intro n s d hn hns hgap _ hd _
  by_contra! hall
  obtain ⟨p,_,_,_,hp2,_,_,_,hno⟩ := below_next_prime hn ⟨by omega,d,hd,hall⟩ hgap
  obtain ⟨t,ht,hl,hh⟩ := hL p (by omega)
  exact hno t hl hh ht

theorem wasserman_of_dickson_legendre (hD : PrimeStartDickson.Dickson) (hL : Legendre) :
    type_of% @OMA.S_oeis_a113459.main :=
  OMA.R_oeis_a113459_R2.main (PrimeStartDickson.H1_of_Dickson hD) (H2_of_legendre hL)

end WassermanBridge
#print axioms WassermanBridge.below_next_prime
#print axioms WassermanBridge.wasserman_of_dickson_legendre
