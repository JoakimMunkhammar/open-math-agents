import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP
import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Almost every multiple of six admits two distinct positive solutions to MathOverflow 336352

For the equation n² = c(4ab − a − b) − b, almost every multiple of six admits
a positive solution with c = 1 and another with c = 2. Density is relative to
the multiples of six. The set of even exceptions for c = 2 also has absolute
natural density zero. The sieve machinery below is reused as credited.
-/

namespace OMA.S_mo_336352

/-- At every even argument, the family with c = 2 works precisely when
4n² + 3 has a positive divisor congruent to 7 modulo 8. -/
theorem c_two_iff (n : ℕ) (hn : 2 ∣ n) :
    (∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      (n : ℤ)^2 = 2 * (4*a*b-a-b)-b) ↔
    ∃ d : ℕ, d % 8 = 7 ∧ d ∣ 4*n^2+3 := by
  obtain ⟨m, rfl⟩ := hn
  let T : ℤ := 2*(m:ℤ)^2
  have he : 4*((2*m : ℕ):ℤ)^2+3 = 8*T+3 := by dsimp [T]; ring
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
end OMA.S_mo_336352

open Filter Finset ArithmeticFunction
open scoped Topology BigOperators

namespace MO336352Density

def UnitLast (n : ℕ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (n : ℤ)^2 = 4*a*b-a-2*b

theorem unitLast_of_factor {n p : ℕ} (hp : p % 4 = 3) (hd : p ∣ 2*n^2+1) : UnitLast n := by
  obtain ⟨e, he⟩ := hd
  have hepos : 0 < e := by
    by_contra! h
    obtain rfl : e = 0 := by omega
    simp at he
  have ho : e % 2 = 1 := by
    by_contra! h
    have h2 : 2 ∣ e := by omega
    have hh := h2.trans (show e ∣ 2*n^2+1 by rw [he]; exact dvd_mul_left _ _)
    omega
  let a := (e+1)/2
  let b := (p+1)/4
  have ha : 2*a=e+1 := by dsimp [a]; omega
  have hb : 4*b=p+1 := by dsimp [b]; omega
  refine ⟨(a:ℤ), (b:ℤ), by exact_mod_cast (show 0<a by omega),
    by exact_mod_cast (show 0<b by omega), ?_⟩
  zify at ha hb he
  nlinarith [show (p:ℤ)*e = (4*(b:ℤ)-1)*(2*(a:ℤ)-1) by
               rw [show (p:ℤ)=4*(b:ℤ)-1 by linarith, show (e:ℤ)=2*(a:ℤ)-1 by linarith]]

theorem has_sieved_residue (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 3) :
    ∃ r : ZMod p, ∀ n : ℕ, ¬UnitLast n → (n : ZMod p) ≠ r := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (Or.inr h8)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  refine ⟨z/2, ?_⟩
  intro n hn he
  apply hn
  apply unitLast_of_factor (p:=p) (by omega)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  rw [he]
  field_simp
  linear_combination -hz

/- The following two general sieve lemmas are reused from the upstream proof
`proofs/Erdos830.erdos_830.variants.erdos.R1.H1.lean`
(namespace `OMA.AmicableDivisibility`). -/
open ArithmeticFunction in
lemma not_summable_primes_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p : ZMod q) = a then (1 : ℝ) / p else 0) := by
  classical
  intro hsum
  let c := vonMangoldt.residueClass a
  let g (t : ℝ) (n : ℕ) := (t - 1) * (c n / (n : ℝ) ^ t)
  let bound (n : ℕ) :=
    (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) +
      (if n.Prime then 0 else c n) / n
  have hb : Summable bound := hsum.add (vonMangoldt.summable_residueClass_non_primes_div a)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), t ∈ Set.Ioc (1 : ℝ) 2 := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
    have h₂ : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), t < 2 := Iio_mem_nhds (by norm_num)
    exact (h₁.and (h₂.filter_mono nhdsWithin_le_nhds)).mono fun _ h => ⟨h.1, h.2.le⟩
  have ht : Tendsto (fun t : ℝ => ∑' n, g t n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => ∑' n, g t n) (𝓝[>] (1 : ℝ))
        (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) (hnear.mono fun t ht n => ?_)
      · have hc : ContinuousAt (fun t : ℝ => g t n) 1 := by
          by_cases hn : n = 0
          · simpa [g, c, hn] using
              (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) (1 : ℝ))
          · exact (continuousAt_id.sub continuousAt_const).mul
              (continuousAt_const.div
                (Real.continuousAt_const_rpow (by exact_mod_cast hn))
                (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _).ne')
        have he : g 1 n = 0 := by simp [g]
        rw [← he]
        exact hc.continuousWithinAt
      · have h0 : 0 ≤ g t n := mul_nonneg (sub_nonneg.mpr ht.1.le)
          (div_nonneg (vonMangoldt.residueClass_nonneg a n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) t))
        rw [Real.norm_of_nonneg h0]
        by_cases hn0 : n = 0
        · simp [g, c, bound, hn0]
        have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        by_cases hp : n.Prime
        · by_cases hclass : (n : ZMod q) = a
          · have hc : c n = Real.log n := by
              simp [c, vonMangoldt.residueClass, hclass, vonMangoldt_apply_prime hp]
            simp only [g, hc, bound, hp, hclass, and_self, if_true, zero_div, add_zero]
            rw [← mul_div_assoc]
            have hden : (n : ℝ) ^ t = (n : ℝ) ^ (t - 1) * n := by
              calc
                _ = (n : ℝ) ^ ((t - 1) + 1) := by ring_nf
                _ = _ := by rw [Real.rpow_add hn, Real.rpow_one]
            rw [hden, div_mul_eq_div_div]
            apply div_le_div_of_nonneg_right _ hn.le
            apply (div_le_one (Real.rpow_pos_of_pos hn _)).mpr
            rw [Real.rpow_def_of_pos hn, mul_comm (Real.log n)]
            exact (le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ))).trans
              (Real.add_one_le_exp _)
          · simp [g, bound, c, vonMangoldt.residueClass, hp, hclass]
        · simp only [bound, hp, false_and, if_false, zero_add]
          have hden : (n : ℝ) ≤ (n : ℝ) ^ t := calc
            (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 ht.1.le
          exact (mul_le_of_le_one_left
            (div_nonneg (vonMangoldt.residueClass_nonneg a n) (Real.rpow_nonneg hn.le _))
            (by linarith [ht.2])).trans
            (div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n) hn hden)
    simpa only [tsum_zero] using H
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ),
      (q.totient : ℝ)⁻¹ - C * (t - 1) ≤ ∑' n, g t n := by
    filter_upwards [hnear] with t ht
    simp only [g, tsum_mul_left]
    have hc := mul_le_mul_of_nonneg_left (hC ht) (sub_nonneg.mpr ht.1.le)
    have he : (t - 1) * ((q.totient : ℝ)⁻¹ / (t - 1)) = (q.totient : ℝ)⁻¹ := by
      field_simp [sub_ne_zero.mpr ht.1.ne']
    rw [mul_sub, he] at hc
    simpa only [mul_comm C] using hc
  have hlim : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have hcont : ContinuousAt (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1)) 1 :=
      continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hh : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - C * (t - 1))
        (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹ - C * (1 - 1))) :=
      hcont.continuousWithinAt
    simpa only [sub_self, mul_zero, sub_zero] using hh
  have hnonpos := le_of_tendsto_of_tendsto hlim ht hbound
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  exact (inv_pos.mpr hpos).not_ge hnonpos

lemma small_product {P : ℕ → Prop} [DecidablePred P] {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1)
    (hs : ¬ Summable (fun p => if P p then w p else 0)) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, P p) ∧ (∏ p ∈ S, (1 - w p)) < ε := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => by split_ifs <;> simp [hw])).mp hs
  obtain ⟨N, hN⟩ := (eventually_atTop.mp ((tendsto_atTop.mp hd) (1 - Real.log ε)))
  let S := (Finset.range N).filter P
  have hsum : 1 - Real.log ε ≤ ∑ p ∈ S, w p := by
    simpa only [S, Finset.sum_filter] using hN N le_rfl
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  calc
    _ ≤ ∏ p ∈ S, Real.exp (-w p) :=
      Finset.prod_le_prod (fun p _ => sub_nonneg.mpr (hw1 p)) fun p _ => by
        simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-w p)
    _ = Real.exp (-∑ p ∈ S, w p) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := by
      rw [← Real.exp_log he, Real.exp_lt_exp]
      linarith
theorem small_product_three_mod_eight {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 8 = 3) ∧
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ε := by
  have hunit : IsUnit (3 : ZMod 8) := by decide
  obtain ⟨S, hS, hprod⟩ := small_product
    (P := fun p : ℕ => p.Prime ∧ (p : ZMod 8) = 3)
    (w := fun p : ℕ => 1 / (p : ℝ)) (fun p => by positivity)
    (fun p => by
      rcases p.eq_zero_or_pos with rfl | hp
      · norm_num
      · exact (one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ))
          (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans_eq (by norm_num))
    (not_summable_primes_class 3 hunit) hε
  refine ⟨S, fun p hp => ⟨(hS p hp).1, ?_⟩, hprod⟩
  have h := congrArg ZMod.val (hS p hp).2
  simpa only [ZMod.val_natCast, ZMod.val_ofNat] using h

/- The periodic counting and CRT lemmas through `density_system` are from
`proofs/Erdos830.erdos_830.variants.erdos.R1.H1.lean` in open-math-agents. -/
-- Periodic counting adapted from the accepted Erdős 697 density proof.
lemma periodic_hasDensity {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) :
    {n : ℕ | p n}.HasDensity (Nat.count p d / (d : ℝ)) := by
  classical
  let count := Nat.count p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast Nat.count_le (p := p) (n := d)
  have hshift (n : ℕ) : Nat.count (fun i ↦ p (i + d)) n = count n := by
    change Nat.count (fun i ↦ p (i + d)) n = Nat.count p n
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((Finset.range n).filter p) : Set ℕ) by ext m; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r)
      linarith [Nat.cast_nonneg (α := ℝ) (count r)]
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  simpa [Set.HasDensity, Set.partialDensity, hncard, density, count] using ht.add_const density

noncomputable def residues (m : ℕ) (P : ZMod m → Prop) : ℕ :=
  Nat.card {x : ZMod m // P x}

lemma density_of_residues {m : ℕ} (hm : 0 < m) (P : ZMod m → Prop) :
    {n : ℕ | P (n : ZMod m)}.HasDensity (residues m P / (m : ℝ)) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hper : Function.Periodic (fun n : ℕ => P (n : ZMod m)) m := by
    intro n
    change P ((↑(n + m) : ZMod m)) = P (n : ZMod m)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hc : Nat.count (fun n : ℕ => P (n : ZMod m)) m = residues m P := by
    rw [Nat.count_eq_card_filter_range, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨(x.val : ZMod m), (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (ZMod.val_lt x.val), by simpa only [ZMod.natCast_zmod_val] using x.property⟩⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro x
      apply Subtype.ext
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp x.property).1)
    · intro x
      apply Subtype.ext
      exact ZMod.natCast_zmod_val x.val
  simpa only [hc] using periodic_hasDensity hm hper

lemma residue_system (S : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ i ∈ S, 0 < d i)
    (hcop : (S : Set ℕ).Pairwise fun i j => (d i).Coprime (d j))
    (P : (i : ℕ) → ZMod (d i) → Prop) :
    ∃ R : ZMod (∏ i ∈ S, d i) → Prop,
      (∀ n : ℕ, R (n : ZMod (∏ i ∈ S, d i)) ↔ ∀ i ∈ S, P i (n : ZMod (d i))) ∧
      residues _ R = ∏ i ∈ S, residues (d i) (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => True, by simp, ?_⟩
    simp [residues]
  | @insert i S hi ih =>
    have hdi := hd i (Finset.mem_insert_self _ _)
    have hds : ∀ j ∈ S, 0 < d j := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have hcs : (S : Set ℕ).Pairwise (fun i j => (d i).Coprime (d j)) :=
      hcop.mono fun _ hj => Finset.mem_insert_of_mem hj
    obtain ⟨RS, hRS, hcRS⟩ := ih hds hcs
    rw [Finset.prod_insert hi]
    have hci : (d i).Coprime (∏ j ∈ S, d j) := Nat.Coprime.prod_right fun j hj =>
      hcop (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (fun h => hi (h.symm ▸ hj))
    let e := ZMod.chineseRemainder hci
    refine ⟨fun x => P i (e x).1 ∧ RS (e x).2, ?_, ?_⟩
    · intro n
      change (P i (e (↑n)).1 ∧ RS (e (↑n)).2) ↔ _
      simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, hRS, Finset.forall_mem_insert]
    · rw [Finset.prod_insert hi, ← hcRS]
      unfold residues
      rw [← Nat.card_prod]
      apply Nat.card_congr
      exact
        { toFun := fun x => (⟨(e x.val).1, x.property.1⟩, ⟨(e x.val).2, x.property.2⟩)
          invFun := fun x => ⟨e.symm (x.1.val, x.2.val), by simpa only [e.apply_symm_apply]
            using ⟨x.1.property, x.2.property⟩⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
          right_inv := fun x => Prod.ext
            (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply _)))
            (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))) }

lemma density_system (S : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ i ∈ S, 0 < d i)
    (hcop : (S : Set ℕ).Pairwise fun i j => (d i).Coprime (d j))
    (P : (i : ℕ) → ZMod (d i) → Prop) :
    {n : ℕ | ∀ i ∈ S, P i (n : ZMod (d i))}.HasDensity
      (∏ i ∈ S, residues (d i) (P i) / (d i : ℝ)) := by
  obtain ⟨R, he, hR⟩ := residue_system S d hd hcop P
  have hpos : 0 < ∏ i ∈ S, d i := Finset.prod_pos hd
  have h := density_of_residues hpos R
  rw [show {n : ℕ | R (n : ZMod (∏ i ∈ S, d i))} =
      {n : ℕ | ∀ i ∈ S, P i (n : ZMod (d i))} by ext n; exact he n,
    hR, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib] at h
  exact h

/-- A set that misses at least one class for each prime in a family has
zero natural density if the finite products of its local admissible fractions
can be made arbitrarily small. -/
theorem avoids_residue_density_zero (A : Set ℕ) (Q : ℕ → Prop)
    (hprod : ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Q p) ∧
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ε)
    (hmiss : ∀ p : ℕ, p.Prime → Q p → ∃ r : ZMod p, ∀ n ∈ A, (n : ZMod p) ≠ r) :
    A.HasDensity 0 := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS, hρ⟩ := hprod ε hε
  let r (p : ℕ) : ZMod p := if h : p.Prime ∧ Q p then (hmiss p h.1 h.2).choose else 0
  let D : Set ℕ := {n | ∀ p ∈ S, (n : ZMod p) ≠ r p}
  have hsub : A ⊆ D := by
    intro n hn p hp
    simpa only [r, dif_pos (hS p hp)] using (hmiss p (hS p hp).1 (hS p hp).2).choose_spec n hn
  have hcop : (S : Set ℕ).Pairwise (fun i j => i.Coprime j) := by
    intro i hi j hj hij
    exact ((hS i hi).1.coprime_iff_not_dvd).mpr fun hd =>
      hij (((Nat.dvd_prime (hS j hj).1).mp hd).resolve_left (hS i hi).1.ne_one)
  have hD := density_system S id (fun p hp => (hS p hp).1.pos) hcop (fun p x => x ≠ r p)
  have hfrac (p : ℕ) (hp : p ∈ S) : (residues p (fun x => x ≠ r p) : ℝ) / p = 1 - 1/(p:ℝ) := by
    have hpos := (hS p hp).1.pos
    have : NeZero p := ⟨hpos.ne'⟩
    have he : residues p (fun x => x ≠ r p) = p - 1 := by
      simp [residues, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
    rw [he, Nat.cast_sub hpos, Nat.cast_one, sub_div, div_self (by exact_mod_cast hpos.ne')]
  have hlim : D.HasDensity (∏ p ∈ S, (1 - 1 / (p:ℝ))) := by
    simpa only [id_eq, prod_congr rfl hfrac] using hD
  have hev : ∀ᶠ N in atTop, D.partialDensity Set.univ N < ε :=
    hlim.eventually_lt tendsto_const_nhds hρ
  filter_upwards [hev] with N hN
  have hle : A.partialDensity Set.univ N ≤ D.partialDensity Set.univ N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ hsub))
  have hnon : 0 ≤ A.partialDensity Set.univ N := by unfold Set.partialDensity; positivity
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnon] using hle.trans_lt hN

/-- Zero natural density implies zero relative density inside every positive-density set. -/
theorem relative_zero_of_zero {A T : Set ℕ} {d : ℝ} (hA : A.HasDensity 0)
    (hT : T.HasDensity d) (hd : 0 < d) : A.HasDensity 0 T := by
  have h := hA.div hT hd.ne'
  rw [zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact .of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, Pi.div_apply]
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_left)

theorem relative_zero_on_multiples {A : Set ℕ} (hA : A.HasDensity 0) {m : ℕ} (hm : 0 < m) :
    A.HasDensity 0 {n | m ∣ n} := by
  have hper : Function.Periodic (fun n : ℕ => m ∣ n) m := by intro n; simp
  apply relative_zero_of_zero hA (periodic_hasDensity hm hper)
  apply div_pos _ (by exact_mod_cast hm)
  have hc : 0 < Nat.count (fun n => m ∣ n) m := by
    rw [Nat.count_eq_card_filter_range]
    exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hm, dvd_zero _⟩⟩
  exact_mod_cast hc

/-- The positive-integer solution family with c = 1 misses a set of natural density zero. -/
theorem unitLast_exceptions_density_zero : {n : ℕ | ¬UnitLast n}.HasDensity 0 := by
  apply avoids_residue_density_zero _ (fun p => p % 8 = 3)
    (fun _ hε => small_product_three_mod_eight hε)
  exact has_sieved_residue

end MO336352Density

open Filter Finset
open scoped Topology BigOperators

namespace MO336352Density

def TwoLast (n : ℕ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (n : ℤ)^2 = 2*(4*a*b-a-b)-b

/-- A nontrivial cube root in the residue field gives a root of 4X²+3. -/
theorem c_two_residue {p : ℕ} (hp : p.Prime) (h24 : p % 24 = 7) :
    ∃ r : ZMod p, 4*r^2+3=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  let z : ZMod p := u
  have hz : orderOf z = 3 := by simpa only [z, orderOf_units] using hu
  have hne : z-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, orderOf_one] at hz
    omega
  have hz3 : z^3=1 := by rw [← hz, pow_orderOf_eq_one]
  have hpoly : z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination hz3)).resolve_left hne
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact mt (ZMod.natCast_eq_zero_iff ..).mp (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  refine ⟨z+1/2, ?_⟩
  field_simp
  linear_combination 16*hpoly

theorem small_product_seven_mod_twentyfour {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 24 = 7) ∧
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) < ε := by
  have hunit : IsUnit (7 : ZMod 24) := by decide
  obtain ⟨S, hS, hprod⟩ := small_product
    (P := fun p : ℕ => p.Prime ∧ (p : ZMod 24) = 7)
    (w := fun p : ℕ => 1 / (p : ℝ)) (fun p => by positivity)
    (fun p => by
      rcases p.eq_zero_or_pos with rfl | hp
      · norm_num
      · exact (one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ))
          (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans_eq (by norm_num))
    (not_summable_primes_class 7 hunit) hε
  refine ⟨S, fun p hp => ⟨(hS p hp).1, ?_⟩, hprod⟩
  have h := congrArg ZMod.val (hS p hp).2
  simpa only [ZMod.val_natCast, ZMod.val_ofNat] using h

/-- Among even inputs, all exceptions to the c=2 family have natural density zero. -/
theorem c_two_even_exceptions_density_zero : {n : ℕ | 2 ∣ n ∧ ¬TwoLast n}.HasDensity 0 := by
  apply avoids_residue_density_zero _ (fun p => p % 24 = 7)
    (fun _ hε => small_product_seven_mod_twentyfour hε)
  intro p hp h24
  obtain ⟨r, hr⟩ := c_two_residue hp h24
  refine ⟨r, ?_⟩
  intro n hn he
  apply hn.2
  apply (OMA.S_mo_336352.c_two_iff n hn.1).2
  refine ⟨p, by omega, ?_⟩
  apply (ZMod.natCast_eq_zero_iff ..).mp
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he] using hr

private theorem relative_one_of_complement {A B T : Set ℕ} (hT : 0 ∈ T)
    (h0 : A.HasDensity 0 T) (hcomp : ∀ n ∈ T, (n ∈ A ↔ n ∉ B)) : B.HasDensity 1 T := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  rw [sub_zero] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let U := T ∩ Set.Iio n
  have hfin : U.Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  have hU : 0 < U.ncard := (Set.ncard_pos hfin).mpr ⟨0, hT, hn⟩
  have hB : (B ∩ T) ∩ Set.Iio n = U ∩ B := by ext x; simp [U, and_comm, and_left_comm]
  have hA : (A ∩ T) ∩ Set.Iio n = U \ B := by
    ext x
    change ((x ∈ A ∧ x ∈ T) ∧ x < n) ↔ (x ∈ T ∧ x < n) ∧ x ∉ B
    constructor
    · rintro ⟨⟨h, hx⟩, hlt⟩; exact ⟨⟨hx,hlt⟩, (hcomp x hx).1 h⟩
    · rintro ⟨⟨hx, hlt⟩, h⟩; exact ⟨⟨(hcomp x hx).2 h,hx⟩,hlt⟩
  change 1 - (((A ∩ T) ∩ Set.Iio n).ncard:ℝ)/U.ncard = (((B ∩ T) ∩ Set.Iio n).ncard:ℝ)/U.ncard
  rw [hB,hA]
  have hs := Set.ncard_inter_add_ncard_sdiff_eq_ncard U B hfin
  have hr : ((U ∩ B).ncard : ℝ) + (U \ B).ncard = U.ncard := by exact_mod_cast hs
  field_simp [show (U.ncard : ℝ) ≠ 0 by exact_mod_cast hU.ne']
  linarith

private theorem zero_density_union {A B : Set ℕ} (hA : A.HasDensity 0) (hB : B.HasDensity 0) :
    (A ∪ B).HasDensity 0 := by
  have h := hA.add hB
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact .of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply Filter.Eventually.of_forall
    intro N
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.union_inter_distrib_right,
      Nat.ncard_Iio, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_union_le _ _

/-- Almost every multiple of six admits a solution with c=2. -/
theorem c_two_density_one_among_six : {n : ℕ | TwoLast n}.HasDensity 1 {n | 6 ∣ n} := by
  apply relative_one_of_complement (dvd_zero _)
    (relative_zero_on_multiples c_two_even_exceptions_density_zero (by decide : 0 < 6))
  intro n hn
  change (2 ∣ n ∧ ¬TwoLast n) ↔ ¬TwoLast n
  exact and_iff_right (dvd_trans (by decide : 2 ∣ 6) hn)

/-- Almost every multiple of six admits both a positive solution with c=1 and a
positive solution with c=2. Since the last coordinates differ, these solutions are distinct. -/
theorem c_one_and_two_density_one_among_six :
    {n : ℕ | UnitLast n ∧ TwoLast n}.HasDensity 1 {n | 6 ∣ n} := by
  have hz := zero_density_union unitLast_exceptions_density_zero c_two_even_exceptions_density_zero
  apply relative_one_of_complement (dvd_zero _) (relative_zero_on_multiples hz (by decide : 0 < 6))
  intro n hn
  change (¬UnitLast n ∨ 2 ∣ n ∧ ¬TwoLast n) ↔ ¬ (UnitLast n ∧ TwoLast n)
  have he : 2 ∣ n := dvd_trans (by decide : 2 ∣ 6) hn
  tauto

end MO336352Density

#print axioms MO336352Density.c_two_density_one_among_six
#print axioms MO336352Density.c_one_and_two_density_one_among_six
