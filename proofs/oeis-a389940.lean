import OMAStatements.S_oeis_a389940
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace OMA.S_oeis_a389940

/-- Two spheres with equal radius are placed symmetrically on the horizontal axis.
The projections of the other two centers lie on its perpendicular bisector. -/
theorem primitive_family (a c q : ℕ) (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    (hrel : (q : ℤ) = a^2 - 3*a*c + 3*c^2) (hac : a.Coprime c) (ha3 : a.Coprime 3) :
    3*a^2*c^2 ∈ admissibleRadii ∧ a^2*q ∈ admissibleRadii ∧ 3*c^2*q ∈ admissibleRadii := by
  have hn : q + 3*a*c = a^2 + 3*c^2 := by
    exact_mod_cast (show (q : ℤ) + 3*a*c = a^2 + 3*c^2 by linarith)
  have hreal : (q : ℝ) = a^2 - 3*a*c + 3*c^2 := by exact_mod_cast hrel
  let r : Fin 4 → ℕ := ![3*a^2*c^2, 3*a^2*c^2, a^2*q, 3*c^2*q]
  have hpos : ∀ i, 0 < r i := by
    intro i
    fin_cases i <;> dsimp [r] <;> positivity
  have hg : Finset.univ.gcd r = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
    intro p hp hpd
    have d (i : Fin 4) : p ∣ r i := hpd.trans (Finset.gcd_dvd (Finset.mem_univ i))
    have d0 : p ∣ 3*a^2*c^2 := d 0
    have d2 : p ∣ a^2*q := d 2
    have d3 : p ∣ 3*c^2*q := d 3
    have cop : (a^2).Coprime (3*c^2) := (ha3.mul_right (hac.pow_right 2)).pow_left 2
    have hdis : ¬ (p ∣ a^2 ∧ p ∣ 3*c^2) := fun h =>
      hp.not_dvd_one (cop ▸ Nat.dvd_gcd h.1 h.2)
    have hAB : p ∣ a^2 ∨ p ∣ 3*c^2 := hp.dvd_mul.mp (by convert d0 using 1; ring)
    have hq' : p ∣ q := by
      by_contra hnq
      exact hdis ⟨(hp.dvd_mul.mp d2).resolve_right hnq, (hp.dvd_mul.mp d3).resolve_right hnq⟩
    have hterm : p ∣ 3*a*c := by
      rcases hAB with hA | hB
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hA) 3) c
      · rcases hp.dvd_mul.mp hB with h3 | hc'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 a) c
        · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hc') _
    have hsum : p ∣ a^2 + 3*c^2 := hn ▸ dvd_add hq' hterm
    rcases hAB with hA | hB
    · exact hdis ⟨hA, (Nat.dvd_add_iff_right hA).mpr hsum⟩
    · exact hdis ⟨(Nat.dvd_add_iff_left hB).mpr hsum, hB⟩
  let x : Fin 4 → ℝ := ![(3:ℝ)*a^2*c^2, -(3*a^2*c^2), 0, 0]
  let y : Fin 4 → ℝ := ![0, 0, Real.sqrt 3*a^2*c*(2*a-3*c),
                            3*Real.sqrt 3*a*c^2*(a-2*c)]
  have heq : ∀ i j, i ≠ j →
      (x i - x j)^2 + (y i - y j)^2 = 4*(r i : ℝ)*(r j : ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals dsimp [x, y, r]
    all_goals push_cast
    all_goals try rw [hreal]
    all_goals ring_nf
    all_goals norm_num [Real.sq_sqrt]
    all_goals ring
  exact ⟨⟨r,hpos,hg,⟨0,rfl⟩,x,y,heq⟩, ⟨r,hpos,hg,⟨2,rfl⟩,x,y,heq⟩, ⟨r,hpos,hg,⟨3,rfl⟩,x,y,heq⟩⟩

theorem triple_square_mem (s : ℕ) (hs : 0 < s) : 3*s^2 ∈ admissibleRadii := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := primitive_family 1 (t+1) (1+3*t+3*t^2) (by decide) (by omega) (by positivity)
    (by push_cast; ring) (by simp) (by simp)
  simpa using h.1

end OMA.S_oeis_a389940

namespace GapOne

structure Tuple where
  d : ℤ
  e : ℤ
  x : ℤ
  y : ℤ

structure Good (s : Tuple) : Prop where
  hd : 0 < s.d
  hde : s.d ≤ s.e
  hy : 0 < s.y
  hyx : s.y ≤ s.x
  hxe : s.x < s.e
  h1 : 2*s.d*s.e = 3*s.x^2+1
  h2 : 3*s.x*s.y+1 = 4*s.d^4
  hcop : ∀ p : ℤ, p ∣ s.d → p ∣ s.e → p ∣ 1

def param (s : Tuple) : ℤ :=
  s.d*s.x*(1+2*s.d*s.e+(2*s.d*s.e)^2)-2*s.y*s.e^3
def next (s : Tuple) : Tuple :=
  let v := param s
  ⟨s.e, s.d+6*v*(s.x+s.e*v), s.x+2*s.e*v, s.x⟩

theorem advance {s : Tuple} (h : Good s) : Good (next s) ∧ s.x < (next s).x ∧ 0 ≤ param s := by
  rcases s with ⟨d,e,x,y⟩
  rcases h with ⟨hd,hde,hy,hyx,hxe,h1,h2,hcop⟩
  simp only at *
  let v := param ⟨d,e,x,y⟩
  let z := x+2*e*v
  let f := d+6*v*(x+e*v)
  have he : 0 < e := by omega
  have hx : 0 < x := by omega
  have hz : 3*x*z+1 = 4*e^4 := by
    dsimp [z,v,param]
    linear_combination -(1+2*d*e+(2*d*e)^2+(2*d*e)^3)*h1 - 4*e^4*h2
  have hf : 2*e*f = 3*z^2+1 := by dsimp [f,z]; linear_combination h1
  have he2 : 1 ≤ e^2 := by nlinarith
  have he4 : e^2 ≤ e^4 := by nlinarith [sq_nonneg (e^2-1)]
  have hez : e ≤ z := by
    by_contra! H
    nlinarith [mul_lt_mul_of_pos_left H hx, mul_lt_mul_of_pos_right hxe he]
  have hzf : z < f := by
    by_contra! H
    nlinarith [mul_le_mul_of_nonneg_left H he.le, mul_le_mul_of_nonneg_right hez (he.le.trans hez)]
  have hcop' : ∀ p : ℤ, p ∣ e → p ∣ f → p ∣ 1 := by
    let t := d*x*(2*d+4*d^2*e)-2*y*e^2
    have hv : v = d*x+e*t := by dsimp [v,param,t]; ring
    have hefd : e ∣ f+d := by
      use 4*d^2+6*x*t+6*v^2
      dsimp [f]
      linear_combination 6*x*hv - 2*d*h1
    intro p hpe hpf
    apply hcop p _ hpe
    simpa using dvd_sub (hpe.trans hefd) hpf
  have hv : 0 ≤ v := by
    by_contra! H
    have H' := mul_neg_of_pos_of_neg he H
    change e ≤ x+2*e*v at hez
    linarith only [H', hez, hxe]
  exact ⟨⟨he, hez.trans hzf.le, hx, hxe.le.trans hez, hzf, hf, (by change 3*z*x+1 = 4*e^4; linear_combination hz), hcop'⟩,
    hxe.trans_le hez, hv⟩

def Wanted (s : Tuple) : Prop :=
  s.d % 4 = 2 ∧ s.e % 2 = 1 ∧ s.x % 2 = 1 ∧ s.y % 2 = 1

theorem repeatParity {s : Tuple} (h : Wanted s) : Wanted (next (next s)) := by
  rcases s with ⟨d,e,x,y⟩
  rcases h with ⟨hd,he,hx,hy⟩
  dsimp only at *
  obtain ⟨D,hD⟩ : ∃ D, d=4*D+2 := ⟨d/4,by omega⟩
  obtain ⟨E,hE⟩ : ∃ E, e=2*E+1 := ⟨e/2,by omega⟩
  obtain ⟨X,hX⟩ : ∃ X, x=2*X+1 := ⟨x/2,by omega⟩
  obtain ⟨Y,hY⟩ : ∃ Y, y=2*Y+1 := ⟨y/2,by omega⟩
  let v := param ⟨d,e,x,y⟩
  have hv : v%2 = 0 := by
    dsimp [v,param]; rw [hD,hE,hX,hY]; ring_nf; omega
  let f := d+6*v*(x+e*v)
  let z := x+2*e*v
  let V := param ⟨e,f,z,x⟩
  change f%4=2 ∧ (e+6*V*(z+f*V))%2=1 ∧ (z+2*f*V)%2=1 ∧ z%2=1
  obtain ⟨u,hu⟩ : ∃ u, v=2*u := ⟨v/2,by omega⟩
  dsimp [f,z]
  rw [hu,hD,hE,hX]
  constructor
  · ring_nf; omega
  constructor
  · ring_nf; omega
  constructor <;> ring_nf <;> omega

def seed : Tuple := ⟨2,331,21,1⟩
theorem seed_good : Good seed := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro p h₁ h₂
  change p ∣ (2:ℤ) at h₁
  change p ∣ (331:ℤ) at h₂
  have h := dvd_sub h₂ (dvd_mul_of_dvd_left h₁ 165)
  norm_num at h
  exact h

theorem orbit (N : ℕ) : ∃ s : Tuple, Good s ∧ Wanted s ∧ (N:ℤ) ≤ s.x := by
  induction N with
  | zero => exact ⟨seed,seed_good,by unfold Wanted seed; decide,by decide⟩
  | succ N ih =>
    obtain ⟨s,hs,hp,hN⟩ := ih
    obtain ⟨ht,hst,_⟩ := advance hs
    obtain ⟨hu,htu,_⟩ := advance ht
    exact ⟨_,hu,repeatParity hp,by exact_mod_cast (show (N:ℤ)+1 ≤ _ by omega)⟩
end GapOne

namespace GapOne

theorem extract (d e x y v z : ℤ)
    (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hv : 0 ≤ v)
    (hd4 : d % 4 = 2) (heodd : e % 2 = 1) (hxodd : x%2=1) (hyodd : y%2=1)
    (h1 : 2*d*e = 3*x^2+1) (h2 : 3*x*z+1 = 4*e^4)
    (hvdef : v=d*x*(1+2*d*e+(2*d*e)^2)-2*y*e^3)
    (hz : z=x+2*e*v)
    (hcop : ∀ p : ℤ, p ∣ d → p ∣ e → p ∣ 1) :
    ∃ a c q s : ℕ, 0<a ∧ 0<c ∧ 0<q ∧ 0<s ∧ x ≤ (s:ℤ) ∧
      (q:ℤ)=(a:ℤ)^2-3*a*c+3*c^2 ∧ a.Coprime c ∧ a.Coprime 3 ∧ a^2*q=3*s^2+1 := by
  have h4v : v % 4 = 0 := by
    have dd : d = 4*(d/4)+2 := by omega
    have ee : e = 2*(e/2)+1 := by omega
    have xx : x = 2*(x/2)+1 := by omega
    have yy : y = 2*(y/2)+1 := by omega
    rw [dd,ee,xx,yy] at hvdef
    ring_nf at hvdef
    omega
  let w := v/2
  have hw : v = 2*w := by dsimp [w]; omega
  have hw0 : 0 ≤ w := by dsimp [w]; omega
  have hwo : w%2 = 0 := by dsimp [w]; omega
  let a := (2*e).toNat
  let c := (e+w).toNat
  let q := (e^2+3*w^2).toNat
  let s := (x+e*v).toNat
  have ha : (a:ℤ)=2*e := Int.toNat_of_nonneg (by positivity)
  have hc : (c:ℤ)=e+w := Int.toNat_of_nonneg (by positivity)
  have hq : (q:ℤ)=e^2+3*w^2 := Int.toNat_of_nonneg (by positivity)
  have hs : (s:ℤ)=x+e*v := Int.toNat_of_nonneg (by positivity)
  refine ⟨a,c,q,s,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · have : 0 < e^2+3*w^2 := by positivity
    omega
  · have := mul_nonneg he.le hv; omega
  · have := mul_nonneg he.le hv; omega
  · rw [ha,hc,hq]; ring
  · by_contra hn
    obtain ⟨p,hp,hpa,hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have : Fact p.Prime := ⟨hp⟩
    have hpa' : (p:ℤ) ∣ 2*e := ha ▸ (Int.natCast_dvd_natCast.mpr hpa)
    have hpc' : (p:ℤ) ∣ e+w := hc ▸ (Int.natCast_dvd_natCast.mpr hpc)
    by_cases hpt : p = 2
    · subst p
      change (2:ℤ) ∣ e+w at hpc'
      omega
    have hp2 : (2 : ZMod p) ≠ 0 := by
      intro hh
      have hh' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hh)
      exact hpt ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh')
    have hpe : (e : ZMod p) = 0 := by
      have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpa'
      push_cast at t
      exact (mul_eq_zero.mp t).resolve_left hp2
    have hpw : (w : ZMod p) = 0 := by
      have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpc'
      simpa [hpe] using t
    have hpv : (v : ZMod p) = 0 := by rw [hw]; simp [hpw]
    have dv := congrArg (fun z : ℤ => (z : ZMod p)) hvdef
    simp [hpe,hpv] at dv
    have hinv := congrArg (fun z : ℤ => (z : ZMod p)) h1
    have hpx : (x : ZMod p) ≠ 0 := by
      intro h; simp [hpe,h] at hinv
    have hpd : (d : ZMod p) = 0 := dv.resolve_right hpx
    have hg := hcop p ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpd)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpe)
    have hgn : p ∣ 1 := Int.natCast_dvd_natCast.mp hg
    exact hp.not_dvd_one hgn
  · apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro hh
    have h3 : (3:ℤ) ∣ 2*e := ha ▸ (Int.natCast_dvd_natCast.mpr hh)
    have hh' : (3:ℤ) ∣ 2*d*e := by simpa [mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_right h3 d
    rw [h1] at hh'
    omega
  · apply Int.ofNat_inj.mp
    push_cast
    rw [ha,hq,hs]
    rw [hz,hw] at h2
    rw [hw]
    linear_combination -h2
end GapOne

namespace OMA.S_oeis_a389940
open GapOne

/-- Arbitrarily large pairs of consecutive integers both occur in A389940. -/
theorem arbitrarily_large_unit_gaps (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ k ∈ admissibleRadii ∧ k+1 ∈ admissibleRadii := by
  obtain ⟨t, ht, hw, hN⟩ := orbit N
  obtain ⟨hn, _, hv⟩ := advance ht
  have he : 0 < t.e := ht.hd.trans_le ht.hde
  have hx : 0 < t.x := ht.hy.trans_le ht.hyx
  have h2 : 3*t.x*(next t).x+1 = 4*t.e^4 := by
    have H := hn.h2
    change 3*(next t).x*t.x+1 = 4*t.e^4 at H
    linear_combination H
  obtain ⟨a,c,q,s,ha,hc,hq,hs,hxs,hrel,hac,ha3,hidentity⟩ :=
    extract t.d t.e t.x t.y (param t) (next t).x ht.hd he hx hv
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 ht.h1 h2 rfl rfl ht.hcop
  have hsN : N ≤ s := by exact_mod_cast hN.trans hxs
  refine ⟨3*s^2, ?_, triple_square_mem s hs, ?_⟩
  · nlinarith
  · rw [← hidentity]
    exact (primitive_family a c q ha hc hq hrel hac ha3).2.1

end OMA.S_oeis_a389940



theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := by
  rintro ⟨_, hgaps⟩
  obtain ⟨N, hN⟩ := hgaps 1
  obtain ⟨k, hk, ha, hb⟩ := OMA.S_oeis_a389940.arbitrarily_large_unit_gaps N
  have hn : Disjoint (Set.Ioo k (k+1)) OMA.S_oeis_a389940.admissibleRadii := by
    refine Set.disjoint_left.mpr ?_
    intro u hu _
    have := hu.1
    have := hu.2
    omega
  have := hN k (k+1) hk (by omega) ha hb hn
  omega
