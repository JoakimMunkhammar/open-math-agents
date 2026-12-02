import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

/-!
# One finite descent certificate and a lower bound on rational rank

Use carterleffen's count of rational quotients and eoin-or's eventual
torsion growth. If the stable torsion ratio is 2^c then every finite
level m contains at least (2^c)^m elements. Indeed multiplication by
2^n maps level n+m into level m with kernel level n. Take n in the
stable range and cancel the level-n count. This generalizes the parent
reduction's one-step kernel argument to an arbitrary block.

Thus a single finite-level upper bound controls all sufficiently late
ratios. The lower condition needs no information on Sha and asks for
a-1 independent rational points if a > 1. Finite generation also appears
in the original R1.H1. Neither arithmetic estimate is proved here.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R2

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    ∃ m : ℕ, 0 < m ∧
      let X := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ m) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ m : ℕ) • x = 0}
      0 < X ∧ X < (4 * 2 ^ a) ^ m

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    Module.Finite ℤ E.Point ∧ a ≤ Module.finrank ℤ E.Point + 1

lemma block_bound {B : Type*} [AddCommGroup B] (n m : ℕ)
    (hm : 0 < Nat.card {x : B // (2 ^ m : ℕ) • x = 0}) :
    Nat.card {x : B // (2 ^ (n+m) : ℕ) • x = 0} ≤
      Nat.card {x : B // (2 ^ m : ℕ) • x = 0} * Nat.card {x : B // (2 ^ n : ℕ) • x = 0} := by
  let T := fun k => (nsmulAddMonoidHom (2 ^ k) : B →+ B).ker
  change Nat.card (T (n+m)) ≤ Nat.card (T m) * Nat.card (T n)
  have : Finite (T m) := Nat.finite_of_card_ne_zero hm.ne'
  let f : T (n+m) →+ T m :=
    { toFun := fun x => ⟨(2 ^ n : ℕ) • (x : B), by
        change (2 ^ m : ℕ) • (2 ^ n : ℕ) • (x : B) = 0
        rw [← mul_smul, ← pow_add, add_comm m n]
        exact x.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [smul_add] }
  have hk : Nat.card f.ker = Nat.card (T n) := by
    apply Nat.card_congr
    refine
      { toFun := fun z => ⟨z.1.1, by
          have hz : f z.1 = 0 := z.2
          exact congrArg Subtype.val hz⟩
        invFun := fun x => ⟨⟨x.1, by
          change (2 ^ (n+m) : ℕ) • x.1 = 0
          have h : (2 ^ n : ℕ) • x.1 = 0 := x.2
          rw [add_comm n m, pow_add, mul_smul, h, smul_zero]⟩, by
          ext
          exact x.2⟩
        left_inv := fun z => by ext; rfl
        right_inv := fun x => by ext; rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hk]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ Subtype.val_injective)

private lemma stable_floor {B : Type*} [AddCommGroup B] (m : ℕ) (hm : 0 < m)
    (hs : 0 < Nat.card {x : B // (2 ^ m : ℕ) • x = 0}) :
    let s := fun n : ℕ => Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∃ c N : ℕ, (2 ^ c)^m ≤ s m ∧ ∀ n ≥ N, 0 < s n ∧ s (n+1) = 2 ^ c * s n := by
  intro s
  have : Finite {x : B // (2 ^ m : ℕ) • x = 0} := Nat.finite_of_card_ne_zero hs.ne'
  have hs1 : Finite {x : B // (2 : ℕ) • x = 0} := by
    let i : {x : B // (2 : ℕ) • x = 0} → {x : B // (2 ^ m : ℕ) • x = 0} :=
      fun x => ⟨x.val, by
        rw [show m = (m-1)+1 by omega, pow_succ, mul_smul, x.2, smul_zero]⟩
    exact Finite.of_injective i fun x y h => Subtype.ext (Subtype.mk.inj h)
  obtain ⟨c,N,h⟩ := torsion_tower_stabilizes hs1
  change ∀ n ≥ N, s n ≠ 0 ∧ s (n+1) = 2 ^ c * s n at h
  have hp : ∀ j, s (N+j) = (2^c)^j * s N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, (h _ (by omega)).2, ih, pow_succ', mul_assoc]
  refine ⟨c, N, ?_, fun n hn => ⟨Nat.pos_of_ne_zero (h n hn).1, (h n hn).2⟩⟩
  have hb : s (N+m) ≤ s m * s N := block_bound N m hs
  rw [hp] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.pos_of_ne_zero (h N le_rfl).1)

private lemma rank_floor {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ) :
    (2 ^ Module.finrank ℤ A)^n ≤ Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  change _ ≤ (nsmulAddMonoidHom (α := A) (2^n)).range.index
  rw [index_range_nsmul_eq, ← pow_mul, Nat.mul_comm (Module.finrank ℤ A) n, pow_mul]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H4 := by
  intro upper lower E _ L a hL ha D s
  obtain ⟨m, hm, hx, hu⟩ := upper E L a hL ha
  obtain ⟨hfg, hr⟩ := lower E L a hL ha
  let : Module.Finite ℤ E.Point := hfg
  let r := Module.finrank ℤ E.Point
  change a ≤ r+1 at hr
  change 0 < D m * s m at hx
  change D m * s m < (4 * 2 ^ a)^m at hu
  have hs : 0 < s m := Nat.pos_of_mul_pos_left hx
  obtain ⟨c,N,hc,ht⟩ := stable_floor m hm hs
  change (2^c)^m ≤ s m at hc
  change ∀ n ≥ N, 0 < s n ∧ s (n+1) = 2^c * s n at ht
  have hD : ∀ n, (2^r)^n ≤ D n := fun n => rank_floor n
  obtain ⟨M,hq⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  change ∀ n ≥ M, D (n+1) = 2^r * D n at hq
  let R := 2^r * 2^c
  have hi : R < 4 * 2^a := by
    by_contra! h
    apply (not_le_of_gt hu)
    calc
      (4 * 2^a)^m ≤ R^m := Nat.pow_le_pow_left h m
      _ = (2^r)^m * (2^c)^m := mul_pow _ _ _
      _ ≤ D m * s m := Nat.mul_le_mul (hD m) hc
  have lo : 2^a < 4 * R := by
    have ha' : (2 : ℕ)^a ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) hr
    have hp : 0 < (2 : ℕ)^r := by positivity
    have hR : 2^r ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ] at ha'
    omega
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop N] with n hm' hn'
  have hn : 0 < D n * s n := Nat.mul_pos (lt_of_lt_of_le (by positivity) (hD n)) (ht n hn').1
  have heq : D (n+1) * s (n+1) = R * (D n * s n) := by
    rw [hq n hm', (ht n hn').2]
    exact mul_mul_mul_comm _ _ _ _
  rw [heq, ← mul_assoc 4 R]
  exact ⟨Nat.mul_lt_mul_of_pos_right hi hn, Nat.mul_lt_mul_of_pos_right lo hn⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R2
