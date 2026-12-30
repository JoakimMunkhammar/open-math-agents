import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2
import Mathlib

-- Credit: @JoakimMunkhammar (comparison of cyclic and noncyclic subgroup counts)
/-!
The logarithm of the number of cyclic subgroups grows subquadratically.
The logarithm of the total subgroup count grows as n²/16, so eventually the
noncyclic subgroups constitute at least half the total. The two logarithms
then differ by at most one. The total-count estimate below is assembled from
the previously verified first reduction, with source credits at each part.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.lean (@koolkao)
section
-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1 of Erdős Problem 1162 — roney dougal tracey
-- Credit: @koolkao
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The asymptotic `log₂ f(n) ∼ n²/16` of Roney-Dougal and Tracey splits into its two halves.

* `H1` (the lower bound, elementary): with `k = ⌊n/2⌋` disjoint transpositions, `S_n` contains an
  elementary abelian 2-group `(ℤ/2)^k`, and the graphs of the linear maps `𝔽₂^a → 𝔽₂^b`
  (`a = ⌊k/2⌋`, `b = k - a`) give `2^(a·b)` distinct subgroups of it; `a·b ≥ n²/16 - n/2`.
* `H2` (the upper bound, the real content of [RoTr25]): `log₂ f(n) ≤ (1/16 + ε) n²` for large `n`.

`main` only does the asymptotic bookkeeping.
-/

open Filter Asymptotics

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1

/-- Lower bound: `S_n` has at least `2^(a·b)` subgroups, where `a = ⌊⌊n/2⌋/2⌋` and
`b = ⌊n/2⌋ - a`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ ((n / 2 / 2) * (n / 2 - n / 2 / 2)) ≤ Erdos1162.f n

/-- Upper bound (Roney-Dougal and Tracey 2025): for every `ε > 0`,
`log₂ f(n) ≤ (1/16 + ε) n²` for all large `n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Real.logb 2 (Erdos1162.f n : ℝ) ≤ (1 / 16 + ε) * (n : ℝ) ^ 2

lemma sq_le_ab (n : ℕ) : n ^ 2 ≤ 16 * ((n / 2 / 2) * (n / 2 - n / 2 / 2)) + 8 * n := by
  have h4 : n / 2 / 2 = n / 4 := by rw [Nat.div_div_eq_div_mul]
  have hb : n / 4 ≤ n / 2 - n / 4 := by omega
  rw [h4]
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hab : (n / 4) * (n / 4) ≤ (n / 4) * (n / 2 - n / 4) := Nat.mul_le_mul_left _ hb
  set q := n / 4
  set r := n % 4
  have hr2 : r * r ≤ 3 * r := Nat.mul_le_mul_right _ (by omega)
  have hqr : q * r ≤ 3 * q := by
    have : r ≤ 3 := by omega
    calc q * r ≤ q * 3 := Nat.mul_le_mul_left _ this
      _ = 3 * q := by ring
  have key : n ^ 2 ≤ 16 * (q * q) + 8 * n := by
    rw [hn]
    ring_nf
    nlinarith
  calc n ^ 2 ≤ 16 * (q * q) + 8 * n := key
    _ ≤ 16 * (q * (n / 2 - q)) + 8 * n := by
        have := Nat.mul_le_mul_left 16 hab
        omega

theorem main : H1 → H2 → type_of% @Erdos1162.erdos_1162.variants.roney_dougal_tracey := by
  intro h1 h2
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  have hup := h2 (c / 16) (by positivity)
  filter_upwards [hup, eventually_ge_atTop ⌈8 / c⌉₊] with n hn hnc
  set m := (n / 2 / 2) * (n / 2 - n / 2 / 2) with hm
  have hpow : ((2 : ℝ) ^ (m : ℝ)) ≤ (Erdos1162.f n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h1 n
  have hlow : (m : ℝ) ≤ Real.logb 2 (Erdos1162.f n : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Erdos1162.f_pos n)).mpr hpow
  have hsq : ((n : ℝ) ^ 2) ≤ 16 * (m : ℝ) + 8 * n := by exact_mod_cast sq_le_ab n
  have hn8 : 8 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h8 : 8 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by
    have : 8 ≤ c * n := by
      rw [div_le_iff₀ hc] at hn8
      linarith
    nlinarith
  simp only [Pi.sub_apply]
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 16), Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.lean (@tamoghnokandar)
section
-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2 of step Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2
-- Credit: @tamoghnokandar

/-!
The upper bound `log₂ f(n) ≤ (1/16 + ε) n²` of Roney-Dougal and Tracey (arXiv:2503.05416),
split along the proof of their Theorem 1.

* `H1` is their Theorem 3 (Sections 3 to 7): `S_n` has at most `2^(n²/16 + γ n log₂ n)`
  nilpotent subgroups.
* `H2` is their Proposition 8.7 with `ε = 1/16` and the tautological property (Section 8, resting
  on their Theorem 7): any bound `2^(n²/16 + g(n))`, `g` non-decreasing, on the number of nilpotent
  subgroups of `S_n` transfers to all subgroups at the cost of a factor `2^(κ n^(3/2))`.
  Proposition 8.7 only needs the bound for nilpotent subgroups of products of transitive groups of
  bounded degree; those are nilpotent subgroups of `S_n`, so the premise used here is stronger.
  `n^(3/2)` is written `n * √n`.

`main` takes `g(n) = γ n log₂ n` and does the asymptotic bookkeeping.
-/

open Filter

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2

/-- Roney-Dougal and Tracey, Theorem 3: there is an absolute constant `γ ≥ 0` such that `S_n` has
at most `2^(n²/16 + γ n log₂ n)` nilpotent subgroups. -/
def H1 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n : ℕ,
    (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * n * Real.logb 2 n)

/-- Roney-Dougal and Tracey, Proposition 8.7 (with `ε = 1/16`): there is an absolute constant `κ`
such that, for every non-decreasing `g`, if `S_n` has at most `2^(n²/16 + g(n))` nilpotent
subgroups for all `n`, then it has at most `2^(n²/16 + g(n) + κ n^(3/2))` subgroups for all `n`. -/
def H2 : Prop :=
  ∃ κ : ℝ, ∀ g : ℕ → ℝ, Monotone g →
    (∀ n : ℕ, (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
    ∀ n : ℕ, (Erdos1162.f n : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + κ * ((n : ℝ) * Real.sqrt n))

lemma logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma logb_two_le_four_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn0.le
  have h3 : Real.log n ≤ 2 * Real.sqrt n := by linarith
  have h4 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h5 : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [div_le_iff₀ h5]
  nlinarith

lemma mono_g (γ : ℝ) (hγ : 0 ≤ γ) :
    Monotone (fun n : ℕ => γ * n * Real.logb 2 (n : ℝ)) := by
  intro m n hmn
  simp only
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := logb_two_natCast_nonneg n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast h
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hl : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hm0 hmn'
    have hl0 := logb_two_natCast_nonneg m
    have h1 : γ * (m : ℝ) ≤ γ * n := mul_le_mul_of_nonneg_left hmn' hγ
    have h2 : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ (Nat.cast_nonneg n)
    exact mul_le_mul h1 hl hl0 h2

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H2 := by
  rintro ⟨γ, hγ0, hγ⟩ ⟨κ, hκ⟩
  intro ε hε
  have hf := hκ (fun n : ℕ => γ * n * Real.logb 2 (n : ℝ)) (mono_g γ hγ0) hγ
  have hK0 : 0 ≤ 4 * γ + |κ| := by positivity
  filter_upwards [eventually_ge_atTop (⌈((4 * γ + |κ|) / ε) ^ 2⌉₊ + 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
  -- `K ≤ ε √n`
  have hceil : ((4 * γ + |κ|) / ε) ^ 2 ≤ (n : ℝ) := by
    have h1 : ((4 * γ + |κ|) / ε) ^ 2 ≤ (⌈((4 * γ + |κ|) / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈((4 * γ + |κ|) / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hKs : (4 * γ + |κ|) / ε ≤ Real.sqrt n := by
    have h1 : Real.sqrt (((4 * γ + |κ|) / ε) ^ 2) ≤ Real.sqrt n := Real.sqrt_le_sqrt hceil
    rw [Real.sqrt_sq (div_nonneg hK0 hε.le)] at h1
    exact h1
  have hK : 4 * γ + |κ| ≤ ε * Real.sqrt n := by
    rw [div_le_iff₀ hε] at hKs
    linarith
  -- take logarithms
  have hfpos : (0 : ℝ) < (Erdos1162.f n : ℝ) := by exact_mod_cast Erdos1162.f_pos n
  have hlog : Real.logb 2 (Erdos1162.f n : ℝ) ≤
      (n : ℝ) ^ 2 / 16 + γ * n * Real.logb 2 (n : ℝ) + κ * ((n : ℝ) * Real.sqrt n) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfpos (hf n)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hL : Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt n := logb_two_le_four_sqrt n hn1
  have hns : 0 ≤ (n : ℝ) * Real.sqrt n := mul_nonneg hn0 hs0
  have t1 : γ * n * Real.logb 2 (n : ℝ) ≤ 4 * γ * ((n : ℝ) * Real.sqrt n) := by
    have := mul_le_mul_of_nonneg_left hL (mul_nonneg hγ0 hn0)
    linarith
  have t2 : κ * ((n : ℝ) * Real.sqrt n) ≤ |κ| * ((n : ℝ) * Real.sqrt n) :=
    mul_le_mul_of_nonneg_right (le_abs_self κ) hns
  have t3 : (4 * γ + |κ|) * ((n : ℝ) * Real.sqrt n) ≤ ε * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hK hns
    have h2 : ε * Real.sqrt n * ((n : ℝ) * Real.sqrt n) = ε * (n : ℝ) ^ 2 := by
      calc ε * Real.sqrt n * ((n : ℝ) * Real.sqrt n)
          = ε * (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = ε * (n : ℝ) ^ 2 := by rw [hss]; ring
    linarith
  nlinarith [t1, t2, t3, hlog]

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H1.lean (@ivillar)
section
-- Step Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H1: hypothesis H1 of reduction
-- Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1
-- Credit: @ivillar

/-!
With `a = ⌊⌊n/2⌋/2⌋` and `b = ⌊n/2⌋ - a`, the group `V = (ℤ/2)^(a+b)` acts faithfully on
`(Fin a ⊕ Fin b) × ℤ/2` by translations in the second factor, and this set (of size `2(a+b) ≤ n`)
embeds in `Fin n`; so `V` embeds in `S_n`. The graphs of the `2^(a b)` matrices `M : 𝔽₂^(b × a)`
are pairwise distinct subgroups of `V`, and an injective homomorphism maps distinct subgroups to
distinct subgroups.
-/

namespace OMA.Erdos1162LowerBoundH1

open Equiv

/-- The graph of `M : 𝔽₂^a → 𝔽₂^b` inside `𝔽₂^(a ⊕ b)`. -/
def graph (a b : ℕ) (M : Fin b → Fin a → ZMod 2) : AddSubgroup (Fin a ⊕ Fin b → ZMod 2) where
  carrier := {v | ∀ j, v (Sum.inr j) = ∑ i, M j i * v (Sum.inl i)}
  add_mem' := by
    intro v w hv hw j
    simp only [Set.mem_ofPred_eq] at hv hw ⊢
    rw [Pi.add_apply, hv j, hw j, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, mul_add]
  zero_mem' := by
    intro j
    simp
  neg_mem' := by
    intro v hv j
    simp only [Set.mem_ofPred_eq] at hv
    rw [Pi.neg_apply, hv j, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.neg_apply, mul_neg]

lemma graph_injective (a b : ℕ) : Function.Injective (graph a b) := by
  intro M M' h
  funext j i
  let e : Fin a ⊕ Fin b → ZMod 2 := fun s => match s with
    | Sum.inl i' => if i' = i then 1 else 0
    | Sum.inr j' => M j' i
  have he : e ∈ graph a b M := by
    intro j'
    simp [e]
  rw [h] at he
  have h2 := he j
  simpa [e] using h2

/-- Translation of the second coordinate. -/
def shift {ι : Type*} (c : ι → ZMod 2) : Perm (ι × ZMod 2) where
  toFun p := (p.1, c p.1 + p.2)
  invFun p := (p.1, p.2 - c p.1)
  left_inv p := by simp
  right_inv p := by simp

def T (ι : Type*) : Multiplicative (ι → ZMod 2) →* Perm (ι × ZMod 2) where
  toFun c := shift (Multiplicative.toAdd c)
  map_one' := Equiv.ext fun p => by simp [shift]
  map_mul' c d := Equiv.ext fun p => by simp [shift, Perm.mul_apply, add_assoc]

lemma T_injective (ι : Type*) : Function.Injective (T ι) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  apply Multiplicative.toAdd.injective
  funext i
  have h2 := congrArg (fun f : Perm (ι × ZMod 2) => (f (i, 0)).2) hc
  simpa [T, shift] using h2

end OMA.Erdos1162LowerBoundH1

open Equiv OMA.Erdos1162LowerBoundH1 in
theorem RoneyDougalTracey.case2 : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H1 := by
  unfold OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.H1
  intro n
  have hcard : Fintype.card ((Fin (n / 2 / 2) ⊕ Fin (n / 2 - n / 2 / 2)) × ZMod 2) ≤
      Fintype.card (Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F : (Fin (n / 2 - n / 2 / 2) → Fin (n / 2 / 2) → ZMod 2) → Subgroup (Perm (Fin n)) :=
    fun M => ((AddSubgroup.toSubgroup (graph _ _ M)).map (T _)).map (Perm.viaEmbeddingHom ι)
  have hF : Function.Injective F := by
    intro M M' h
    apply graph_injective
    apply AddSubgroup.toSubgroup.injective
    apply Subgroup.map_injective (T_injective _)
    exact Subgroup.map_injective (Perm.viaEmbeddingHom_injective ι) h
  have : Finite (Subgroup (Perm (Fin n))) :=
    Finite.of_injective (fun H : Subgroup (Perm (Fin n)) => (H : Set (Perm (Fin n))))
      SetLike.coe_injective
  have hle := Nat.card_le_card_of_injective F hF
  unfold Erdos1162.f
  calc 2 ^ ((n / 2 / 2) * (n / 2 - n / 2 / 2))
        = Nat.card (Fin (n / 2 - n / 2 / 2) → Fin (n / 2 / 2) → ZMod 2) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    _ ≤ _ := hle
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.lean (@Qwert-ly)
section
-- Adapted from proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H2.R1.H1.lean (same author, adding n <= 1).

-- Credit: @Qwert-ly

/-!
Nilpotent subgroups of the symmetric group

We prove the bound of Roney-Dougal and Tracey, Theorem 3 at p = 2
(arXiv 2503.05416). The main estimate, prime_bound, is uniform over finite
p-groups with faithful permutation actions. It is proved here by counting
quotients on individual orbits, using central sections to control the large
orbits and the number of homomorphisms between projections.

The cover acts blockwise on grids of prime-power axes. Count the
subgroups of each block product before taking its image. A Sylow
subgroup acts faithfully on the axes of its own prime, whose total
size across all primes is bounded by the sum of the block sizes.
-/

noncomputable section
open Equiv Subgroup
open scoped Classical
namespace PermEstimate

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]
  {D : Type} [Group D] [Finite D] {X : Type} [Finite X]

/-!
Weights and commutators

Write w(A) for the exponent of p in the order of a p-group A. All the
bookkeeping for kernels and images can then be done in the natural numbers.
Legendre's formula gives (p - 1) w(G) ≤ n for a faithful action on n points.
-/

section Weights

def wt (p : ℕ) (A : Type) := Nat.log p (Nat.card A)

lemma card_wt (pg : IsPGroup p G) : Nat.card G = p ^ wt p G := by
  obtain ⟨k, hk⟩ := pg.exists_card_eq
  simp only [wt, hk, Nat.log_pow hp.out.one_lt]

omit hp in
lemma wt_le_of_inj {A B : Type} [Finite B] (f : A → B) (hf : Function.Injective f) :
    wt p A ≤ wt p B := Nat.log_mono_right (Nat.card_le_card_of_injective f hf)

omit hp in
lemma wle {A B : Subgroup G} (h : A ≤ B) : wt p A ≤ wt p B :=
  wt_le_of_inj (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

omit hp in
lemma wsub (A : Subgroup G) : wt p A ≤ wt p G := wt_le_of_inj A.subtype A.subtype_injective

lemma wlt (pg : IsPGroup p G) {A B : Subgroup G} (h : A < B) : wt p A < wt p B := by
  have h' : Nat.card A < Nat.card B := lt_of_not_ge fun he =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le he)
  rw [card_wt (pg.to_subgroup A), card_wt (pg.to_subgroup B)] at h'
  exact (pow_lt_pow_iff_right₀ hp.out.one_lt).mp h'

omit hp in
lemma wtop (G : Type) [Group G] : wt p (⊤ : Subgroup G) = wt p G := by
  simp only [wt, Subgroup.card_top]

omit hp in
lemma wbot (G : Type) [Group G] : wt p (⊥ : Subgroup G) = 0 := by simp [wt]

lemma wmul {A B E : Type} [Group A] [Group B] [Group E] [Finite A] [Finite B] [Finite E]
    (pa : IsPGroup p A) (pb : IsPGroup p B) (pe : IsPGroup p E)
    (h : Nat.card A = Nat.card B * Nat.card E) :
    wt p A = wt p B + wt p E := by
  rw [card_wt pa, card_wt pb, card_wt pe, ← pow_add] at h
  exact Nat.pow_right_injective hp.out.one_lt h

omit hp [Finite G] [Finite D] in
lemma wmap_inj (A : Subgroup G) (f : G →* D) (hf : Function.Injective f) :
    wt p (A.map f) = wt p A := by rw [wt, wt, Subgroup.card_map_of_injective hf]

omit hp [Finite G] in
lemma wof {A T : Subgroup G} (h : A ≤ T) : wt p (A.subgroupOf T) = wt p A := by
  rw [← wmap_inj _ _ T.subtype_injective, Subgroup.map_subgroupOf_eq_of_le h]

lemma wof_inf (A T : Subgroup G) : wt p (A.subgroupOf T) = wt p (A ⊓ T : Subgroup G) := by
  rw [← wof (inf_le_right : A ⊓ T ≤ T)]
  congr 2
  ext x
  exact ⟨fun h => ⟨h, x.property⟩, fun h => h.1⟩

lemma wmap (pg : IsPGroup p G) (f : G →* D) (A : Subgroup G) :
    wt p A = wt p (A.map f) + wt p (A ⊓ f.ker : Subgroup G) := by
  refine wmul (pg.to_subgroup A) ((pg.to_subgroup A).map f) (pg.to_subgroup _) ?_
  rw [← Subgroup.relIndex_ker, ← Subgroup.map_subgroupOf_eq_of_le
    (inf_le_left : A ⊓ f.ker ≤ A), Subgroup.card_map_of_injective A.subtype_injective]
  have h : (A ⊓ f.ker).subgroupOf A = f.ker.subgroupOf A := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  rw [h, relIndex, Subgroup.index_mul_card]

lemma wrange (pg : IsPGroup p G) (f : G →* D) :
    wt p G = wt p f.range + wt p f.ker := by
  have hh : (⊤ : Subgroup G).map f = f.range := by ext; simp [MonoidHom.mem_range]
  simpa only [wtop, hh, top_inf_eq] using wmap pg f ⊤

lemma wquot (pg : IsPGroup p G) (B : Subgroup G) [B.Normal] :
    wt p G = wt p (G ⧸ B) + wt p B :=
  wmul pg (pg.to_quotient B) (pg.to_subgroup B) (B.card_eq_card_quotient_mul_card_subgroup)

lemma wpre (pg : IsPGroup p G) (f : G →* D) (hf : Function.Surjective f) (B : Subgroup D) :
    wt p (B.comap f) = wt p B + wt p f.ker := by
  rw [wmap pg f, Subgroup.map_comap_eq_self_of_surjective hf, inf_eq_right.mpr
    (show f.ker ≤ B.comap f from fun x hx => show f x ∈ B by rw [f.mem_ker.mp hx]; exact B.one_mem)]

lemma wperm (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    (p - 1) * wt p G ≤ Nat.card X ∧
    (0 < Nat.card X → (p - 1) * wt p G < Nat.card X) := by
  let := Fintype.ofFinite X
  have h : Nat.card G ∣ Nat.card (Perm X) := by
    have := (⊤ : Subgroup G).map ρ |>.card_subgroup_dvd_card
    rwa [Subgroup.card_map_of_injective hi, Subgroup.card_top] at this
  rw [card_wt pg, Nat.card_eq_fintype_card (α := Perm X), Fintype.card_perm,
      ← Nat.card_eq_fintype_card] at h
  have hw := Nat.mul_le_mul_left (p - 1)
    ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h)
  constructor
  · exact hw.trans ((sub_one_mul_padicValNat_factorial (p := p) (Nat.card X)).le.trans
      (Nat.sub_le _ _))
  · exact fun hpos => hw.trans_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hpos.ne')

lemma wperm_le (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    wt p G ≤ Nat.card X :=
  (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt)).trans (wperm pg ρ hi).1

section
omit [Finite G] [Finite D]

def ModComm (A B C : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x * y * x⁻¹ * y⁻¹ ∈ C

lemma ModComm.symm {A B C : Subgroup G} (h : ModComm A B C) : ModComm B A C := by
  intro x hx y hy
  convert C.inv_mem (h y hy x hx) using 1
  group

lemma ModComm.mono {A B C A' B' C' : Subgroup G} (h : ModComm A B C)
    (ha : A' ≤ A) (hb : B' ≤ B) (hc : C ≤ C') : ModComm A' B' C' :=
  fun x hx y hy => hc (h x (ha hx) y (hb hy))

lemma ModComm.restrict {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) :
    ModComm (A.subgroupOf T) (B.subgroupOf T) (C.subgroupOf T) :=
  fun x hx y hy => h x hx y hy

lemma ModComm.map {A B C : Subgroup G} (h : ModComm A B C) (f : G →* D) :
    ModComm (A.map f) (B.map f) (C.map f) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_, h x hx y hy, by simp⟩

lemma ModComm.cut {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) [T.Normal] :
    ModComm (A ⊓ T) B (C ⊓ T) := by
  intro x hx y hy
  refine ⟨h x hx.1 y hy, ?_⟩
  rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
  exact T.mul_mem hx.2 (Subgroup.Normal.conj_mem inferInstance _ (T.inv_mem hx.2) y)

lemma ModComm.both {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) [T.Normal] :
    ModComm (A ⊓ T) (B ⊓ T) (C ⊓ T) :=
  (h.cut T).mono le_rfl inf_le_left le_rfl
end

lemma coatom_index (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T) :
    T.Normal ∧ T.index = p := by
  have := pg.isNilpotent
  have nt := NormalizerCondition.normal_of_coatom T Group.normalizerCondition_of_isNilpotent ht
  refine ⟨nt, ?_⟩
  have hd : p ∣ Nat.card (G ⧸ T) :=
    (pg.to_quotient T).card_eq_or_dvd.resolve_left (by
      rw [← T.index_eq_card, Subgroup.index_eq_one]
      exact ht.ne_top)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hx' : ⊥ < Subgroup.zpowers x := by
    rw [bot_lt_iff_ne_bot, ← Subgroup.one_lt_card_iff_ne_bot, Nat.card_zpowers, hx]
    exact hp.out.one_lt
  have hle := (Subgroup.comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective T)).mpr hx'
  have hb : (⊥ : Subgroup (G ⧸ T)).comap (QuotientGroup.mk' T) = T := QuotientGroup.ker_mk' T
  rw [hb] at hle
  have he := ht.2 _ hle
  have hxt : Subgroup.zpowers x = ⊤ := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective T)
    rw [he, Subgroup.comap_top]
  rw [T.index_eq_card, ← hx, ← Nat.card_zpowers, hxt, card_top]

lemma coatom_ab (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T) :
    ModComm ⊤ ⊤ T := by
  obtain ⟨nt, hi⟩ := coatom_index pg ht
  let q := QuotientGroup.mk' T
  have : IsCyclic (G ⧸ T) :=
    isCyclic_of_prime_card (by rw [← T.index_eq_card, hi])
  intro x _ y _
  rw [← QuotientGroup.ker_mk' T, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    IsMulCommutative.is_comm.comm (q x) (q y)]
  dsimp only [q]
  group

lemma w_inter (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T)
    (A : Subgroup G) :
    wt p A = wt p (A.subgroupOf T) + if A ≤ T then 0 else 1 := by
  obtain ⟨nt, hi⟩ := coatom_index pg ht
  split_ifs with h
  · rw [wof h, add_zero]
  let q := QuotientGroup.mk' T
  have he : A.map q ≠ ⊥ := by
    intro he
    apply h
    rw [← QuotientGroup.ker_mk' T]
    intro x hx
    exact (show q x ∈ (⊥ : Subgroup (G ⧸ T)) from he ▸ Subgroup.mem_map_of_mem q hx)
  have h1 := wlt (pg.to_quotient T) (bot_lt_iff_ne_bot.mpr he)
  rw [wbot] at h1
  have h2 := wsub (p := p) (A.map q)
  have h3 : wt p (G ⧸ T) = 1 := by rw [wt, ← T.index_eq_card, hi, show Nat.log p p = 1 by simpa using Nat.log_pow hp.out.one_lt 1]
  have h4 := wmap pg q A
  rw [show q.ker = T from QuotientGroup.ker_mk' T] at h4
  rw [wof_inf]
  omega

end Weights

/-!
Invariant sets and blocks

We keep the permutation representation explicit, since later several actions
of the same group occur together. For a nontrivial transitive action, a
maximal subgroup containing a point stabilizer has p equal orbits. A Frame
stores this subgroup together with a distinguished point.
-/

section Actions

section
omit [Finite G] [Finite D] [Finite X]

def Reach (ρ : G →* Perm X) (x : X) : Set X := {y | ∃ g : G, ρ g x = y}

def TransitiveOn (ρ : G →* Perm X) : Prop := ∀ x y : X, y ∈ Reach ρ x

def Pres (ρ : G →* Perm X) (s : Set X) : Prop := ∀ g : G, ∀ x ∈ s, ρ g x ∈ s

variable {ρ : G →* Perm X} {s : Set X}

lemma reach_self (ρ : G →* Perm X) (x : X) : x ∈ Reach ρ x := ⟨1, by simp⟩

lemma pres_reach (ρ : G →* Perm X) (x : X) : Pres ρ (Reach ρ x) := by
  rintro g _ ⟨h,rfl⟩
  exact ⟨g*h, by simp⟩

lemma Pres.iff (h : Pres ρ s) (g : G) (x : X) : ρ g x ∈ s ↔ x ∈ s := by
  refine ⟨fun hx => ?_, h g x⟩
  simpa using h g⁻¹ _ hx

lemma Pres.compl (h : Pres ρ s) : Pres ρ sᶜ :=
  fun g x hx => mt (h.iff g x).mp hx

def cut (h : Pres ρ s) : G →* Perm s where
  toFun g := (ρ g).subtypePerm (h.iff g)
  map_one' := by ext x; simp
  map_mul' g k := by ext x; simp; rfl

lemma cut_apply (h : Pres ρ s) (g : G) (x : s) : (cut h g x).val = ρ g x.val := rfl

def proj (h : Pres ρ s) := (cut h).rangeRestrict

lemma onto_proj (h : Pres ρ s) : Function.Surjective (proj h) :=
  (cut h).rangeRestrict_surjective

lemma proj_apply (h : Pres ρ s) (g : G) (x : s) : ((proj h g).val x).val = ρ g x.val := rfl

lemma proj_ker (h : Pres ρ s) {g : G} : g ∈ (proj h).ker ↔ ∀ x ∈ s, ρ g x = x := by
  constructor
  · intro hg x hx
    have hh : proj h g = 1 := hg
    exact congrArg (fun u : (cut h).range => (u.val ⟨x,hx⟩).val) hh
  · intro hg
    apply (proj h).mem_ker.mpr
    exact Subtype.ext (Equiv.ext fun x => Subtype.ext (hg x.val x.property))

lemma cuts_inj (hi : Function.Injective ρ) (h : Pres ρ s) :
    (proj h).ker ⊓ (proj h.compl).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  apply hi
  rw [map_one]
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · exact (proj_ker h).mp hg.1 x hx
  · exact (proj_ker h.compl).mp hg.2 x hx

lemma transitive_reach (ρ : G →* Perm X) (x : X) :
    TransitiveOn (cut (pres_reach ρ x)).range.subtype := by
  rintro ⟨_,a,ha⟩ ⟨_,b,hb⟩
  subst_vars
  refine ⟨proj (pres_reach ρ x) (b*a⁻¹), ?_⟩
  apply Subtype.ext
  change ρ (b*a⁻¹) (ρ a x) = ρ b x
  simp

lemma transitive_all (ht : TransitiveOn ρ) (x : X) : Reach ρ x = Set.univ :=
  Set.eq_univ_of_forall (ht x)

lemma reach_iff (ρ : G →* Perm X) {x y : X} (hy : y ∈ Reach ρ x) :
    Reach ρ y = Reach ρ x := by
  obtain ⟨g,rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*g, by simp⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u*g⁻¹, by simp⟩

lemma reach_proj (h : Pres ρ s) (x : s) :
    Nat.card (Reach (cut h).range.subtype x) = Nat.card (Reach ρ x.val) := by
  let f : Reach (cut h).range.subtype x → Reach ρ x.val := fun z => by
    refine ⟨z.val.val, ?_⟩
    obtain ⟨g,hg⟩ := z.property
    obtain ⟨a,rfl⟩ := onto_proj h g
    exact ⟨a, congrArg Subtype.val hg⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Reach ρ x.val => z.val) he))
  · rintro ⟨_,g,rfl⟩
    exact ⟨⟨_,proj h g,rfl⟩,rfl⟩

end

lemma cut_weights {ρ : G →* Perm X} {s : Set X} (pg : IsPGroup p G)
    (hi : Function.Injective ρ) (h : Pres ρ s) (A : Subgroup G) :
    wt p A = wt p (A.map (proj h)) +
      wt p ((A ⊓ (proj h).ker).map (proj h.compl)) := by
  rw [wmap pg (proj h) A, wmap pg (proj h.compl) (A ⊓ _),
    inf_assoc, cuts_inj hi h, inf_bot_eq, wbot, add_zero]

lemma size_add (s : Set X) : Nat.card s + Nat.card (sᶜ : Set X) = Nat.card X :=
  Set.ncard_add_ncard_compl s

lemma size_pos {s : Set X} {x : X} (hx : x ∈ s) : 0 < Nat.card s :=
  Finite.card_pos_iff.mpr ⟨⟨x,hx⟩⟩

omit [Finite G] in
lemma intransitive {ρ : G →* Perm X} (ht : ¬TransitiveOn ρ) :
    ∃ s : Set X, Pres ρ s ∧ 0 < Nat.card s ∧ 0 < Nat.card (sᶜ : Set X) := by
  unfold TransitiveOn at ht
  push Not at ht
  obtain ⟨x,y,hy⟩ := ht
  exact ⟨Reach ρ x, pres_reach ρ x, size_pos (reach_self ρ x), size_pos (s := (Reach ρ x)ᶜ)
    (x := y) hy⟩

section
variable {ρ : G →* Perm X}

def fixSub (ρ : G →* Perm X) (x : X) : Subgroup G :=
  letI := MulAction.compHom X ρ
  MulAction.stabilizer G x

omit [Finite G] [Finite X] in
lemma reach_card_mul (ρ : G →* Perm X) (x : X) :
    Nat.card (Reach ρ x) * Nat.card (fixSub ρ x) = Nat.card G := by
  let := MulAction.compHom X ρ
  have hc : Nat.card (Reach ρ x) = (fixSub ρ x).index :=
    (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)).trans
      (Subgroup.index_eq_card _).symm
  rw [hc, Subgroup.index_mul_card]

lemma reach_size (ρ : G →* Perm X) (x : X) {T : Subgroup G} (h : fixSub ρ x ≤ T) :
    Nat.card (Reach ρ x) = T.index * Nat.card (Reach (ρ.comp T.subtype) x) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := fixSub ρ x))
  have hh : Nat.card (fixSub (ρ.comp T.subtype) x) = Nat.card (fixSub ρ x) := by
    change Nat.card ((fixSub ρ x).subgroupOf T) = _
    rw [← T.card_subtype, Subgroup.map_subgroupOf_eq_of_le h]
  rw [reach_card_mul, mul_assoc, ← hh, reach_card_mul, Subgroup.index_mul_card]

structure Frame (ρ : G →* Perm X) (p : ℕ) where
  T : Subgroup G
  maxT : IsCoatom T
  normal : T.Normal
  idx : T.index = p
  stabilizers : ∀ x, fixSub ρ x ≤ T
  trans : TransitiveOn ρ
  faithful : Function.Injective ρ
  point : X

lemma frame_exists (pg : IsPGroup p G) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (hn : 1 < Nat.card X) : Nonempty (Frame ρ p) := by
  have := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := ht x y
  have hfix : fixSub ρ x ≠ ⊤ := by
    intro he
    have h : g ∈ fixSub ρ x := he.symm ▸ Subgroup.mem_top g
    exact hxy ((show ρ g x = x from h).symm.trans hg)
  obtain ⟨T,hT,hle⟩ := (eq_top_or_exists_le_coatom (fixSub ρ x)).resolve_left hfix
  obtain ⟨nt,it⟩ := coatom_index pg hT
  refine ⟨⟨T,hT,nt,it,?_,ht,hi,x⟩⟩
  intro z k hk
  obtain ⟨a,rfl⟩ := ht x z
  change ρ k (ρ a x) = ρ a x at hk
  have hka : a⁻¹*k*a ∈ fixSub ρ x := by
    change ρ (a⁻¹*k*a) x = x
    simp [hk]
  have hm := nt.conj_mem _ (hle hka) a
  rwa [show a * (a⁻¹ * k * a) * a⁻¹ = k by group] at hm

namespace Frame
variable (b : Frame ρ p)

abbrev action := ρ.comp b.T.subtype
abbrev block := Reach b.action b.point

omit hp [Finite G] [Finite X] in
lemma invariant : Pres b.action b.block := pres_reach _ _

omit hp in
lemma block_size (x : X) : Nat.card X = p * Nat.card (Reach b.action x) := by
  have h := reach_size ρ x (b.stabilizers x)
  rw [transitive_all b.trans, Nat.card_univ, b.idx] at h
  exact h

lemma size : Nat.card X = p * Nat.card b.block := b.block_size _

omit hp [Finite G] in
lemma pos : 0 < Nat.card b.block := size_pos (reach_self _ _)

lemma small : Nat.card b.block < Nat.card X := by
  rw [b.size]
  exact lt_mul_of_one_lt_left b.pos hp.out.one_lt

omit hp [Finite G] [Finite X] in
lemma out (t : G) (ht : t ∉ b.T) (x : X) (hx : x ∈ b.block) :
    ρ t x ∈ (b.blockᶜ : Set X) := by
  obtain ⟨g,rfl⟩ := hx
  rintro ⟨k,hk⟩
  change ρ k.val b.point = ρ t (ρ g.val b.point) at hk
  have hkg : k.val⁻¹ * (t * g.val) ∈ fixSub ρ b.point := by
    change ρ (k.val⁻¹ * (t * g.val)) b.point = b.point
    simp [← hk]
  apply ht
  have hm := b.T.mul_mem (b.T.mul_mem k.property (b.stabilizers _ hkg))
    (b.T.inv_mem g.property)
  simpa [mul_assoc] using hm

omit hp [Finite G] [Finite X] in
lemma shift (t : G) (ht : t ∉ b.T) (x : X) : ∃ (i : ℤ) (y : X), y ∈ b.block ∧
    ρ (t^i) y = x := by
  have nt := b.normal
  have he : b.T ⊔ Subgroup.zpowers t = ⊤ := by
    apply b.maxT.2
    exact lt_of_le_not_ge le_sup_left (fun h => ht (h ((show Subgroup.zpowers t ≤ b.T ⊔ Subgroup.zpowers t from le_sup_right) (Subgroup.mem_zpowers t))))
  obtain ⟨g,hg⟩ := b.trans b.point x
  obtain ⟨a,⟨i,rfl⟩,k,hk,rfl⟩ :=
    (Subgroup.mem_sup_of_normal_right (s := Subgroup.zpowers t) (t := b.T)).mp
      (show g ∈ Subgroup.zpowers t ⊔ b.T by rw [sup_comm, he]; trivial)
  exact ⟨i,ρ k b.point,⟨⟨k,hk⟩,rfl⟩,by simpa using hg⟩

end Frame
end

end Actions

/-!
Projections of normal subgroups

On a distinguished block, part is the image of the intersection with the
block kernel. The subgroup single comes from elements fixing all other
blocks pointwise. An element moving the blocks relates these projections
through its commutators.
-/

section Frames

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

abbrev F := (cut b.invariant).range
abbrev first := proj b.invariant
abbrev rest := proj b.invariant.compl
abbrev part (A : Subgroup G) := (A.subgroupOf b.T).map b.first
abbrev single (A : Subgroup G) := (A.subgroupOf b.T ⊓ b.rest.ker).map b.first

omit hp [Finite G] [Finite X] in
lemma sub_inj : Function.Injective b.action := b.faithful.comp b.T.subtype_injective

lemma trans_F : TransitiveOn b.F.subtype := transitive_reach b.action b.point

lemma pg_F (pg : IsPGroup p G) : IsPGroup p b.F :=
  (pg.to_subgroup b.T).of_surjective b.first (onto_proj b.invariant)

lemma F_bound (pg : IsPGroup p G) : (p - 1) * wt p b.F < Nat.card b.block :=
  (wperm (b.pg_F pg) _ b.F.subtype_injective).2 b.pos

lemma F_top : b.part ⊤ = ⊤ :=
  Subgroup.map_top_of_surjective _ (onto_proj b.invariant)

lemma part_normal (A : Subgroup G) [A.Normal] : (b.part A).Normal :=
  Subgroup.Normal.map inferInstance _ (onto_proj b.invariant)

lemma single_normal (A : Subgroup G) [A.Normal] : (b.single A).Normal :=
  Subgroup.Normal.map inferInstance _ (onto_proj b.invariant)

lemma part_comm {A B C : Subgroup G} (h : ModComm A B C) :
    ModComm (b.part A) (b.part B) (b.part C) :=
  (h.restrict b.T).map b.first

lemma single_comm {A B C : Subgroup G} (h : ModComm A B C) :
    ModComm (b.single A) (b.part B) (b.single C) :=
  ((h.restrict b.T).cut b.rest.ker).map b.first

lemma single_le (A : Subgroup G) : b.single A ≤ b.part A := Subgroup.map_mono inf_le_left

lemma single_weight (pg : IsPGroup p G) (A : Subgroup G) :
    wt p (b.single A) = wt p (A.subgroupOf b.T ⊓ b.rest.ker : Subgroup b.T) := by
  have h := wmap (pg.to_subgroup b.T) b.first (A.subgroupOf b.T ⊓ b.rest.ker)
  rw [inf_assoc, inf_comm b.rest.ker, cuts_inj b.sub_inj b.invariant, inf_bot_eq, wbot,
    add_zero] at h
  exact h.symm

omit hp [Finite G] [Finite X] in
lemma outside {H : Subgroup G} (h : ¬ H ≤ b.T) : ∃ t ∈ H, t ∉ b.T := by
  by_contra! hn
  exact h (fun x hx => hn x hx)

lemma single_killed {A H B : Subgroup G} (h : ModComm A H B) (hm : ¬ H ≤ b.T) :
    b.single A ≤ b.part B := by
  obtain ⟨t,ht,hto⟩ := b.outside hm
  rintro _ ⟨g,⟨hg,hk⟩,rfl⟩
  have ht' : t⁻¹ ∉ b.T := fun he => hto (b.T.inv_mem_iff.mp he)
  have hc : g.val*t*g.val⁻¹*t⁻¹ ∈ b.T := by
    rw [mul_assoc, mul_assoc, ← mul_assoc t]
    exact b.T.mul_mem g.property (b.normal.conj_mem _ (b.T.inv_mem g.property) t)
  refine ⟨⟨_,hc⟩, h g.val hg t ht, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change ρ (g.val*t*g.val⁻¹*t⁻¹) x.val = ρ g.val x.val
  have hfix := (proj_ker b.invariant.compl).mp (b.rest.ker.inv_mem hk)
    _ (b.out t⁻¹ ht' x.val x.property)
  change ρ g.val⁻¹ (ρ t⁻¹ x.val) = ρ t⁻¹ x.val at hfix
  simp only [map_mul, Perm.mul_apply, hfix]
  simp

lemma comm_bound (pg : IsPGroup p G) {A H B : Subgroup G}
    (h : ModComm A H B) (hm : ¬ H ≤ b.T) :
    wt p (A.subgroupOf b.T) ≤ wt p b.F + wt p B := by
  obtain ⟨t,ht,hto⟩ := b.outside hm
  let code : A.subgroupOf b.T → b.F × B := fun x =>
    (b.first x.val, ⟨_, h x.val.val x.property t ht⟩)
  have hinj : Function.Injective code := by
    intro x y he
    have hpj : b.first x.val = b.first y.val := congrArg Prod.fst he
    have hc : x.val.val*t*x.val.val⁻¹*t⁻¹ = y.val.val*t*y.val.val⁻¹*t⁻¹ :=
      congrArg (fun u : b.F × B => u.2.val) he
    let z : b.T := y.val⁻¹*x.val
    have hz : z ∈ b.first.ker := by
      rw [MonoidHom.mem_ker, show z = y.val⁻¹*x.val from rfl, map_mul, map_inv, hpj, inv_mul_cancel]
    have hc' : Commute z.val t := by
      change y.val.val⁻¹ * x.val.val * t = t * (y.val.val⁻¹ * x.val.val)
      calc
        _ = y.val.val⁻¹ * (x.val.val*t*x.val.val⁻¹*t⁻¹) * t * x.val.val := by group
        _ = _ := by rw [hc]; group
    have hfix : ρ z.val = ρ 1 := by
      rw [map_one]
      apply Equiv.ext
      intro v
      obtain ⟨i,u,hu,rfl⟩ := b.shift t hto v
      change ρ z.val (ρ (t^i) u) = ρ (t^i) u
      have he' : ρ z.val u = u := (proj_ker b.invariant).mp hz u hu
      rw [← Perm.mul_apply, ← map_mul, (hc'.zpow_right i).eq, map_mul, Perm.mul_apply, he']
    exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp (b.faithful hfix)).symm)
  have hle := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, card_wt ((pg.to_subgroup b.T).to_subgroup _),
      card_wt (b.pg_F pg), card_wt (pg.to_subgroup B), ← pow_add] at hle
  exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp hle

lemma double_swap (h2 : p = 2) (t : G) (ht : t ∉ b.T) :
    ∀ x ∈ (b.blockᶜ : Set X), ρ t x ∈ b.block := by
  have ht' : t⁻¹ ∉ b.T := fun he => ht (b.T.inv_mem_iff.mp he)
  have he : ρ t⁻¹ '' b.block = b.blockᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact b.out _ ht' x hx
    · rw [Set.ncard_image_of_injective _ (ρ t⁻¹).injective, ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq]
      have hsize := b.size
      subst p
      have := size_add b.block
      omega
  rw [← he]
  rintro _ ⟨x,hx,rfl⟩
  simpa using hx

lemma two_weights (pg : IsPGroup p G) (h2 : p = 2) (A : Subgroup G) [na : A.Normal] :
    wt p (A.subgroupOf b.T) = wt p (b.part A) + wt p (b.single A) := by
  rw [b.single_weight pg, wmap (pg.to_subgroup b.T) b.first (A.subgroupOf b.T)]
  congr 1
  obtain ⟨t,_,ht⟩ := SetLike.exists_of_lt b.maxT.lt_top
  have ht' : t⁻¹ ∉ b.T := fun he => ht (b.T.inv_mem_iff.mp he)
  have aux (s u : Set X) (hs : Pres b.action s) (hu : Pres b.action u)
      (hsu : ∀ x ∈ u, ρ t⁻¹ x ∈ s) :
      wt p (A.subgroupOf b.T ⊓ (proj hs).ker : Subgroup b.T) ≤
      wt p (A.subgroupOf b.T ⊓ (proj hu).ker : Subgroup b.T) := by
    let f : (A.subgroupOf b.T ⊓ (proj hs).ker : Subgroup b.T) →
        (A.subgroupOf b.T ⊓ (proj hu).ker : Subgroup b.T) := fun g =>
      ⟨⟨_, b.normal.conj_mem _ g.val.property t⟩, na.conj_mem _ g.property.1 t,
        (proj_ker hu).mpr (by
          intro x hx
          have he := (proj_ker hs).mp g.property.2 _ (hsu x hx)
          change ρ g.val.val (ρ t⁻¹ x) = ρ t⁻¹ x at he
          change ρ (t*g.val.val*t⁻¹) x = x
          simp only [map_mul, Perm.mul_apply, he]
          simp)⟩
    apply wt_le_of_inj f
    intro a c he
    have hq : t * a.val.val * t⁻¹ = t * c.val.val * t⁻¹ :=
      congrArg (fun g => g.val.val) he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel hq)))
  exact le_antisymm (aux _ _ b.invariant b.invariant.compl (b.double_swap h2 _ ht'))
    (aux _ _ b.invariant.compl b.invariant (b.out _ ht'))

end Frame

end Frames

/-!
Two simultaneous bounds for p equal to two or three

If normal subgroups A and K commute modulo B, their weights sum to at most
2n/p + 2w(B). In particular an abelian quotient has weight at most n/p.
For a transitive group a quotient of weight greater than n/p has center of
weight at most n/(2p). In the two-block case the second assertion uses both
assertions on the smaller action.
-/

section CD

/-- Bound on two subgroups which commute modulo a third one. -/
def ComBound (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (A K B : Subgroup G), A.Normal → K.Normal → B.Normal → ModComm A K B →
    p * (wt p A + wt p K) ≤ 2*n + 2*p*wt p B

def UpBound (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (K B : Subgroup G), K.Normal → B.Normal → ModComm K ⊤ B →
    n + p*wt p B < p*wt p G → 2*p*wt p K ≤ n + 2*p*wt p B

def Bounds (p n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type) [Finite X] (ρ : G →* Perm X),
    Nat.card X = n → IsPGroup p G → Function.Injective ρ →
    ComBound p n G ∧ (TransitiveOn ρ → UpBound p n G)

lemma split_comm (pg : IsPGroup p G) (ρ : G →* Perm X)
    (hi : Function.Injective ρ) (s : Set X) (hs : Pres ρ s)
    (c1 : ComBound p (Nat.card s) (cut hs).range)
    (c2 : ComBound p (Nat.card (sᶜ : Set X)) (cut hs.compl).range) :
    ComBound p (Nat.card X) G := by
  intro A K B na nk nb h
  have h1 := c1 _ _ _ (na.map _ (onto_proj hs)) (nk.map _ (onto_proj hs))
    (nb.map _ (onto_proj hs)) (h.map (proj hs))
  have h2 := c2 _ _ _ ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((h.both (proj hs).ker).map (proj hs.compl))
  rw [cut_weights pg hi hs A, cut_weights pg hi hs K, cut_weights pg hi hs B,
    ← size_add s]
  nlinarith only [h1,h2]

lemma proper_split_comm (pg : IsPGroup p G) (ρ : G →* Perm X)
    (hi : Function.Injective ρ) (s : Set X) (hs : Pres ρ s)
    (hs1 : 0 < Nat.card s) (hs2 : 0 < Nat.card (sᶜ : Set X))
    (ih : ∀ m < Nat.card X, Bounds p m) :
    ComBound p (Nat.card X) G := by
  have h := size_add s
  exact split_comm pg ρ hi s hs
    (ih _ (by omega : Nat.card s < Nat.card X) _ _ (cut hs).range.subtype rfl
      (pg.of_surjective _ (onto_proj hs)) (cut hs).range.subtype_injective).1
    (ih _ (by omega : Nat.card (sᶜ : Set X) < Nat.card X) _ _ (cut hs.compl).range.subtype rfl
      (pg.of_surjective _ (onto_proj hs.compl)) (cut hs.compl).range.subtype_injective).1

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

lemma heavy_comm (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (A K B : Subgroup G) [na : A.Normal] [nk : K.Normal] [nb : B.Normal]
    (h : ModComm A K B) (hm : ¬A ≤ b.T) :
    p * (wt p A + wt p K) ≤ 2 * Nat.card X + 2*p*wt p B := by
  have sz := b.size
  have hF := b.F_bound pg
  have wa : wt p A ≤ wt p (A.subgroupOf b.T) + 1 := by
    rw [w_inter pg b.maxT A, if_neg hm]
  have wk : wt p K ≤ wt p (K.subgroupOf b.T) + 1 := by
    rw [w_inter pg b.maxT K]; split <;> omega
  have wb : wt p (B.subgroupOf b.T) ≤ wt p B := by rw [wof_inf]; exact wle inf_le_left
  rcases hp23 with rfl | rfl
  · have ta := b.two_weights pg rfl A
    have tk := b.two_weights pg rfl K
    have tb := b.two_weights pg rfl B
    have ua : wt 2 (b.part A) ≤ wt 2 b.F := wsub _
    have uk : wt 2 (b.part K) ≤ wt 2 b.F := wsub _
    have vk := wle (p := 2) (b.single_killed h.symm hm)
    by_cases hk : K ≤ b.T
    · have hu := c _ _ _ (b.single_normal A) (b.part_normal K)
        (b.single_normal B) (b.single_comm h)
      have wk' := wof (p := 2) hk
      have hu' : 2 * (wt 2 (b.single A) + wt 2 (b.part K)) ≤
          2 * Nat.card b.block + 2*2*wt 2 (b.single B) := hu
      omega
    · have va := wle (p := 2) (b.single_killed h hk)
      omega
  · have hg := (wperm pg ρ b.faithful).2 (by have := b.pos; omega)
    have ua := wsub (p := 3) A
    have uk := b.comm_bound pg h.symm hm
    omega

lemma all_comm (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (ct : ComBound p (Nat.card X) b.T) : ComBound p (Nat.card X) G := by
  intro A K B na nk nb h
  by_cases ha : A ≤ b.T
  · by_cases hk : K ≤ b.T
    · have ht := ct _ _ _ (na.subgroupOf _) (nk.subgroupOf _) (nb.subgroupOf _) (h.restrict b.T)
      rw [wof ha, wof hk, wof_inf] at ht
      exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (wle inf_le_left)) _)
    · rw [add_comm (wt p A)]
      exact b.heavy_comm pg hp23 c K A B h.symm hk
  · exact b.heavy_comm pg hp23 c A K B h ha

lemma all_center (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (u : UpBound p (Nat.card b.block) b.F) : UpBound p (Nat.card X) G := by
  intro K B nk nb h hq
  have sz := b.size
  have hF := b.F_bound pg
  have hm : ¬(⊤ : Subgroup G) ≤ b.T :=
    fun hh => b.maxT.ne_top (top_unique hh)
  have wg := w_inter pg b.maxT ⊤
  rw [wtop, if_neg hm] at wg
  have hk : K ≤ b.T := by
    by_contra hn
    have hb := b.comm_bound pg h.symm hn
    rcases hp23 with rfl | rfl <;> omega
  have wk := wof (p := p) hk
  rcases hp23 with rfl | rfl
  · have tg := b.two_weights pg rfl ⊤
    rw [b.F_top, wtop] at tg
    have tg' : wt 2 ((⊤ : Subgroup G).subgroupOf b.T) =
        wt 2 b.F + wt 2 (b.single ⊤) := tg
    have tk := b.two_weights pg rfl K
    have tb := b.two_weights pg rfl B
    have wb := w_inter pg b.maxT B
    have vk := wle (p := 2) (b.single_killed h hm)
    have vb := wle (p := 2) (b.single_le B)
    have cz := c _ _ _ (b.single_normal ⊤) (b.part_normal K)
      (b.single_normal B) (b.single_comm h.symm)
    have cz' : 2 * (wt 2 (b.single ⊤) + wt 2 (b.part K)) ≤
          2 * Nat.card b.block + 2*2*wt 2 (b.single B) := cz
    by_cases hj : Nat.card b.block + 2*wt 2 (b.single B) ≤ 2*wt 2 (b.single ⊤)
    · omega
    · have k1 := b.part_comm h
      have k2 := b.single_comm h
      rw [b.F_top] at k1 k2
      have w1 : Nat.card b.block + 2*wt 2 (b.part B) < 2*wt 2 b.F := by omega
      have w2 : Nat.card b.block + 2*wt 2 (b.single B) < 2*wt 2 b.F := by omega
      have h1 : 2*2*wt 2 (b.part K) ≤ Nat.card b.block + 2*2*wt 2 (b.part B) :=
        u _ _ (b.part_normal K) (b.part_normal B) k1 w1
      have h2 : 2*2*wt 2 (b.single K) ≤ Nat.card b.block + 2*2*wt 2 (b.single B) :=
        u _ _ (b.single_normal K) (b.single_normal B) k2 w2
      omega
  · have h1 := b.comm_bound pg h hm
    omega

end Frame

theorem both_bounds (hp23 : p = 2 ∨ p = 3) (n : ℕ) : Bounds p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ X _ ρ hn pg hi
    subst n
    by_cases ht : TransitiveOn ρ
    · by_cases hX : 1 < Nat.card X
      · obtain ⟨b⟩ := frame_exists pg hi ht hX
        obtain ⟨c,u⟩ := ih _ b.small _ _ _ rfl (b.pg_F pg) b.F.subtype_injective
        have hs : 0 < Nat.card (b.blockᶜ : Set X) := by
          have := b.small
          have := size_add b.block
          omega
        have ct := proper_split_comm (pg.to_subgroup b.T) b.action b.sub_inj
          b.block b.invariant b.pos hs ih
        exact ⟨b.all_comm pg hp23 c ct, fun _ => b.all_center pg hp23 c (u b.trans_F)⟩
      · have hw : wt p G = 0 := by
          have hw := wperm pg ρ hi
          rcases hp23 with rfl | rfl <;> omega
        constructor
        · intro A K B _ _ _ _
          have ha := wsub (p := p) A
          have hk := wsub (p := p) K
          rw [show wt p A = 0 by omega, show wt p K = 0 by omega]
          simp
        · intro _ K B _ _ _ hq
          simp [hw] at hq
    · obtain ⟨s,hs,h1,h2⟩ := intransitive ht
      exact ⟨proper_split_comm pg ρ hi s hs h1 h2 ih, fun h => (ht h).elim⟩

lemma ab_bound (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (B : Subgroup G) [nb : B.Normal]
    (h : ModComm ⊤ ⊤ B) : p * wt p G ≤ Nat.card X + p*wt p B := by
  have c := (both_bounds hp23 (Nat.card X) G X ρ rfl pg hi).1
    ⊤ ⊤ B inferInstance inferInstance nb h
  rw [wtop] at c
  nlinarith only [c]

lemma center_bound (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (f : G →* D) (hf : Function.Surjective f)
    (h : Nat.card X < p * wt p D) : 2*p*wt p (Subgroup.center D) ≤ Nat.card X := by
  have hg := wrange pg f
  rw [MonoidHom.range_eq_top.mpr hf, wtop] at hg
  let K := (Subgroup.center D).comap f
  have hm : ModComm K ⊤ f.ker := by
    intro x hx y _
    have hx' := Subgroup.mem_center_iff.mp (show f x ∈ Subgroup.center D from hx) (f y)
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hx']
    group
  have hu := (both_bounds hp23 (Nat.card X) G X ρ rfl pg hi).2 ht
    K f.ker inferInstance inferInstance hm (by rw [hg]; nlinarith only [h])
  dsimp only [K] at hu
  rw [wpre pg f hf] at hu
  nlinarith only [hu]

end CD

/-!
Successive kernels on the blocks

Conjugate the first projection by a block mover, killing the previous
projections at each step. The resulting two or three weights add up to
the weight in the block kernel.
-/

section Twists

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

def twist (t : G) : b.T →* b.T where
  toFun x := ⟨_,b.normal.conj_mem _ x.property t⟩
  map_one' := by apply Subtype.ext; change t * 1 * t⁻¹ = 1; group
  map_mul' x y := by
    apply Subtype.ext
    change t * (x.val*y.val) * t⁻¹ = (t*x.val*t⁻¹)*(t*y.val*t⁻¹)
    group

abbrev side (t : G) := b.first.comp (b.twist t)

lemma onto_side (t : G) : Function.Surjective (b.side t) := by
  intro a
  obtain ⟨x,rfl⟩ := onto_proj b.invariant a
  refine ⟨b.twist t⁻¹ x, congrArg b.first ?_⟩
  apply Subtype.ext
  change t * (t⁻¹*x.val*(t⁻¹)⁻¹) * t⁻¹ = x.val
  group

lemma killed_side (t : G) {A B : Subgroup G} (h : ModComm A ⊤ B) :
    (A.subgroupOf b.T ⊓ b.first.ker).map (b.side t) ≤ b.part B := by
  rintro _ ⟨g,⟨hg,hk⟩,rfl⟩
  refine ⟨b.twist t g * g⁻¹, h.symm t trivial g.val hg, ?_⟩
  rw [map_mul, map_inv, b.first.mem_ker.mp hk, inv_one, mul_one]
  rfl

lemma side_kill {t : G} {g : b.T} (h : g ∈ (b.side t).ker)
    (x : X) (hx : x ∈ b.block) :
    ρ g.val (ρ t⁻¹ x) = ρ t⁻¹ x := by
  have he := (proj_ker b.invariant).mp (show b.twist t g ∈ b.first.ker from h) x hx
  change ρ (t*g.val*t⁻¹) x = x at he
  apply (ρ t).injective
  simpa using he

lemma ker_joint (hp23 : p = 2 ∨ p = 3) (t : G) (ht : t ∉ b.T) (g : b.T)
    (hg : g ∈ b.first.ker) (hk : g ∈ (b.side t).ker)
    (hl : p = 3 → g ∈ (b.side (t^2)).ker) : g = 1 := by
  have nt := b.normal
  have htp : t ^ p ∈ b.T := by
    have he : Nat.card (G ⧸ b.T) = p := b.T.index_eq_card.symm.trans b.idx
    rw [← QuotientGroup.ker_mk' b.T, MonoidHom.mem_ker, map_pow]
    have hz : ((QuotientGroup.mk' b.T) t) ^ Nat.card (G ⧸ b.T) = 1 := pow_card_eq_one'
    rwa [he] at hz
  apply Subtype.ext
  apply b.faithful
  change ρ g.val = ρ 1
  rw [map_one]
  apply Equiv.ext
  intro z
  obtain ⟨i,y,hy,rfl⟩ := b.shift t⁻¹ (fun hh => ht (b.T.inv_mem_iff.mp hh)) z
  let j := i % (p : ℤ)
  let k := i / (p : ℤ)
  have hj : 0 ≤ j ∧ j < (p : ℤ) :=
    ⟨Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero),
      Int.emod_lt_of_pos _ (by exact_mod_cast hp.out.pos)⟩
  have he : (t⁻¹)^i = (t^j)⁻¹ * ((t^p)⁻¹)^k := by
    have hz : i = j + (p : ℤ)*k := (Int.emod_add_mul_ediv _ _).symm
    calc
      _ = (t⁻¹)^(j + (p : ℤ)*k) := congrArg (fun a : ℤ => (t⁻¹)^a) hz
      _ = _ := by rw [zpow_add, zpow_mul, inv_zpow, inv_zpow, zpow_natCast]
  rw [he, map_mul, Perm.mul_apply]
  have hu : ρ (((t^p)⁻¹)^k) y ∈ b.block :=
    b.invariant ⟨_,b.T.zpow_mem (b.T.inv_mem htp) k⟩ y hy
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∧ p = 3) with h0|h1|⟨h2,hp3⟩
  · rw [h0,zpow_zero,inv_one,map_one,Perm.one_apply]
    exact (proj_ker b.invariant).mp hg _ hu
  · rw [h1,zpow_one]
    exact b.side_kill hk _ hu
  · rw [h2,show t ^ (2:ℤ) = t^2 by simp]
    exact b.side_kill (hl hp3) _ hu

abbrev mid (t : G) (A : Subgroup G) :=
  (A.subgroupOf b.T ⊓ b.first.ker).map (b.side t)
abbrev lastP (t : G) (A : Subgroup G) :=
  (A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker).map (b.side (t^2))

lemma three_weights (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3) (t : G) (ht : t ∉ b.T)
    (A : Subgroup G) : wt p (A.subgroupOf b.T) =
      wt p (b.part A) + wt p (b.mid t A) + wt p (b.lastP t A) := by
  have he : A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker ⊓ (b.side (t^2)).ker = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun g hg => b.ker_joint hp23 t ht g hg.1.1.2 hg.1.2 (fun _ => hg.2)
  have pt := pg.to_subgroup b.T
  rw [wmap pt b.first (A.subgroupOf b.T), wmap pt (b.side t) (A.subgroupOf b.T ⊓ _),
    wmap pt (b.side (t^2)) (A.subgroupOf b.T ⊓ _ ⊓ _), he, wbot, add_zero, ← add_assoc]

lemma two_last (h2 : p = 2) (t : G) (ht : t ∉ b.T) (A : Subgroup G) :
    wt p (b.lastP t A) = 0 := by
  have he : A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun g hg => b.ker_joint (.inl h2) t ht g hg.1.2 hg.2 (fun h => by omega)
  unfold lastP
  rw [he, Subgroup.map_bot, wbot]
end Frame

end Twists

/-!
An estimate for large transitive orbits

For a central section, normalize the two subgroup weights by the degree.
If their difference is large, the first denominator and second numerator
after splitting into blocks force a deviation from the mean. The quadratic
terms in the score turn this into a uniform gain on at least one block.
-/

section Pot

def energy (x y : ℝ) := 1000 * (x-y) + x^2 + y^2
def score (n a b : ℕ) := energy ((a : ℝ) / n) ((b : ℝ) / n)
def gain : ℝ := 1 / 1000000

lemma score_bdd {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    score n a b ≤ 1002 := by
  have hx : (a : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)
  have hy : (b : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)
  have hx' : 0 ≤ (a : ℝ) / n := by positivity
  have hy' : 0 ≤ (b : ℝ) / n := by positivity
  unfold score energy
  nlinarith only [hx,hx',hy,hy']

lemma score_large {n a b : ℕ} (hn : 0 < n) (h : n + 36*b < 36*a) :
    20 < score n a b := by
  have h' : (n : ℝ) + 36*b < 36*a := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by positivity
  have h'' : (1:ℝ) < 36*((a:ℝ)/n - (b:ℝ)/n) := by
    rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hn']
    linarith
  unfold score energy
  nlinarith only [h'',sq_nonneg ((a:ℝ)/n), sq_nonneg ((b:ℝ)/n)]

lemma energy_secant (x y u v : ℝ) :
    energy u v = energy x y + (1000 + 2*x)*(u-x) + (2*y-1000)*(v-y) +
      (u-x)^2 + (v-y)^2 := by unfold energy; ring

lemma energy_gap {x y a b c d e f : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : 20 < energy x y) (hc : c ≤ b)
    (h1 : 3*x - 1/100000000 ≤ a + c + e) (h2 : b + d + f ≤ 3*y) :
    energy x y + gain ≤ energy a b ∨ energy x y + gain ≤ energy c d ∨
    energy x y + gain ≤ energy e f := by
  have ht : (1:ℝ)/100 < x-y := by unfold energy at h; nlinarith
  have hh : (1:ℝ)/10000 < (x-y)^2 := by nlinarith only [ht]
  have hm : (x-y)^2 ≤ 2*((c-x)^2+(b-y)^2) := by
    nlinarith only [ht,hc,sq_nonneg (c-x+(b-y)), mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ x-y by linarith only [ht]), sq_nonneg (b-c)]
  have hx1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1000+2*x by linarith)
  have hy1 := mul_le_mul_of_nonpos_left h2 (show 2*y-1000 ≤ 0 by linarith)
  by_contra! hn
  unfold gain at hn
  linarith only [hn.1,hn.2.1,hn.2.2,hx',hx1,hy1,hh,hm, energy_secant x y a b,
    energy_secant x y c d, energy_secant x y e f,sq_nonneg (a-x),sq_nonneg (d-y),
    sq_nonneg (e-x),sq_nonneg (f-y)]

lemma score_gain {m n a b a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hs : n = 2*m ∧ a₃ = 0 ∧ b₃ = 0 ∨ n = 3*m)
    (hm : 100000000 ≤ m) (ha : a ≤ n) (hb : b ≤ n)
    (h : 20 < score n a b)
    (h1 : a ≤ a₁+a₂+a₃+1) (h2 : b₁+b₂+b₃ ≤ b) (hc : a₂ ≤ b₁) :
    score n a b + gain ≤ score m a₁ b₁ ∨
    score n a b + gain ≤ score m a₂ b₂ ∨
    score n a b + gain ≤ score m a₃ b₃ := by
  have hm' : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have h1' : (a:ℝ) ≤ a₁+a₂+a₃+1 := by exact_mod_cast h1
  have h2' : (b₁:ℝ)+b₂+b₃ ≤ b := by exact_mod_cast h2
  have hx := div_le_one_of_le₀ (show (a:ℝ) ≤ n by exact_mod_cast ha) (by positivity)
  have hy := div_le_one_of_le₀ (show (b:ℝ) ≤ n by exact_mod_cast hb) (by positivity)
  have hca : (a₂:ℝ)/m ≤ (b₁:ℝ)/m := by gcongr
  unfold score at h ⊢
  have eg (e f : ℝ) := energy_gap (e := e) (f := f) (by positivity) hx (by positivity) hy h hca
    (a := (a₁:ℝ)/m) (d := (b₂:ℝ)/m)
  rcases hs with ⟨rfl,rfl,rfl⟩ | rfl
  · have e := eg (e := (a:ℝ) / (↑(2*m : ℕ) : ℝ)) (f := (b:ℝ) / (↑(2*m : ℕ) : ℝ))
      (by push_cast at h1' h2' ⊢; field_simp; linarith) (by push_cast at h1' h2' ⊢; field_simp; linarith)
    rcases e with e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · unfold gain at e
      linarith
  · exact eg (e := (a₃:ℝ)/m) (f := (b₃:ℝ)/m)
      (by push_cast; field_simp; linarith) (by push_cast; field_simp; linarith)

end Pot

/-!
Iteration and passage to general actions

The score is bounded by 1002. Iterating the gain therefore rules out a
central section of weight greater than n/36 once every orbit exceeds an
absolute threshold. Each orbit contributes additively to this bound.
-/

section Long

def Sections (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (A B : Subgroup G), A.Normal → B.Normal → ModComm A ⊤ B →
    36 * wt p A ≤ n + 36 * wt p B

lemma frame_gain {ρ : G →* Perm X} (b : Frame ρ p) (pg : IsPGroup p G)
    (hp23 : p = 2 ∨ p = 3) (hm : 100000000 ≤ Nat.card b.block)
    (A B : Subgroup G) (na : A.Normal) (nb : B.Normal) (h : ModComm A ⊤ B)
    (hsc : 20 < score (Nat.card X) (wt p A) (wt p B)) :
    ∃ U V : Subgroup b.F, U.Normal ∧ V.Normal ∧ ModComm U ⊤ V ∧
      score (Nat.card X) (wt p A) (wt p B) + gain ≤
        score (Nat.card b.block) (wt p U) (wt p V) := by
  obtain ⟨t,_,ht⟩ := SetLike.exists_of_lt b.maxT.lt_top
  have hs : Nat.card X = 2 * Nat.card b.block ∧ wt p (b.lastP t A) = 0 ∧ wt p (b.lastP t B) = 0 ∨
      Nat.card X = 3 * Nat.card b.block := by
    rcases hp23 with h2|h3
    · exact .inl ⟨b.size.trans (congrArg (· * Nat.card b.block) h2),
        b.two_last h2 t ht A, b.two_last h2 t ht B⟩
    · exact .inr (b.size.trans (congrArg (· * Nat.card b.block) h3))
  have ha := w_inter pg b.maxT A
  have hb := w_inter pg b.maxT B
  rw [b.three_weights pg hp23 t ht] at ha hb
  have hk : wt p (b.mid t A) ≤ wt p (b.part B) := wle (b.killed_side t h)
  have hw := wperm_le pg ρ b.faithful
  have hx := (wsub (p := p) A).trans hw
  have hy := (wsub (p := p) B).trans hw
  have h1 : wt p A ≤ wt p (b.part A) + wt p (b.mid t A) + wt p (b.lastP t A) + 1 := by
    split at ha <;> omega
  have h2 : wt p (b.part B) + wt p (b.mid t B) + wt p (b.lastP t B) ≤ wt p B := by omega
  rcases score_gain hs hm hx hy hsc h1 h2 hk with he | he | he
  · refine ⟨_,_,b.part_normal A,b.part_normal B,?_,he⟩
    simpa only [b.F_top] using b.part_comm h
  · refine ⟨b.mid t A,b.mid t B,
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side t),
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side t),?_,he⟩
    have hc := ((h.restrict b.T).cut b.first.ker).map (b.side t)
    change ModComm (b.mid t A) ((⊤ : Subgroup b.T).map (b.side t)) (b.mid t B) at hc
    rwa [Subgroup.map_top_of_surjective _ (b.onto_side t)] at hc
  · refine ⟨b.lastP t A,b.lastP t B,
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side (t^2)),
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side (t^2)),?_,he⟩
    have hc := (((h.restrict b.T).cut b.first.ker).cut (b.side t).ker).map (b.side (t^2))
    change ModComm (b.lastP t A) ((⊤ : Subgroup b.T).map (b.side (t^2))) (b.lastP t B) at hc
    rwa [Subgroup.map_top_of_surjective _ (b.onto_side (t^2))] at hc

lemma score_iterations (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (A B : Subgroup G) (na : A.Normal) (nb : B.Normal) (h : ModComm A ⊤ B)
    (hsc : 20 < score (Nat.card X) (wt p A) (wt p B))
    (k : ℕ) (hn : 100000000 * 3^k ≤ Nat.card X) :
    score (Nat.card X) (wt p A) (wt p B) + k*gain ≤ 1002 := by
  induction k generalizing G X with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hw := wperm_le pg ρ hi
    exact score_bdd ((wsub A).trans hw) ((wsub B).trans hw)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hn
    have he : 100000000 ≤ 100000000 * 3^k := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨b⟩ := frame_exists pg hi ht (by omega)
    have hm : 100000000 * 3^k ≤ Nat.card b.block := by
      have hs := b.size
      rcases hp23 with rfl | rfl <;> omega
    obtain ⟨U,V,nu,nv,hc,hg⟩ := frame_gain b pg hp23 (he.trans hm) A B na nb h hsc
    have hg0 : 0 < gain := by unfold gain; norm_num
    have hnew : 20 < score (Nat.card b.block) (wt p U) (wt p V) := by linarith
    have hstep := ih (b.pg_F pg) b.F.subtype b.F.subtype_injective b.trans_F U V nu nv hc hnew hm
    push_cast
    linarith

def LongAction (ρ : G →* Perm X) (C : ℕ) := ∀ x, C ≤ Nat.card (Reach ρ x)

lemma all_sections (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ)
    (hl : LongAction ρ (100000000 * 3^k)) :
    Sections p (Nat.card X) G := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing G X with
  | h n ih =>
    subst n
    intro A B na nb h
    by_cases ht : TransitiveOn ρ
    · by_contra! he
      have hu := (wsub (p := p) A).trans (wperm_le pg ρ hi)
      have hpos : 0 < Nat.card X := by omega
      obtain ⟨x⟩ := Finite.card_pos_iff.mp hpos
      have hh := hl x
      rw [transitive_all ht, Nat.card_univ] at hh
      have hsc := score_large hpos he
      have := score_iterations pg hp23 ρ hi ht A B na nb h hsc k hh
      linarith
    obtain ⟨s,hs,h1,h2⟩ := intransitive ht
    have su := size_add s
    have aux (u : Set X) (hu : Pres ρ u) (hu' : Nat.card u < Nat.card X) :
        Sections p (Nat.card u) (cut hu).range := by
      apply ih _ hu' (pg.of_surjective _ (onto_proj hu)) (cut hu).range.subtype
        (cut hu).range.subtype_injective _ rfl
      intro x
      rw [reach_proj hu]
      exact hl x.val
    have hq := h.map (proj hs)
    rw [Subgroup.map_top_of_surjective _ (onto_proj hs)] at hq
    have hq' := ((h.cut (proj hs).ker).map (proj hs.compl))
    rw [Subgroup.map_top_of_surjective _ (onto_proj hs.compl)] at hq'
    have h3 := aux s hs (by omega) _ _ (na.map _ (onto_proj hs)) (nb.map _ (onto_proj hs)) hq
    have h4 := aux sᶜ hs.compl (by omega) _ _ ((Subgroup.normal_inf_normal ..).map _ (onto_proj hs.compl))
      ((Subgroup.normal_inf_normal ..).map _ (onto_proj hs.compl)) hq'
    rw [cut_weights pg hi hs A, cut_weights pg hi hs B]
    linarith only [su,h3,h4]

end Long

/-!
Finite counting

The lemma tally counts a family by a label and its fibers. Formulating
both bounds for indexed families lets us restrict to the realized labels.
-/

section Counting

def cnt (I : Type) : ℝ := Nat.card I

variable {I J : Type} [Finite I] [Finite J]

lemma cnt_nonneg (I : Type) : 0 ≤ cnt I := Nat.cast_nonneg _

omit [Finite I] in
lemma cnt_inj (f : I → J) (hf : Function.Injective f) : cnt I ≤ cnt J :=
  Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)

omit [Finite I] in
lemma cnt_empty [IsEmpty I] : cnt I = 0 := by simp [cnt]

lemma cnt_prod (I J : Type) : cnt (I × J) = cnt I * cnt J := by simp [cnt, Nat.card_prod]

lemma cnt_fun (I J : Type) [Finite I] [Finite J] : cnt (I → J) = cnt J ^ Nat.card I := by
  simp [cnt, Nat.card_fun]

lemma cnt_wt (pg : IsPGroup p G) : cnt G = (p:ℝ) ^ (wt p G : ℝ) := by
  rw [cnt,card_wt pg,Nat.cast_pow,Real.rpow_natCast]

lemma ppos (p : ℕ) [h : Fact p.Prime] : 0 < (p:ℝ) := by exact_mod_cast h.out.pos
lemma pone (p : ℕ) [h : Fact p.Prime] : 1 ≤ (p:ℝ) := by exact_mod_cast h.out.pos
lemma ptwo (p : ℕ) [h : Fact p.Prime] : 2 ≤ (p:ℝ) := by exact_mod_cast h.out.two_le

lemma cnt_fibers (f : I → J) {v : ℝ}
    (hv : ∀ j : J, cnt {i // f i = j} ≤ v) : cnt I ≤ cnt J * v := by
  let := Fintype.ofFinite J
  unfold cnt
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hv j)).trans ?_
  simp [Nat.card_eq_fintype_card]

lemma tally {Y : Type} (f : I → Y) {u v : ℝ} (hv : 0 ≤ v)
    (tags : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective (f ∘ g) → cnt S ≤ u)
    (fiber : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective g →
      (∀ a b, f (g a) = f (g b)) → cnt S ≤ v) :
    cnt I ≤ u * v := by
  let tag : I → Set.range f := Set.rangeFactorization f
  have ht : cnt (Set.range f) ≤ u := by
    have ht : Function.Surjective tag := Set.rangeFactorization_surjective
    apply tags _ (Function.surjInv ht)
    intro a b he
    have hh : tag (Function.surjInv ht a) = tag (Function.surjInv ht b) := Subtype.ext he
    simpa only [Function.rightInverse_surjInv ht _] using hh
  refine (cnt_fibers tag ?_).trans (mul_le_mul_of_nonneg_right ht hv)
  intro j
  apply fiber _ Subtype.val Subtype.val_injective
  intro a b
  exact congrArg Subtype.val (a.property.trans b.property.symm)

lemma pack {Y : Type} [Finite Y] (B : I → Type) [∀ i, Finite (B i)]
    (f : (i : I) → B i → Y)
    (hi : ∀ i j a b, f i a = f j b → i = j)
    (hf : ∀ i, Function.Injective (f i)) {v : ℝ} (hv : ∀ i, v ≤ cnt (B i)) :
    cnt I * v ≤ cnt Y := by
  let := Fintype.ofFinite I
  have h : Function.Injective (fun s : Σ i, B i => f s.1 s.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    obtain rfl := hi i j a b he
    exact congrArg (Sigma.mk i) (hf i he)
  refine le_trans ?_ (cnt_inj _ h)
  unfold cnt
  rw [Nat.card_sigma,Nat.cast_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  simp [Nat.card_eq_fintype_card]

lemma cnt_one [Subsingleton I] : cnt I ≤ 1 := by
  unfold cnt
  exact_mod_cast (Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton I))

lemma cnt_of_unique (h : ∀ i j : I, i = j) : cnt I ≤ 1 :=
  have := Subsingleton.intro h
  cnt_one

omit [Finite J] in
lemma cnt_range (f : I → J) : cnt (Set.range f) ≤ cnt I :=
  Nat.cast_le.mpr (Finite.card_range_le f)

end Counting

/-!
Generating tuples

A tuple of length k suffices when k is at least the missing weight.
At each necessary extension at least half the group is available.
For a group of weight w this gives a bound with exponent w²/4 + 2w
on the total number of subgroups.
-/

section Gen

variable {I : Type} [Finite I]

def Enough (A : Subgroup G) {k : ℕ} (f : Fin k → G) : Prop :=
  ∀ L : Subgroup G, A ≤ L → (∀ i, f i ∈ L) → L = ⊤

lemma many_generators (pg : IsPGroup p G) (A : Subgroup G) (k : ℕ)
    (hk : wt p G ≤ wt p A + k) :
    (cnt G / 2)^k ≤ cnt {f : Fin k → G // Enough A f} := by
  have hc : 0 ≤ cnt G := cnt_nonneg _
  induction k generalizing A with
  | zero =>
    have ha : A = ⊤ := by
      by_contra hn
      have := wlt pg (lt_top_iff_ne_top.mpr hn)
      rw [wtop] at this
      omega
    have : Nonempty {f : Fin 0 → G // Enough A f} :=
      ⟨⟨fun _ => 1, fun L h _ => top_unique (ha ▸ h)⟩⟩
    rw [pow_zero, cnt]
    exact_mod_cast (Nat.card_pos (α := {f : Fin 0 → G // Enough A f}))
  | succ k ih =>
    by_cases ha : A = ⊤
    · have he : ∀ f : Fin (k+1) → G, Enough A f := fun f L h _ => top_unique (ha ▸ h)
      refine le_trans ?_ (cnt_inj (fun f => (⟨f,he f⟩ : {f : Fin (k+1) → G // Enough A f}))
        (fun _ _ h => congrArg Subtype.val h))
      rw [cnt_fun,Nat.card_fin]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    let S := (A : Set G)ᶜ
    have hs : cnt G / 2 ≤ cnt S := by
      have hidx : 2 ≤ A.index := by
        have h1 : A.index ≠ 0 := by rw [A.index_eq_card]; exact Nat.card_pos.ne'
        have h2 := mt Subgroup.index_eq_one.mp ha
        omega
      have hm := Nat.mul_le_mul_left (Nat.card A) hidx
      rw [Subgroup.card_mul_index] at hm
      have hcard : Nat.card A + Nat.card S = Nat.card G := size_add (A : Set G)
      have hu : Nat.card G ≤ 2 * Nat.card S := by omega
      unfold cnt
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hu
    let L (a : S) := A ⊔ Subgroup.zpowers a.val
    have hlt (a : S) : A < L a :=
      lt_of_le_not_ge le_sup_left fun h => a.property
        (Subgroup.zpowers_le.mp ((show Subgroup.zpowers a.val ≤ L a from le_sup_right).trans h))
    let B (a : S) := {f : Fin k → G // Enough (L a) f}
    let f (a : S) (u : B a) : {f : Fin (k+1) → G // Enough A f} :=
      ⟨Fin.cons a.val u.val, fun H hA hmem => u.property H
        (sup_le hA (Subgroup.zpowers_le.mpr (by simpa using hmem 0)))
        (fun i => by simpa using hmem i.succ)⟩
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (cnt G / 2)^k)).trans ?_
    refine pack B f ?_ ?_ ?_
    · intro i j a b he
      exact Subtype.ext (by simpa [f] using congrFun (congrArg Subtype.val he) 0)
    · intro i a b he
      apply Subtype.ext
      funext j
      simpa [f] using congrFun (congrArg Subtype.val he) j.succ
    · exact fun a => ih (L a) (by have := wlt pg (hlt a); omega)

lemma long_generators (pg : IsPGroup p G) {n : ℕ} (hs : Sections p n G) :
    ∃ f : Fin (n / 36) → G, Enough ⊥ f := by
  let A : Subgroup G := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
  have h : ModComm ⊤ ⊤ A := fun x hx y hy => Subgroup.commutator_mem_commutator hx hy
  have ha := hs ⊤ A inferInstance inferInstance h
  rw [wtop] at ha
  have hpos : 0 < cnt G := by rw [cnt]; exact_mod_cast Nat.card_pos
  have hu := many_generators pg A (n/36) (by omega)
  have hp' : 0 < cnt {f : Fin (n/36) → G // Enough A f} :=
    lt_of_lt_of_le (by positivity) hu
  rw [cnt,Nat.cast_pos,Finite.card_pos_iff] at hp'
  obtain ⟨f,hf⟩ := hp'.some
  refine ⟨f, fun L _ hm => ?_⟩
  rcases eq_top_or_exists_le_coatom L with he | ⟨T,ht,hle⟩
  · exact he
  · have hc : A ≤ T := Subgroup.commutator_le.mpr (coatom_ab pg ht)
    exact (ht.ne_top (hf T hc fun i => hle (hm i))).elim

lemma same_order (pg : IsPGroup p G) (H : I → Subgroup G) (hi : Function.Injective H)
    (k : ℕ) (hk : ∀ i, wt p (H i) = k) :
    cnt I ≤ (p:ℝ) ^ ((wt p G : ℝ)^2 / 4 + wt p G) := by
  have hp0 := ppos p
  have hp1 := pone p
  have hp2 := ptwo p
  let B (i : I) := {f : Fin k → H i // Enough ⊥ f}
  let f (i : I) (a : B i) (j : Fin k) := (a.val j).val
  have recover (i : I) (a : B i) :
      Subgroup.closure (Set.range (f i a)) = H i := by
    let L := Subgroup.closure (Set.range (f i a))
    have he : L.subgroupOf (H i) = ⊤ :=
      a.property _ bot_le fun j => Subgroup.subset_closure (Set.mem_range_self j)
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      exact (a.val j).property
    · intro x hx
      exact (show (⟨x,hx⟩ : H i) ∈ L.subgroupOf (H i) by rw [he]; trivial)
  have hh : cnt I * (((p:ℝ)^k / 2)^k) ≤ cnt (Fin k → G) := by
    refine pack B f (fun i j a b he => hi (by rw [← recover i a, ← recover j b, he])) ?_ ?_
    · intro i a b he
      exact Subtype.ext (funext fun j => Subtype.ext (congrFun he j))
    · intro i
      have hw := many_generators (pg.to_subgroup (H i)) ⊥ k (by rw [wbot,hk]; omega)
      rw [cnt, card_wt (pg.to_subgroup (H i)), hk, Nat.cast_pow] at hw
      exact hw
  rw [cnt_fun,Nat.card_fin,cnt_wt pg,div_pow,← pow_mul] at hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have hle : (k:ℝ) ≤ wt p G ∨ IsEmpty I := by
    by_cases he : Nonempty I
    · left
      have h := wsub (p := p) (H he.some)
      rw [hk] at h
      exact_mod_cast h
    · exact .inr (not_nonempty_iff.mp he)
  rcases hle with hle | he
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (p:ℝ)^(k*k))
    refine hh.trans ?_
    calc
      _ ≤ ((p:ℝ) ^ (wt p G : ℝ))^k * (p:ℝ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast (x := (p:ℝ)) (n := k),
          ← Real.rpow_natCast (x := (p:ℝ)) (n := k*k),
          ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        push_cast
        nlinarith only [hle,sq_nonneg ((wt p G:ℝ) - 2*k)]
  · rw [cnt_empty]
    positivity

lemma subgroup_count (pg : IsPGroup p G) :
    cnt (Subgroup G) ≤ (p:ℝ)^((wt p G:ℝ)^2/4+2*wt p G) := by
  have hp0 := ppos p
  let f : Subgroup G → Fin (wt p G + 1) := fun A => ⟨wt p A, Nat.lt_succ_of_le (wsub A)⟩
  calc
    _ ≤ cnt (Fin (wt p G + 1)) * (p:ℝ)^((wt p G:ℝ)^2/4+wt p G) := by
      apply cnt_fibers f
      intro j
      exact same_order pg Subtype.val Subtype.val_injective j.val
        (fun i => congrArg Fin.val i.property)
    _ ≤ (p:ℝ)^(wt p G:ℝ) * (p:ℝ)^((wt p G:ℝ)^2/4+wt p G) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [cnt, Nat.card_fin, Real.rpow_natCast]
      exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := wt p G))).trans
        (Nat.pow_le_pow_left hp.out.two_le _)
    _ = _ := by rw [← Real.rpow_add hp0]; congr 1; ring

end Gen

/-!
Counting homomorphisms with common lifts

Use the upper central series to enlarge a subgroup inside N by one element
at a time. Agreement on the preceding subgroup makes the possible images of
this element differ by members of the center of the target.
-/

section Refine

variable {I : Type} [Finite I]

lemma central_step (pg : IsPGroup p G) (N B : Subgroup G) [N.Normal] (hb : B < N) :
    ∃ x ∈ N, x ∉ B ∧ ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ B := by
  have hmain : ∀ k : ℕ, ¬N ⊓ Subgroup.upperCentralSeries G k ≤ B →
      ∃ x ∈ N, x ∉ B ∧ ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      by_cases hm : N ⊓ Subgroup.upperCentralSeries G k ≤ B
      · obtain ⟨x,hx,hxb⟩ := Set.not_subset.mp (show ¬(↑(N ⊓ Subgroup.upperCentralSeries G (k+1)) :
          Set G) ⊆ B from hk)
        refine ⟨x,hx.1,hxb,fun y => hm ⟨?_,Subgroup.mem_upperCentralSeries_succ_iff.mp hx.2 y⟩⟩
        rw [show x*y*x⁻¹*y⁻¹ = x*(y*x⁻¹*y⁻¹) by group]
        exact N.mul_mem hx.1 (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hx.1) y)
      · exact ih hm
  obtain ⟨k,hk⟩ := pg.isNilpotent.nilpotent'
  exact hmain k (by rw [hk,inf_top_eq]; exact hb.not_ge)

lemma cnt_pos (A : Type) [Finite A] [Nonempty A] : 0 < cnt A := by
  unfold cnt
  exact_mod_cast Nat.card_pos

lemma cnt_ge_one (A : Type) [Finite A] [Nonempty A] : 1 ≤ cnt A := by
  unfold cnt
  exact_mod_cast Nat.card_pos

def DistOn (f : I → G →* D) (N : Subgroup G) : Prop :=
  ∀ i j : I, N ≤ (f i).eqLocus (f j) → i = j

def AgreeOn (f : I → G →* D) (B : Subgroup G) : Prop :=
  ∀ i j : I, B ≤ (f i).eqLocus (f j)

def Lifts (f : I → G →* D) (s : D → G) : Prop := ∀ i d, f i (s d) = d

omit [Finite D] in
lemma twist_eq {u v d : D} (he : u*d*u⁻¹*d⁻¹ = v*d*v⁻¹*d⁻¹) :
    d * (v⁻¹*u) = (v⁻¹*u) * d := by
  calc
    _ = v⁻¹ * (v*d*v⁻¹*d⁻¹) * d * u := by group
    _ = _ := by rw [← he]; group

omit [Finite G] in
lemma central_choices (f : I → G →* D) {s : D → G} (hs : Lifts f s) (x : G)
    (hx : ∀ i j : I, ∀ g : G, f i (x*g*x⁻¹*g⁻¹) = f j (x*g*x⁻¹*g⁻¹))
    (hi : Function.Injective (fun i => f i x)) : cnt I ≤ cnt (Subgroup.center D) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact cnt_nonneg _
  let b := ht.some
  have h (i : I) : (f b x)⁻¹ * f i x ∈ Subgroup.center D := by
    apply Subgroup.mem_center_iff.mpr
    intro d
    apply twist_eq
    simpa only [map_mul,map_inv,hs i,hs b] using hx i b (s d)
  exact cnt_inj (fun i => (⟨_, h i⟩ : Subgroup.center D))
    (fun _ _ he => hi (mul_left_cancel (congrArg Subtype.val he)))

lemma refine_central (pg : IsPGroup p G) (N : Subgroup G) [N.Normal] (k : ℕ)
    (B : Subgroup G) (hb : B ≤ N) (hk : wt p N ≤ wt p B + k)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (ha : AgreeOn f B) : cnt I ≤ cnt (Subgroup.center D) ^ k := by
  have hc := cnt_ge_one (Subgroup.center D)
  induction k generalizing I B with
  | zero =>
    rw [pow_zero]
    have he : B = N := by
      by_contra hn
      have := wlt pg (lt_of_le_of_ne hb hn)
      omega
    exact cnt_of_unique (fun i j => hi i j (he ▸ ha i j))
  | succ k ih =>
    by_cases he : B = N
    · exact (cnt_of_unique (fun i j => hi i j (he ▸ ha i j))).trans (one_le_pow₀ hc)
    obtain ⟨x,hx,hxb,hc'⟩ := central_step pg N B (lt_of_le_of_ne hb he)
    let A := B ⊔ Subgroup.zpowers x
    have hlt : B < A := lt_of_le_not_ge le_sup_left fun h => hxb
      (Subgroup.zpowers_le.mp ((show Subgroup.zpowers x ≤ A from le_sup_right).trans h))
    rw [pow_succ']
    refine tally (fun i => f i x) (pow_nonneg (cnt_nonneg _) _) ?_ ?_
    · intro S _ g hg
      exact central_choices (f ∘ g) (fun i => hs (g i)) x
        (fun i j y => ha (g i) (g j) (hc' y)) hg
    · intro S _ g hg heq
      have := wlt pg hlt
      refine ih A (sup_le hb (Subgroup.zpowers_le.mpr hx)) (by omega) (f ∘ g)
        (fun i j h => hg (hi _ _ h)) (fun i => hs (g i)) ?_
      exact fun i j => sup_le (ha _ _) (Subgroup.zpowers_le.mpr (heq i j))

end Refine

/-!
Removing an orbit

When the image of the kernel does not shrink, comparing conjugation on it
shows that two extensions agree on the commutator subgroup. The abelian
section bound now controls the number of steps in the refinement.
-/

section Changes

variable {I : Type} [Finite I]

section
omit [Finite G] [Finite D] [Finite I]

lemma agree_comm (N K : Subgroup G) [K.Normal] (f g : G →* D)
    (h : K ≤ f.eqLocus g) (hf : N.map f ≤ K.map f) (hg : N.map g ≤ K.map g) :
    ⁅N,N⁆ ≤ f.eqLocus g := by
  have ch (x : G) (d : D) (hd : d ∈ K.map f) :
      f x * d * (f x)⁻¹ * d⁻¹ = g x * d * (g x)⁻¹ * d⁻¹ := by
    obtain ⟨k,hk,rfl⟩ := hd
    have h1 : f (x*k*x⁻¹) = g (x*k*x⁻¹) := h (Subgroup.Normal.conj_mem inferInstance k hk x)
    have h2 : f k = g k := h hk
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,← h2] at h1
    rw [h1]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change f (x*y*x⁻¹*y⁻¹) = g (x*y*x⁻¹*y⁻¹)
  have he : g x ∈ K.map f := by
    obtain ⟨k,hk,he⟩ := hg (Subgroup.mem_map_of_mem g hx)
    exact ⟨k,hk,(show f k = g k from h hk).trans he⟩
  simp only [map_mul,map_inv]
  rw [ch x _ (hf (Subgroup.mem_map_of_mem f hy))]
  convert congrArg Inv.inv (ch y _ he) using 1 <;> group

omit [Finite X] in
lemma dist_lifts (N K : Subgroup G) (a : G →* Perm X) (hker : N ⊓ a.ker ≤ K)
    (f : I → G →* D) (hi : DistOn f N) (ha : AgreeOn f K) :
    ∃ t : I → (N.map a → D), Function.Injective t := by
  choose u hu he using fun z : N.map a => (Subgroup.mem_map.mp z.property)
  refine ⟨fun i z => f i (u z), ?_⟩
  intro i j hij
  apply hi
  intro x hx
  let z : N.map a := ⟨a x,Subgroup.mem_map_of_mem a hx⟩
  have hk : x*(u z)⁻¹ ∈ K := hker ⟨N.mul_mem hx (N.inv_mem (hu z)),
    a.mem_ker.mpr (by rw [map_mul,map_inv,he]; exact mul_inv_cancel _)⟩
  have hf : f i (x*(u z)⁻¹) = f j (x*(u z)⁻¹) := ha i j hk
  change f i x = f j x
  simpa only [map_mul,map_inv,(show f i (u z) = f j (u z) from congrFun hij z),
    mul_left_inj] using hf
end

lemma relative_ab (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (N B : Subgroup G) (a : G →* Perm X) (hb : B ≤ N)
    (hc : ModComm N N B) (hk : N ⊓ a.ker ≤ B) :
    p * (wt p N - wt p B) ≤ Nat.card X := by
  let F := N.map a
  let T := (B.map a).subgroupOf F
  have hm : ModComm ⊤ ⊤ T := fun x _ y _ => hc.map a x.val x.property y.val y.property
  have : T.Normal := Subgroup.Normal.of_commutator_le F (Subgroup.commutator_le.mpr hm)
  have h := ab_bound ((pg.to_subgroup N).map a) hp23 F.subtype F.subtype_injective T hm
  have hw : wt p T = wt p (B.map a) := wof (Subgroup.map_mono hb)
  have he : B ⊓ a.ker = N ⊓ a.ker := le_antisymm (inf_le_inf_right _ hb) (le_inf hk inf_le_right)
  rw [hw] at h
  rw [wmap pg a N,wmap pg a B,he,Nat.add_sub_add_right,Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.mpr h

lemma unchanged (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    (N : Subgroup G) [N.Normal] (a : G →* Perm X)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (ha : AgreeOn f (N ⊓ a.ker)) (hu : ∀ i, N.map (f i) ≤ (N ⊓ a.ker).map (f i)) :
    cnt I ≤ (p:ℝ)^((wt p (Subgroup.center D):ℝ) * Nat.card X / p) := by
  let B := N ⊓ a.ker ⊔ ⁅N,N⁆
  have hb : B ≤ N := sup_le inf_le_left (Subgroup.commutator_le_self N)
  have hc : ModComm N N B := fun x hx y hy =>
    (show ⁅N,N⁆ ≤ B from le_sup_right) (Subgroup.commutator_mem_commutator hx hy)
  have he : AgreeOn f B := fun i j =>
    sup_le (ha i j) (agree_comm _ _ _ _ (ha i j) (hu i) (hu j))
  have h := relative_ab pg hp23 N B a hb hc le_sup_left
  refine (refine_central pg N (wt p N - wt p B) B hb (by omega) f hi hs he).trans ?_
  have hp0 := ppos p
  rw [cnt_wt (pd.to_subgroup _), ← Real.rpow_mul_natCast hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hp0,mul_comm]
  exact_mod_cast h

end Changes

/-!
Polynomial factors for bounded orbits

The integer M bounds both the size of the target and the factorial of the
orbit bound. A strict decrease in the image can pay for the extra choices
by lowering the exponent of the polynomial cost.
-/

section Costs

variable {I : Type} [Finite I]

def ShortAction (ρ : G →* Perm X) (C : ℕ) : Prop := ∀ x, Nat.card (Reach ρ x) ≤ C

def grid (n : ℕ) : ℝ := (n:ℝ) + 2

def cost (M n : ℕ) : ℝ := ((n:ℝ) + 1) * (2:ℝ)^(M + M*M)

lemma grid_two (n : ℕ) : 2 ≤ grid n := by unfold grid; simp
lemma grid_one (n : ℕ) : 1 ≤ grid n := le_trans (by norm_num) (grid_two n)
lemma grid_pos (n : ℕ) : 0 < grid n := lt_of_lt_of_le zero_lt_one (grid_one n)

lemma cost_ge (M n : ℕ) : 1 ≤ cost M n := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

lemma cnt_set (X : Type) [Finite X] : cnt (Set X) = 2 ^ Nat.card X := by
  let := Fintype.ofFinite X
  simp [cnt,Nat.card_eq_fintype_card,Fintype.card_set]

lemma cnt_subgroups_crude (G : Type) [Group G] [Finite G] {M : ℕ} (h : Nat.card G ≤ M) :
    cnt (Subgroup G) ≤ 2^M := by
  calc
    _ ≤ cnt (Set G) := cnt_inj (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    _ ≤ _ := by rw [cnt_set]; exact pow_le_pow_right₀ (by norm_num) h

omit [Finite I] in
lemma cnt_power {M : ℕ} (h : Nat.card I ≤ M) : cnt I ≤ 2^M := by
  unfold cnt
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

lemma cnt_power_fun {M : ℕ} (h : Nat.card I ≤ M) (h' : Nat.card X ≤ M) :
    cnt (I → X) ≤ 2^(M*M) := by
  rw [cnt_fun,pow_mul]
  exact (pow_le_pow_left₀ (cnt_nonneg _) (cnt_power h') _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h)

lemma perm_card (X : Type) [Finite X] : Nat.card (Perm X) = (Nat.card X).factorial := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card (α := Perm X), Fintype.card_perm, ← Nat.card_eq_fintype_card]

lemma cost_step {n r u M : ℕ} (hr : r < n) (hu : 0 < u) :
    cost M r ^ u + 2^(M+M*M) * cost M r ^ (u-1) ≤ cost M n ^ u := by
  have h : cost M r + 2^(M+M*M) ≤ cost M n := by
    unfold cost
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (r:ℝ)+1 ≤ n := by exact_mod_cast hr
    linarith
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [Nat.succ_sub_one,pow_succ',← add_mul,pow_succ']
  have h1 : 0 ≤ cost M r := zero_le_one.trans (cost_ge M r)
  exact mul_le_mul h (pow_le_pow_left₀ h1 (le_trans (le_add_of_nonneg_right
    (by positivity)) h) _) (by positivity) (zero_le_one.trans (cost_ge M n))

lemma cost_bound {r n M u : ℕ} (hr : r ≤ n) (hu : u ≤ M) :
    cost M r ^ u ≤ grid n ^ ((1+M+M*M)*M) := by
  have h : cost M r ≤ grid n ^ (1+M+M*M) := by
    rw [add_assoc,pow_add,pow_one]
    unfold cost
    have h' : (r:ℝ) ≤ n := by exact_mod_cast hr
    exact mul_le_mul (by unfold grid; linarith) (pow_le_pow_left₀ (by norm_num)
      (grid_two n) _) (by positivity) (grid_pos n).le
  rw [pow_mul]
  exact (pow_le_pow_left₀ (zero_le_one.trans (cost_ge M r)) h _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (grid_one n)) hu)

omit [Finite G] in
lemma short_cut {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C)
    {s : Set X} (hs : Pres ρ s) : ShortAction (cut hs) C := by
  intro x
  refine le_trans ?_ (h x.val)
  let u : Reach (cut hs) x → Reach ρ x.val := fun z => by
    refine ⟨z.val.val, ?_⟩
    obtain ⟨g,hg⟩ := z.property
    exact ⟨g, congrArg Subtype.val hg⟩
  exact Nat.card_le_card_of_injective u (fun _ _ he => Subtype.ext
    (Subtype.ext (congrArg (fun z : Reach ρ x.val => z.val) he)))

omit [Finite G] [Finite X] in
lemma cut_joint {ρ : G →* Perm X} {s : Set X} (hs : Pres ρ s) :
    (cut hs).ker ⊓ (cut hs.compl).ker = ρ.ker := by
  ext g
  constructor
  · intro h
    apply ρ.mem_ker.mpr
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · exact (proj_ker hs).mp (show proj hs g = 1 from Subtype.ext h.1) x hx
    · exact (proj_ker hs.compl).mp (show proj hs.compl g = 1 from Subtype.ext h.2) x hx
  · intro h
    have h1 : ∀ x, ρ g x = x := fun x => by rw [ρ.mem_ker.mp h]; rfl
    exact ⟨Equiv.ext fun x => Subtype.ext (h1 x.val),
      Equiv.ext fun x => Subtype.ext (h1 x.val)⟩

end Costs

/-!
Induction on the remaining degree

For fixed lifts, count distinct restrictions to a normal subgroup N.
Removing one orbit replaces N by the kernel of its action on that orbit.
Separate the cases of equal and strictly smaller image in the target.
-/

section EpiInd

variable {I : Type} [Finite I]

def expZ (p : ℕ) (D : Type) [Group D] (n : ℕ) : ℝ :=
  (p:ℝ)^((wt p (Subgroup.center D):ℝ) * n / p)

omit [Finite D] in
lemma expZ_ge (n : ℕ) : 1 ≤ expZ p D n :=
  Real.one_le_rpow (pone p) (by positivity)

omit [Finite D] in
lemma expZ_pos (n : ℕ) : 0 < expZ p D n :=
  lt_of_lt_of_le zero_lt_one (expZ_ge n)

lemma expZ_add (p : ℕ) [Fact p.Prime] (D : Type) [Group D] (n m : ℕ) :
    expZ p D (n+m) = expZ p D n * expZ p D m := by
  unfold expZ
  rw [Nat.cast_add,mul_add,add_div,Real.rpow_add (ppos p)]

lemma cnt_decomp (R : I → Prop) :
    cnt I = cnt {i // R i} + cnt {i // ¬ R i} := by
  unfold cnt
  exact_mod_cast (size_add {i | R i}).symm

omit [Finite G] [Finite D] in
lemma tally_restrict (K : Subgroup G) (f : I → G →* D) {u v : ℝ} (hv : 0 ≤ v)
    (tags : ∀ (S : Type) [Finite S] (g : S → I), DistOn (f ∘ g) K → cnt S ≤ u)
    (fiber : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective g →
      AgreeOn (f ∘ g) K → cnt S ≤ v) :
    cnt I ≤ u * v := by
  refine tally (fun i => (f i).comp K.subtype) hv ?_ ?_
  · intro S _ g hg
    exact tags S g (fun i j h => hg (MonoidHom.ext fun x => h x.property))
  · intro S _ g hg he
    exact fiber S g hg fun i j x hx => DFunLike.congr_fun (he i j) (⟨x,hx⟩ : K)

omit [Finite G] [Finite D] [Finite I] in
lemma DistOn.comp {N : Subgroup G} {f : I → G →* D} (hi : DistOn f N)
    {S : Type} {g : S → I} (hg : Function.Injective g) : DistOn (f ∘ g) N :=
  fun _ _ he => hg (hi _ _ he)

omit [Finite G] [Finite D] [Finite I] in
lemma Lifts.comp {s : D → G} {f : I → G →* D} (hs : Lifts f s)
    {S : Type} (g : S → I) : Lifts (f ∘ g) s := fun i => hs (g i)

lemma subgroup_card_lt {A B : Subgroup G} (h : A < B) : Nat.card A < Nat.card B :=
  lt_of_not_ge fun he => h.ne (Subgroup.eq_of_le_of_card_ge h.le he)

lemma epi_ind (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    {M C : ℕ} (hd : Nat.card D ≤ M) (hc : C.factorial ≤ M)
    (n : ℕ) (ρ : G →* Perm X) (hn : Nat.card X = n) (hshort : ShortAction ρ C)
    (N : Subgroup G) [N.Normal] (hk : N ⊓ ρ.ker = ⊥)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (U : Subgroup D) (hu : ∀ i, N.map (f i) = U) :
    cnt I ≤ cost M n ^ Nat.card U * expZ p D n := by
  induction n using Nat.strong_induction_on generalizing X N I U with
  | h n ih =>
    by_cases hx : Nonempty X
    case neg =>
      have := not_nonempty_iff.mp hx
      have hker : ρ.ker = ⊤ := eq_top_iff.mpr (fun x _ =>
        ρ.mem_ker.mpr (Equiv.ext fun a => isEmptyElim a))
      rw [hker,inf_top_eq] at hk
      refine (cnt_of_unique (fun i j => hi i j (by rw [hk]; exact bot_le))).trans ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (cost_ge _ _)) (expZ_ge _)
    let x := hx.some
    let A := Reach ρ x
    have hA := pres_reach ρ x
    let a := cut hA
    let b := cut hA.compl
    let d := Nat.card A
    let r := Nat.card (Aᶜ : Set X)
    have hsum : d+r = n := (size_add A).trans hn
    have hr : r < n := by have : 0 < d := size_pos (reach_self ρ x); omega
    let K := N ⊓ a.ker
    have hkb : K ⊓ b.ker = ⊥ := by
      dsimp only [K,a,b]
      rw [inf_assoc,cut_joint,hk]
    have ek (S : Type) [Finite S] (g : S → I) (hg : DistOn (f ∘ g) K)
        (W : Subgroup D) (hw : ∀ j, K.map (f (g j)) = W) :
        cnt S ≤ cost M r ^ Nat.card W * expZ p D r :=
      ih r hr b rfl (short_cut hshort hA.compl) K hkb (f ∘ g) hg (hs.comp g) W hw
    have he : expZ p D n = expZ p D r * expZ p D d := by
      rw [← expZ_add,add_comm,hsum]
    let R (i : I) := K.map (f i) = U
    have hz := expZ_pos (p := p) (D := D) d
    have hy := expZ_pos (p := p) (D := D) r
    have hnz := expZ_pos (p := p) (D := D) n
    have hgood : cnt {i // R i} ≤ cost M r ^ Nat.card U * expZ p D n := by
      rw [he,← mul_assoc]
      refine tally_restrict K (f ∘ Subtype.val) hz.le ?_ ?_
      · intro S _ g hg
        exact ek S (Subtype.val ∘ g) hg U (fun j => (g j).property)
      · intro S _ g hg ha
        refine unchanged pg pd hp23 N a _ (hi.comp (Subtype.val_injective.comp hg))
          (hs.comp (Subtype.val ∘ g)) ha ?_
        intro j
        change N.map (f (g j).val) ≤ K.map (f (g j).val)
        rw [hu,show K.map (f (g j).val) = U from (g j).property]
    have hbad : cnt {i // ¬ R i} ≤
        2^(M+M*M) * cost M r ^ (Nat.card U-1) * expZ p D n := by
      have ht := zero_le_one.trans (cost_ge M r)
      have hm : Nat.card (N.map a) ≤ M := calc
        _ ≤ Nat.card (Perm A) := Nat.card_le_card_of_injective _
          (N.map a).subtype_injective
        _ ≤ M := by rw [perm_card]; exact (Nat.factorial_le (hshort x)).trans hc
      have hle : expZ p D r ≤ expZ p D n := by
        rw [he]
        exact le_mul_of_one_le_right hy.le (expZ_ge _)
      let q (i : {i // ¬ R i}) := K.map (f i.val)
      calc
        _ ≤ cnt (Subgroup D) * ((cost M r ^ (Nat.card U-1) * expZ p D r) * 2^(M*M)) := by
          apply cnt_fibers q
          intro W
          let g : {i // q i = W} → I := fun i => i.val.val
          by_cases hj : Nonempty {i // q i = W}
          case neg =>
            have := not_nonempty_iff.mp hj
            rw [cnt_empty]
            positivity
          have hlt : W < U := by
            let j := hj.some
            rw [← j.property]
            exact lt_of_le_of_ne ((Subgroup.map_mono (show K ≤ N from inf_le_left)).trans
              (hu (g j)).le) j.val.property
          refine tally_restrict K (f ∘ g) (by positivity) ?_ ?_
          · intro S _ l hl
            refine (ek S (g ∘ l) hl W (fun i => (l i).property)).trans ?_
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cost_ge _ _)
              (by have := subgroup_card_lt hlt; omega)) hy.le
          · intro S _ l hl ha
            have hgi : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
            obtain ⟨t,ht'⟩ := dist_lifts N K a le_rfl (f ∘ (g ∘ l)) (hi.comp (hgi.comp hl)) ha
            exact (cnt_inj t ht').trans (cnt_power_fun hm hd)
        _ ≤ 2^M * ((cost M r ^ (Nat.card U-1) * expZ p D n) * 2^(M*M)) := by
          gcongr
          exact cnt_subgroups_crude D hd
        _ = _ := by rw [pow_add]; ring
    rw [cnt_decomp R]
    refine (add_le_add hgood hbad).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (cost_step hr Nat.card_pos) hnz.le

end EpiInd

/-!
Averaging over lifts

Pair each epimorphism with an arbitrary function from its target to the
source. Record a section of the epimorphism and a self-map of the target.
The arbitrary function can be recovered from these data and the epimorphism,
so the cost of imposing common lifts is bounded independently of the degree.
-/

section Epi

variable {I : Type} [Finite I]

def epiCost (M : ℕ) := M*M + (1+M+M*M)*M

omit [Finite G] [Finite I] [Finite D] in
lemma top_dist {f : I → G →* D} (hi : Function.Injective f) :
    DistOn f ⊤ := fun _ _ h => hi (MonoidHom.ext fun x => h (Subgroup.mem_top x))

lemma epi_bound (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    {M C n : ℕ} (hd : Nat.card D ≤ M) (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ n) (hin : Function.Injective ρ)
    (hshort : ShortAction ρ C)
    (f : I → G →* D) (hi : Function.Injective f) (he : ∀ i, Function.Surjective (f i)) :
    cnt I ≤ grid n ^ epiCost M * expZ p D (Nat.card X) := by
  choose u hu using fun i d => he i d
  let J := I × (D → G)
  let Y := (D → G) × (D → D)
  let t (j : J) : Y :=
    (fun d => j.2 d * (u j.1 (f j.1 (j.2 d)))⁻¹ * u j.1 d,fun d => f j.1 (j.2 d))
  have lift (j : J) (d : D) : f j.1 ((t j).1 d) = d := by simp [t,hu]
  have unique (j k : J) (h : t j = t k) (heq : j.1 = k.1) : j = k := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext heq (funext fun d => ?_)
    have h3 : j.2 d * (u j.1 (f j.1 (j.2 d)))⁻¹ * u j.1 d =
        k.2 d * (u k.1 (f k.1 (k.2 d)))⁻¹ * u k.1 d := congrFun h1 d
    rw [show f j.1 (j.2 d) = f k.1 (k.2 d) from congrFun h2 d,heq] at h3
    exact mul_right_cancel (mul_right_cancel h3)
  have h : cnt J ≤ cnt Y * (cost M (Nat.card X) ^ Nat.card D * expZ p D (Nat.card X)) := by
    apply cnt_fibers t
    intro y
    let g (j : {j // t j = y}) := j.val.1
    have hgi : Function.Injective g := fun j k hj =>
      Subtype.ext (unique _ _ (j.property.trans k.property.symm) hj)
    have hs : Lifts (f ∘ g) y.1 := fun j d => by
      rw [← show (t j.val).1 = y.1 from congrArg Prod.fst j.property]
      exact lift _ d
    rw [← Subgroup.card_top (G := D)]
    refine epi_ind pg pd hp23 hd hc _ ρ rfl hshort ⊤ ?_ _ (top_dist (hi.comp hgi)) hs ⊤ ?_
    · rw [top_inf_eq]
      exact eq_bot_iff.mpr fun x hx => hin ((ρ.mem_ker.mp hx).trans ρ.map_one.symm)
    · intro i
      ext d
      exact iff_of_true (by obtain ⟨x,hx⟩ := he (g i) d; exact ⟨x,trivial,hx⟩) trivial
  dsimp only [J,Y] at h
  rw [cnt_prod,cnt_prod,mul_comm (cnt (D → G)),mul_right_comm (cnt (D → D))] at h
  have h' := le_of_mul_le_mul_right h (cnt_pos (D → G))
  have hz := expZ_pos (p := p) (D := D) (Nat.card X)
  refine h'.trans ?_
  rw [← mul_assoc,epiCost,pow_add]
  apply mul_le_mul_of_nonneg_right _ hz.le
  exact mul_le_mul ((cnt_power_fun hd hd).trans (pow_le_pow_left₀ (by norm_num) (grid_two n) _))
    (cost_bound hn hd) (pow_nonneg (zero_le_one.trans (cost_ge _ _)) _)
    (pow_nonneg (grid_pos _).le _)

end Epi

/-!
Subgroups of a product of two groups

With both projections and the subgroup supported on the first coordinate
fixed, a subdirect product determines an epimorphism from the second image
onto a quotient of the first. The epimorphism recovers the subgroup.
-/

section Glue

variable {I : Type} [Finite I]

variable {E : Type} [Group E] [Finite E]

section
omit [Finite G] [Finite D] [Finite E] [Finite I]

def joint (a : G →* D) (b : G →* E) (H : Subgroup G) : Subgroup D :=
  (H ⊓ b.ker).map a

lemma joint_normal {a : G →* D} (b : G →* E) {H : Subgroup G}
    (ha : H.map a = ⊤) : (joint a b H).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ y
  obtain ⟨g,hg,rfl⟩ := (show y ∈ H.map a by rw [ha]; trivial)
  exact ⟨g*x*g⁻¹, ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg),
    Subgroup.Normal.conj_mem inferInstance x hx.2 g⟩, by simp⟩

lemma glue_single (a : G →* D) (b : G →* E)
    {K : Subgroup D} [K.Normal] {L : Subgroup E} {H : Subgroup G}
    (ha : H.map a = ⊤) (hb : H.map b = L) (hk : joint a b H = K) :
    ∃ φ : L →* D ⧸ K, Function.Surjective φ ∧
      ∀ x ∈ H, ∀ l : L, b x = l.val → φ l = QuotientGroup.mk' K (a x) := by
  let q := QuotientGroup.mk' K
  have he : ∀ l : L, ∃ g ∈ H, b g = l.val :=
    fun l => Subgroup.mem_map.mp (show l.val ∈ H.map b by rw [hb]; exact l.property)
  choose t ht ht' using he
  have heq (x y : G) (hx : x ∈ H) (hy : y ∈ H) (h : b x = b y) : q (a x) = q (a y) := by
    have h1 : a (x*y⁻¹) ∈ K := by
      rw [← hk]
      exact ⟨_, ⟨H.mul_mem hx (H.inv_mem hy),b.mem_ker.mpr
        (by rw [map_mul,map_inv,h,mul_inv_cancel])⟩,rfl⟩
    have h2 : q (a (x*y⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).mpr h1
    simpa only [map_mul,map_inv,mul_inv_eq_one] using h2
  let φ : L →* D ⧸ K :=
    { toFun := fun l => q (a (t l))
      map_one' := (heq _ 1 (ht 1) H.one_mem (by rw [ht',map_one]; rfl)).trans (by simp)
      map_mul' := fun i j => (heq _ _ (ht (i*j)) (H.mul_mem (ht i) (ht j))
        (by rw [ht',map_mul,ht',ht']; rfl)).trans (by simp) }
  have hg (x : G) (hx : x ∈ H) (l : L) (hl : b x = l.val) : φ l = q (a x) :=
    heq _ _ (ht l) hx ((ht' l).trans hl.symm)
  refine ⟨φ, ?_, hg⟩
  intro d
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K d
  obtain ⟨x,hx,rfl⟩ := (show y ∈ H.map a by rw [ha]; trivial)
  exact ⟨⟨b x, by rw [← hb]; exact Subgroup.mem_map_of_mem b hx⟩, hg x hx _ rfl⟩

lemma glue_mem {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {K : Subgroup D} [K.Normal] {L : Subgroup E} {H : Subgroup G}
    (hb : H.map b = L) (hk : joint a b H = K) (φ : L →* D ⧸ K)
    (hφ : ∀ x ∈ H, ∀ l : L, b x = l.val → φ l = QuotientGroup.mk' K (a x))
    (x : G) (l : L) (hl : b x = l.val) (he : φ l = QuotientGroup.mk' K (a x)) :
    x ∈ H := by
  obtain ⟨y,hy,hy'⟩ := (show b x ∈ H.map b by rw [hb,hl]; exact l.property)
  have h1 : QuotientGroup.mk' K (a (x*y⁻¹)) = 1 := by
    rw [map_mul,map_inv,map_mul,map_inv,← he,← hφ y hy l (hy'.trans hl),mul_inv_cancel]
  have h2 : a (x*y⁻¹) ∈ joint a b H := by
    rw [hk]
    exact (QuotientGroup.eq_one_iff _).mp h1
  obtain ⟨z,hz,hz'⟩ := h2
  have ht : z*(x*y⁻¹)⁻¹ ∈ a.ker ⊓ b.ker := by
    refine ⟨a.mem_ker.mpr ?_,b.mem_ker.mpr ?_⟩
    · rw [map_mul,map_inv,hz',mul_inv_cancel]
    · rw [map_mul,map_inv,b.mem_ker.mp hz.2,map_mul,map_inv,hy']
      simp
  rw [hin,Subgroup.mem_bot,mul_inv_eq_one] at ht
  have hxy := hz.1
  rw [ht] at hxy
  simpa using H.mul_mem hxy hy

lemma glue_family {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {K : Subgroup D} [K.Normal] {L : Subgroup E}
    (H : I → Subgroup G) (hi : Function.Injective H)
    (ha : ∀ i, (H i).map a = ⊤) (hb : ∀ i, (H i).map b = L)
    (hk : ∀ i, joint a b (H i) = K) :
    ∃ φ : I → L →* D ⧸ K, Function.Injective φ ∧ ∀ i, Function.Surjective (φ i) := by
  choose φ hf hg using fun i => glue_single a b (ha i) (hb i) (hk i)
  have hle (i j : I) (he : φ i = φ j) : H i ≤ H j := by
    intro x hx
    let l : L := ⟨b x,by rw [← hb i]; exact Subgroup.mem_map_of_mem b hx⟩
    exact glue_mem hin (hb j) (hk j) _ (hg j) x l rfl (by rw [← he]; exact hg i x hx l rfl)
  exact ⟨φ,fun i j h => hi (le_antisymm (hle i j h) (hle j i h.symm)),hf⟩

end

end Glue

/-!
Small orbit quotients

If the sum of quotient weights is at most n/p, map into the product of the
quotients. The kernel is contained in every subgroup under consideration,
as the elements supported on individual coordinates can be combined.
-/

section Products

variable {I : Type} [Finite I]

variable {J : Type} [Fintype J] {F : J → Type} [∀ j, Group (F j)] [∀ j, Finite (F j)]

lemma product_weight (pf : ∀ j, IsPGroup p (F j)) :
    IsPGroup p (∀ j, F j) ∧ wt p (∀ j, F j) = ∑ j, wt p (F j) := by
  have he : Nat.card (∀ j, F j) = p ^ (∑ j, wt p (F j)) := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ => card_wt (pf j)
  exact ⟨IsPGroup.of_card he, by rw [wt,he,Nat.log_pow hp.out.one_lt]⟩

omit [Finite G] [∀ j, Finite (F j)] in
lemma isolated_product (a : ∀ j, G →* F j) (ha : Function.Injective (MonoidHom.pi a))
    (H : Subgroup G) (x : G)
    (hx : ∀ j, ∃ y ∈ H, a j y = a j x ∧ ∀ k, k ≠ j → a k y = 1) : x ∈ H := by
  have extend (s : Finset J) :
      ∃ y ∈ H, (∀ j ∈ s, a j y = a j x) ∧ ∀ j ∉ s, a j y = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp,fun j _ => map_one _⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,hy1,hy2⟩ := ih
      obtain ⟨z,hz,hz1,hz2⟩ := hx i
      refine ⟨y*z,H.mul_mem hy hz,?_,?_⟩
      · intro j hj
        rw [map_mul]
        by_cases h : j = i
        · rw [h,hy2 i hi,hz1,one_mul]
        · rw [hy1 j ((Finset.mem_insert.mp hj).resolve_left h),hz2 j h,mul_one]
      · intro j hj
        rw [map_mul,hy2 j (fun h => hj (Finset.mem_insert_of_mem h)),
          hz2 j (fun h => hj (Finset.mem_insert.mpr (.inl h))),one_mul]
  obtain ⟨y,hy,hy1,_⟩ := extend Finset.univ
  have he : y = x := ha (funext fun j => hy1 j (Finset.mem_univ _))
  exact he ▸ hy

omit [Finite G] in
lemma small_product (pf : ∀ j, IsPGroup p (F j))
    (a : ∀ j, G →* F j) (ha : Function.Injective (MonoidHom.pi a))
    (K : ∀ j, Subgroup (F j)) [∀ j, (K j).Normal]
    (H : I → Subgroup G) (hi : Function.Injective H)
    (hk : ∀ i j x, a j x ∈ K j → ∃ y ∈ H i, a j y = a j x ∧ ∀ k, k ≠ j → a k y = 1)
    {n : ℕ} (hs : p * (∑ j, wt p (F j ⧸ K j)) ≤ n) :
    cnt I ≤ (p:ℝ)^(((n:ℝ)/p)^2/4 + 2*n) := by
  let q : G →* (∀ j, F j ⧸ K j) := MonoidHom.pi fun j => (QuotientGroup.mk' (K j)).comp (a j)
  have hq (i : I) : q.ker ≤ H i := fun x hx =>
    isolated_product a ha _ x fun j => hk i j x ((QuotientGroup.eq_one_iff _).mp
      (congrFun (q.mem_ker.mp hx) j))
  have hin : Function.Injective (fun i => (H i).map q) :=
    fun i j h => hi (Subgroup.map_injective_of_ker_le q (hq i) (hq j) h)
  obtain ⟨pg,hw⟩ := product_weight (p := p) (F := fun j => F j ⧸ K j)
    (fun j => (pf j).to_quotient _)
  refine (cnt_inj _ hin).trans ((subgroup_count pg).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  rw [hw]
  have hp0 := ppos p
  have h : (↑(∑ j, wt p (F j ⧸ K j)) : ℝ) ≤ n / (p:ℝ) := by
    rw [le_div_iff₀ hp0,mul_comm]
    exact_mod_cast hs
  have h' : (↑(∑ j, wt p (F j ⧸ K j)) : ℝ) ≤ n :=
    h.trans (div_le_self (by positivity) (pone p))
  gcongr

lemma cnt_coords {A : J → Type} [∀ j, Finite (A j)] {M : ℕ}
    (h : ∀ j, Nat.card (A j) ≤ M) [∀ j, Group (A j)] :
    cnt (∀ j, Subgroup (A j)) ≤ (2:ℝ)^(M*Nat.card J) := by
  unfold cnt
  rw [Nat.card_pi,Nat.cast_prod,pow_mul]
  have hh : ∀ j ∈ (Finset.univ : Finset J), (Nat.card (Subgroup (A j)) : ℝ) ≤ 2^M :=
    fun j _ => cnt_subgroups_crude (A j) (h j)
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hh).trans ?_
  simp [Nat.card_eq_fintype_card]

end Products

/-!
Orbit coordinates

Full means surjectivity on every individual orbit projection. For each
orbit the subgroup localK comes from elements fixing its complement.
Light means that every corresponding quotient has weight at most the
orbit size divided by p.
-/

section Orbits

variable {I : Type} [Finite I]

section
omit [Finite G] [Finite X]

def Full (ρ : G →* Perm X) (H : Subgroup G) : Prop :=
  ∀ x, H.map (proj (pres_reach ρ x)) = ⊤

def localK (ρ : G →* Perm X) (H : Subgroup G) (x : X) :=
  joint (proj (pres_reach ρ x)) (proj (pres_reach ρ x).compl) H

def Light (p : ℕ) (ρ : G →* Perm X) (H : Subgroup G) : Prop :=
  ∀ x, p * wt p (cut (pres_reach ρ x)).range ≤ Nat.card (Reach ρ x) + p * wt p (localK ρ H x)

lemma full_iff {ρ : G →* Perm X} {H : Subgroup G} :
    Full ρ H ↔ ∀ x g, ∃ h ∈ H, ∀ y ∈ Reach ρ x, ρ h y = ρ g y := by
  constructor
  · intro hf x g
    obtain ⟨h,hh,he⟩ := (show proj (pres_reach ρ x) g ∈ H.map (proj (pres_reach ρ x)) by
      rw [hf x]; trivial)
    exact ⟨h,hh,fun y hy => congrArg (fun u : (cut (pres_reach ρ x)).range =>
      (u.val ⟨y,hy⟩).val) he⟩
  · intro hf x
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨g,rfl⟩ := onto_proj (pres_reach ρ x) z
    obtain ⟨h,hh,he⟩ := hf x g
    exact ⟨h,hh,Subtype.ext (Equiv.ext fun y => Subtype.ext (he y.val y.property))⟩

lemma Full.proj {ρ : G →* Perm X} {H : Subgroup G} (hf : Full ρ H)
    {s : Set X} (hs : Pres ρ s) :
    Full (cut hs).range.subtype (H.map (PermEstimate.proj hs)) := by
  apply full_iff.mpr
  intro x g
  obtain ⟨u,rfl⟩ := onto_proj hs g
  obtain ⟨v,hv,he⟩ := full_iff.mp hf x.val u
  refine ⟨PermEstimate.proj hs v, Subgroup.mem_map_of_mem _ hv, ?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨w,rfl⟩ := onto_proj hs k
  exact Subtype.ext (he (ρ w x.val) ⟨w,rfl⟩)

abbrev Orbs (ρ : G →* Perm X) := Set.range (Reach ρ)

def rep {ρ : G →* Perm X} (o : Orbs ρ) := Classical.choose o.property

lemma rep_spec {ρ : G →* Perm X} (o : Orbs ρ) : Reach ρ (rep o) = o.val :=
  Classical.choose_spec o.property

def orbitOf (ρ : G →* Perm X) (x : X) : Orbs ρ := ⟨Reach ρ x,x,rfl⟩

lemma orb_unique {ρ : G →* Perm X} (o : Orbs ρ) (x : X) (hx : x ∈ Reach ρ (rep o)) :
    orbitOf ρ x = o :=
  Subtype.ext ((reach_iff ρ hx).trans (rep_spec o))

lemma orb_self (ρ : G →* Perm X) (x : X) : x ∈ Reach ρ (rep (orbitOf ρ x)) := by
  rw [rep_spec]
  exact reach_self ρ x

lemma orb_sum [Finite X] (ρ : G →* Perm X) [Fintype (Orbs ρ)] :
    (∑ o : Orbs ρ, Nat.card (Reach ρ (rep o))) = Nat.card X := by
  let e : (Σ o : Orbs ρ, Reach ρ (rep o)) ≃ X :=
    { toFun := fun z => z.2.val
      invFun := fun x => ⟨orbitOf ρ x,x,orb_self ρ x⟩
      right_inv := fun _ => rfl
      left_inv := by
        rintro ⟨o,x,hx⟩
        have := orb_unique o x hx
        subst o
        rfl }
  rw [← Nat.card_congr e,Nat.card_sigma]

lemma orb_faithful {ρ : G →* Perm X} (hi : Function.Injective ρ) :
    Function.Injective (MonoidHom.pi (fun o : Orbs ρ => proj (pres_reach ρ (rep o)))) := by
  intro g h he
  apply hi
  apply Equiv.ext
  intro x
  exact congrArg (fun u : (cut (pres_reach ρ (rep (orbitOf ρ x)))).range =>
    (u.val ⟨x,orb_self ρ x⟩).val) (congrFun he (orbitOf ρ x))

lemma orb_supported (ρ : G →* Perm X) (o : Orbs ρ) (y : G)
    (hy : y ∈ (proj (pres_reach ρ (rep o)).compl).ker) (k : Orbs ρ) (hk : k ≠ o) :
    proj (pres_reach ρ (rep k)) y = 1 := by
  apply (proj_ker _).mpr
  intro x hx
  exact (proj_ker _).mp hy x (fun h => hk ((orb_unique k x hx).symm.trans (orb_unique o x h)))
end

omit [Finite G] [Finite X] in
lemma short_range {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C)
    {s : Set X} (hs : Pres ρ s) : ShortAction (cut hs).range.subtype C :=
  fun x => (reach_proj hs x).le.trans (h x.val)

omit [Finite G] [Finite D] in
lemma short_sub {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C) (a : D →* G) :
    ShortAction (ρ.comp a) C := by
  intro x
  refine le_trans ?_ (h x)
  have he : Reach (ρ.comp a) x ⊆ Reach ρ x := by
    rintro _ ⟨d,rfl⟩
    exact ⟨a d,rfl⟩
  exact Nat.card_le_card_of_injective (Set.inclusion he) (Set.inclusion_injective he)

omit [Finite G] in
lemma local_card {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C) (x : X) :
    Nat.card (cut (pres_reach ρ x)).range ≤ C.factorial := by
  refine (Nat.card_le_card_of_injective _ (cut (pres_reach ρ x)).range.subtype_injective).trans ?_
  rw [perm_card]
  exact Nat.factorial_le (h x)

lemma small_fixed (pg : IsPGroup p G) {ρ : G →* Perm X} (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, Light p ρ (H i)) (hk : ∀ i j, localK ρ (H i) = localK ρ (H j)) :
    cnt I ≤ (p:ℝ)^(((Nat.card X:ℝ)/p)^2/4 + 2*Nat.card X) := by
  have hp0 := ppos p
  by_cases hu : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp hu
    rw [cnt_empty]
    positivity
  let b := hu.some
  let := Fintype.ofFinite (Orbs ρ)
  let F (o : Orbs ρ) := (cut (pres_reach ρ (rep o))).range
  let a (o : Orbs ρ) : G →* F o := proj (pres_reach ρ (rep o))
  have pf (o : Orbs ρ) : IsPGroup p (F o) :=
    pg.of_surjective _ (onto_proj (pres_reach ρ (rep o)))
  let K (o : Orbs ρ) : Subgroup (F o) := localK ρ (H b) (rep o)
  have kn (o : Orbs ρ) : (K o).Normal :=
    joint_normal (proj (pres_reach ρ (rep o)).compl) (hf b (rep o))
  refine small_product pf a (orb_faithful hin) K H hi ?_ ?_
  · intro i o g hg
    have hmem : a o g ∈ localK ρ (H i) (rep o) := by rw [hk i b]; exact hg
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨y,hy.1,he,orb_supported ρ o y hy.2⟩
  · rw [Finset.mul_sum,← orb_sum ρ]
    apply Finset.sum_le_sum
    intro o _
    have he : p * wt p (F o) ≤ Nat.card (Reach ρ (rep o)) + p * wt p (K o) :=
      hl b (rep o)
    rw [wquot (pf o) (K o),mul_add] at he
    exact Nat.le_of_add_le_add_right he

end Orbits

/-!
Quadratic exponents

A quotient on d points with weight greater than d/p has center of weight
at most d/(2p). Thus the epimorphism count costs at most rd/(2p²) in the
exponent for r remaining points. This fits the difference of squares.
-/

section Budget

variable {I : Type} [Finite I]

def qbase (p n : ℕ) := (p:ℝ)^(((n:ℝ)/p)^2/4 + 2*n)

def bd (p N n t : ℕ) := grid N ^ t * qbase p n

def fullCost (M : ℕ) := M + epiCost M + 3

lemma qbase_pos (p n : ℕ) [Fact p.Prime] : 0 < qbase p n :=
  Real.rpow_pos_of_pos (ppos _) _

lemma bd_pos (p N n t : ℕ) [Fact p.Prime] : 0 < bd p N n t :=
  mul_pos (pow_pos (grid_pos _) _) (qbase_pos _ _)

lemma bd_mono {N n k t : ℕ} (h : k ≤ t) : bd p N n k ≤ bd p N n t :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (grid_one N) h) (qbase_pos _ _).le

lemma bd_mul (p N n k t : ℕ) : grid N ^ k * bd p N n t = bd p N n (k+t) := by
  unfold bd
  rw [pow_add,mul_assoc]

lemma bd_two {N n k t : ℕ} (h : k+1 ≤ t) : bd p N n k + bd p N n k ≤ bd p N n t := by
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (grid_two N) (bd_pos _ _ _ _).le).trans ?_
  rw [← pow_one (grid N),bd_mul]
  exact bd_mono (by omega)

lemma bd_grid {N n k t : ℕ} (h : k+1 ≤ t) : grid N * bd p N n k ≤ bd p N n t := by
  rw [← pow_one (grid N),bd_mul]
  exact bd_mono (by omega)

lemma bd_pow {N n k t m : ℕ} (h : k + m ≤ t) : 2^m * bd p N n k ≤ bd p N n t := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (grid_two N) m)
    (bd_pos _ _ _ _).le).trans ?_
  rw [bd_mul]
  exact bd_mono (by omega)

lemma full_alloc {n M : ℕ} (hn : 0 < n) : M*n + 1 ≤ fullCost M*n := by
  unfold fullCost
  rw [add_mul,add_mul]
  omega

lemma full_add {r n M : ℕ} (hr : r < n) :
    fullCost M * r + epiCost M + M + 3 ≤ fullCost M * n := by
  refine le_trans ?_ (Nat.mul_le_mul_left (fullCost M) (show r+1 ≤ n from hr))
  rw [mul_add,mul_one]
  unfold fullCost
  omega

omit [Finite D] in
lemma qbase_merge {r d n : ℕ} (h : 2*p*wt p (Subgroup.center D) ≤ d)
    (hn : r+d = n) : qbase p r * expZ p D r ≤ qbase p n := by
  have hp0 := ppos p
  subst n
  unfold qbase expZ
  rw [← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  have h1 : 2*(p:ℝ)*wt p (Subgroup.center D) ≤ d := by exact_mod_cast h
  push_cast
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r),
    sq_nonneg (d:ℝ), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (p:ℝ))]

lemma bd_merge {N r d n k t e : ℕ} (h : 2*p*wt p (Subgroup.center D) ≤ d)
    (hn : r+d = n) (hk : k+e ≤ t) :
    bd p N r k * (grid N ^ e * expZ p D r) ≤ bd p N n t := by
  refine le_trans ?_ (bd_mono (p := p) (N := N) (n := n) hk)
  unfold bd
  rw [mul_mul_mul_comm,pow_add]
  exact mul_le_mul_of_nonneg_left (qbase_merge h hn)
    (mul_nonneg (pow_nonneg (grid_pos _).le _) (pow_nonneg (grid_pos _).le _))

end Budget

/-!
Counting with a fixed orbit and quotient
-/

section Fixed

variable {I : Type} [Finite I]

lemma light_count (pg : IsPGroup p G) {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, Light p ρ (H i)) :
    cnt I ≤ bd p N (Nat.card X) (M * Nat.card X) := by
  let := Fintype.ofFinite X
  let A (x : X) := (cut (pres_reach ρ x)).range
  have hm (x : X) : Nat.card (A x) ≤ M := (local_card hshort x).trans hc
  refine tally (fun i => localK ρ (H i)) (qbase_pos _ _).le ?_ ?_
  · intro S _ g hg
    exact (cnt_inj _ hg).trans ((cnt_coords hm).trans
      (pow_le_pow_left₀ (by norm_num) (grid_two N) _))
  · intro S _ g hg he
    exact small_fixed pg hin (H ∘ g) (hi.comp hg) (fun i => hf _) (fun i => hl _) he

lemma glue_cost (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (x : X) (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (K : Subgroup (cut (pres_reach ρ x)).range) [K.Normal]
    (hk : ∀ i, localK ρ (H i) x = K)
    (L : Subgroup (cut (pres_reach ρ x).compl).range)
    (hl : ∀ i, (H i).map (proj (pres_reach ρ x).compl) = L) :
    cnt I ≤ grid N ^ epiCost M * expZ p ((cut (pres_reach ρ x)).range ⧸ K)
        (Nat.card ((Reach ρ x)ᶜ : Set X)) := by
  let h := pres_reach ρ x
  obtain ⟨φ,hφ,hs⟩ := glue_family (cuts_inj hin h) H hi (fun i => hf i x) hl hk
  have pd := pg.of_surjective _ (onto_proj h)
  have pe := pg.of_surjective _ (onto_proj h.compl)
  have hd := (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective K)).trans
    ((local_card hshort x).trans hc)
  exact epi_bound (pe.to_subgroup L) (pd.to_quotient K) hp23 hd hc
    ((cut h.compl).range.subtype.comp L.subtype) (by have := size_add (Reach ρ x); omega)
    ((cut h.compl).range.subtype_injective.comp L.subtype_injective)
    (short_sub (short_range hshort h.compl) L.subtype) φ hφ hs

def FullBound (p N M : ℕ) (ρ : G →* Perm X) : Prop :=
  ∀ (I : Type) [Finite I] (H : I → Subgroup G), Function.Injective H →
    (∀ i, Full ρ (H i)) → cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card X)

lemma heavy_fixed (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (x : X) (ih : FullBound p N M (cut (pres_reach ρ x).compl).range.subtype)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (K : Subgroup (cut (pres_reach ρ x)).range)
    (hk : ∀ i, localK ρ (H i) x = K)
    (hu : ∀ i, Nat.card (Reach ρ x) + p * wt p (localK ρ (H i) x) <
        p * wt p (cut (pres_reach ρ x)).range) :
    cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card ((Reach ρ x)ᶜ : Set X) + epiCost M) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact (bd_pos _ _ _ _).le
  let i := ht.some
  have kn : K.Normal := by
    rw [← hk i]
    exact joint_normal _ (hf i x)
  let h := pres_reach ρ x
  let b := proj h.compl
  have pd := pg.of_surjective _ (onto_proj h)
  have hq : Nat.card (Reach ρ x) < p * wt p ((cut h).range ⧸ K) := by
    have hu' := hu i
    rw [hk i,wquot pd K,mul_add] at hu'
    exact Nat.lt_of_add_lt_add_right hu'
  have hcent := center_bound pd hp23 _ (cut h).range.subtype_injective (transitive_reach ρ x)
    _ (QuotientGroup.mk'_surjective K) hq
  have hx : Nat.card ((Reach ρ x)ᶜ : Set X) + Nat.card (Reach ρ x) = Nat.card X :=
    (Nat.add_comm _ _).trans (size_add _)
  refine le_trans ?_ (bd_merge (p := p) (N := N) (k := fullCost M * Nat.card ((Reach ρ x)ᶜ : Set X))
    (e := epiCost M) hcent hx le_rfl)
  refine tally (fun j => (H j).map b) (mul_nonneg (pow_nonneg (grid_pos N).le _) (expZ_pos _).le)
    ?_ ?_
  · intro S _ g hg
    exact ih S (fun j => (H (g j)).map b) hg (fun j => (hf (g j)).proj h.compl)
  · intro S _ g hg he
    by_cases hs : Nonempty S
    case neg =>
      have := not_nonempty_iff.mp hs
      rw [cnt_empty]
      exact mul_nonneg (pow_nonneg (grid_pos N).le _) (expZ_pos _).le
    exact glue_cost pg hp23 hin hshort hc hn x (H ∘ g) (hi.comp hg) (fun j => hf (g j)) K
      (fun j => hk (g j)) _ (fun j => he j hs.some)

end Fixed

/-!
Counting subgroups surjective on the orbit projections

When some orbit quotient is large, choose one such orbit and its kernel
and recurse on the other orbits. Otherwise use the product estimate once.
-/

section FullCount

variable {I : Type} [Finite I]

omit [Finite X] in
lemma cnt_grid {N : ℕ} (hn : Nat.card X ≤ N) : cnt X ≤ grid N :=
  (Nat.cast_le (α := ℝ) |>.mpr hn).trans (by unfold grid; linarith)

omit hp [Finite G] [Finite X] in
lemma nonlight_choice {ρ : G →* Perm X} {H : Subgroup G} (h : ¬Light p ρ H) :
    ∃ x, Nat.card (Reach ρ x) + p * wt p (localK ρ H x) <
      p * wt p (cut (pres_reach ρ x)).range := by
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨x,lt_of_not_ge hx⟩

lemma heavy_count (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (ih : ∀ x : X, FullBound p N M (cut (pres_reach ρ x).compl).range.subtype)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, ¬ Light p ρ (H i)) (hpos : 0 < Nat.card X) :
    cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card X - 1) := by
  choose a ha using fun i => nonlight_choice (hl i)
  have h1 := full_alloc (M := M) hpos
  have h2 : 2 ≤ fullCost M * Nat.card X := by unfold fullCost; rw [add_mul]; omega
  refine le_trans ?_ (bd_grid (p := p) (N := N) (n := Nat.card X)
    (k := fullCost M * Nat.card X - 2) (by omega))
  refine (cnt_fibers a ?_).trans (mul_le_mul_of_nonneg_right (cnt_grid hn) (bd_pos _ _ _ _).le)
  intro x
  let t (i : {i // a i = x}) := localK ρ (H i.val) x
  have hm := cnt_subgroups_crude _ ((local_card hshort x).trans hc)
  let r := Nat.card ((Reach ρ x)ᶜ : Set X)
  have hr : r < Nat.card X := by
    have := size_pos (reach_self ρ x)
    have hs := size_add (Reach ρ x)
    unfold r
    omega
  have e := full_add (M := M) hr
  refine le_trans ?_ (bd_pow (p := p) (N := N) (n := Nat.card X)
    (k := fullCost M * r + epiCost M) (m := M) (by omega))
  refine (cnt_fibers t ?_).trans (mul_le_mul_of_nonneg_right hm (bd_pos _ _ _ _).le)
  intro K
  let g (j : {j // t j = K}) := j.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  refine heavy_fixed pg hp23 hin hshort hc hn x (ih x) (H ∘ g) (hi.comp hg)
    (fun j => hf (g j)) K (fun j => j.property) ?_
  intro j
  have hx := ha (g j)
  rw [show a (g j) = x from j.val.property] at hx
  exact hx

lemma full_count (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (n : ℕ) (ρ : G →* Perm X) (heq : Nat.card X = n) (hn : Nat.card X ≤ N)
    (pg : IsPGroup p G) (hin : Function.Injective ρ) (hshort : ShortAction ρ C) :
    FullBound p N M ρ := by
  induction n using Nat.strong_induction_on generalizing G X with
  | h n ih =>
    have rest (x : X) : FullBound p N M (cut (pres_reach ρ x).compl).range.subtype := by
      have h := pres_reach ρ x
      have := size_pos (reach_self ρ x)
      have hs := size_add (Reach ρ x)
      have ht : Nat.card ((Reach ρ x)ᶜ : Set X) < n := by omega
      exact ih _ ht _ rfl (by omega) (pg.of_surjective _ (onto_proj h.compl))
        (cut h.compl).range.subtype_injective (short_range hshort h.compl)
    intro I _ H hi hf
    by_cases ha : ∀ i, Light p ρ (H i)
    · exact (light_count pg hin hshort hc H hi hf ha).trans
        (bd_mono (Nat.mul_le_mul_right _ (by unfold fullCost; omega)))
    obtain ⟨i,hi'⟩ := not_forall.mp ha
    obtain ⟨x,_⟩ := nonlight_choice hi'
    have hpos : 0 < Nat.card X := Finite.card_pos_iff.mpr ⟨x⟩
    have h1 := full_alloc (M := M) hpos
    rw [cnt_decomp (fun i => Light p ρ (H i))]
    refine le_trans ?_ (bd_two (p := p) (N := N) (n := Nat.card X)
      (k := fullCost M * Nat.card X - 1) (by omega))
    apply add_le_add
    · exact (light_count pg hin hshort hc (H ∘ Subtype.val) (hi.comp Subtype.val_injective)
        (fun j => hf j.val) (fun j => j.property)).trans (bd_mono (by omega))
    · exact heavy_count pg hp23 hin hshort hc hn rest (H ∘ Subtype.val)
        (hi.comp Subtype.val_injective) (fun j => hf j.val) (fun j => j.property) hpos

end FullCount

/-!
Arbitrary subgroups with bounded orbits

An orbit partition can be recorded by a function from points to points.
Once the individual projection images are also fixed, each subgroup
projects fully on the orbits of the group generated by the family.
-/

section Short

variable {I : Type} [Finite I]

section
omit [Finite X] [Finite G] [Finite I]

lemma family_of {H : I → Subgroup G} (hi : Function.Injective H)
    {T : Subgroup G} (ht : ∀ i, H i ≤ T) :
    Function.Injective fun i => (H i).subgroupOf T := by
  intro i j h
  apply hi
  simpa only [Subgroup.map_subgroupOf_eq_of_le (ht i),Subgroup.map_subgroupOf_eq_of_le (ht j)]
    using congrArg (Subgroup.map T.subtype) (show (H i).subgroupOf T = (H j).subgroupOf T from h)

def colorSub {Y : Type} (ρ : G →* Perm X) (u : X → Y) : Subgroup G where
  carrier := {g | ∀ x, u (ρ g x) = u x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul,Perm.mul_apply,ha,hb]
  inv_mem' := by
    intro g hg x
    simpa using (hg (ρ g⁻¹ x)).symm

def sample (A : Set X) (ha : A.Nonempty) : X := ha.choose

def coloring (ρ : G →* Perm X) (x : X) : X :=
  sample (Reach ρ x) ⟨x,reach_self ρ x⟩

lemma coloring_iff (ρ : G →* Perm X) (x y : X) : coloring ρ y = coloring ρ x ↔ y ∈ Reach ρ x := by
  have ht (x : X) : coloring ρ x ∈ Reach ρ x := Exists.choose_spec
    (show (Reach ρ x).Nonempty from ⟨x,reach_self ρ x⟩)
  constructor
  · intro he
    have h := reach_iff ρ (ht y)
    rw [he,reach_iff ρ (ht x)] at h
    rw [h]
    exact reach_self _ _
  · intro h
    unfold coloring
    congr 1
    exact reach_iff ρ h

def labels (ρ : G →* Perm X) (H : Subgroup G) (x : X) := H.map (proj (pres_reach ρ x))

lemma full_generated (ρ : G →* Perm X) (H : I → Subgroup G)
    (he : ∀ i j, labels ρ (H i) = labels ρ (H j)) (i : I) :
    Full (ρ.comp (⨆ j, H j).subtype) ((H i).subgroupOf (⨆ j, H j)) := by
  let T := ⨆ j, H j
  have ht (j : I) : H j ≤ T := le_iSup H j
  apply full_iff.mpr
  intro x g
  let a := proj (pres_reach ρ x)
  have hle : T ≤ (labels ρ (H i) x).comap a := by
    refine iSup_le fun j => (Subgroup.map_le_iff_le_comap).mp ?_
    exact (congrFun (he j i) x).le
  obtain ⟨h,hh,hh'⟩ := (show a g.val ∈ (H i).map a from hle g.property)
  refine ⟨⟨h,ht i hh⟩,hh,?_⟩
  rintro _ ⟨k,rfl⟩
  exact congrArg (fun v : (cut (pres_reach ρ x)).range =>
    (v.val ⟨ρ k.val x,k.val,rfl⟩).val) hh'

end

def shortCost (M : ℕ) := 1 + (M + fullCost M)

lemma short_ambient (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (hshort : ShortAction ρ C) (H : I → Subgroup G) (hi : Function.Injective H) :
    cnt I ≤ bd p N (Nat.card X) ((M + fullCost M) * Nat.card X) := by
  let := Fintype.ofFinite X
  let A (x : X) := (cut (pres_reach ρ x)).range
  have hm (x : X) : Nat.card (A x) ≤ M := (local_card hshort x).trans hc
  rw [add_mul,← bd_mul]
  refine tally (fun i => labels ρ (H i)) (bd_pos _ _ _ _).le ?_ ?_
  · intro S _ g hg
    exact (cnt_inj _ hg).trans ((cnt_coords hm).trans
      (pow_le_pow_left₀ (by norm_num) (grid_two N) _))
  · intro S _ g hg he
    let T := ⨆ j, H (g j)
    have ht (i : S) : (H ∘ g) i ≤ T := le_iSup (H ∘ g) i
    exact full_count hp23 hc _ (ρ.comp T.subtype) rfl hn (pg.to_subgroup T)
      (hin.comp T.subtype_injective) (short_sub hshort T.subtype)
      S _ (family_of (hi.comp hg) ht) (full_generated ρ (H ∘ g) he)

lemma short_colored (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hshort : ∀ i, ShortAction (ρ.comp (H i).subtype) C)
    (u : X → X) (hu : ∀ i, coloring (ρ.comp (H i).subtype) = u) :
    cnt I ≤ bd p N (Nat.card X) ((M + fullCost M) * Nat.card X) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact (bd_pos _ _ _ _).le
  let T := colorSub ρ u
  have he (i : I) : H i ≤ T := by
    intro g hg x
    rw [← hu i]
    exact (coloring_iff _ _ _).mpr ⟨⟨g,hg⟩,rfl⟩
  have hs : ShortAction (ρ.comp T.subtype) C := by
    let i := ht.some
    intro x
    have h : Reach (ρ.comp T.subtype) x ⊆ Reach (ρ.comp (H i).subtype) x := by
      rintro _ ⟨g,rfl⟩
      rw [← coloring_iff,hu]
      exact g.property x
    exact (Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)).trans
      (hshort i x)
  exact short_ambient hp23 hc _ hn (pg.to_subgroup T) (hin.comp T.subtype_injective) hs _
    (family_of hi he)

lemma short_count (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hshort : ∀ i, ShortAction (ρ.comp (H i).subtype) C) :
    cnt I ≤ bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  rw [shortCost,add_mul,one_mul,← bd_mul]
  let t (i : I) := coloring (ρ.comp (H i).subtype)
  have h : cnt (X → X) ≤ grid N ^ Nat.card X := by
    rw [cnt_fun]
    exact pow_le_pow_left₀ (cnt_nonneg _) (cnt_grid hn) _
  refine (cnt_fibers t ?_).trans (mul_le_mul_of_nonneg_right h (bd_pos _ _ _ _).le)
  exact fun u => short_colored hp23 hc ρ hn pg hin (H ∘ Subtype.val)
    (hi.comp Subtype.val_injective) (fun j => hshort j.val) u (fun j => j.property)

end Short

/-!
Combining short and long orbits

Lift generators of the projection on the long orbits. These lifts and the
kernel determine the subgroup. The cost of the lifts is bounded using
n/36 generators per n long-orbit points.
-/

section Lifting

variable {I : Type} [Finite I]

variable {E : Type} [Group E] [Finite E]

section
omit [Finite G] [Finite D] [Finite E] [Finite X]

def GeneratesImage (b : G →* E) (H : Subgroup G) {m : ℕ} (u : Fin m → G) : Prop :=
  (∀ j, u j ∈ H) ∧ ∀ T : Subgroup G, (∀ j, u j ∈ T) → H.map b ≤ (H ⊓ T).map b

lemma image_choice (b : G →* E) (H : Subgroup G) {m : ℕ}
    (v : Fin m → H.map b) (hv : Enough ⊥ v) :
    ∃ u : Fin m → G, GeneratesImage b H u := by
  choose u hu he using fun j => Subgroup.mem_map.mp (v j).property
  refine ⟨u,hu,fun T h => ?_⟩
  let A := (H ⊓ T).map b
  have hle : A.subgroupOf (H.map b) = ⊤ :=
    hv _ bot_le (fun i => show (v i).val ∈ A from ⟨_,⟨hu i,h i⟩,he i⟩)
  intro x hx
  exact (show (⟨x,hx⟩ : H.map b) ∈ A.subgroupOf (H.map b) by rw [hle]; trivial)

lemma generation_le {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {H T : Subgroup G} {m : ℕ} {u : Fin m → G} (hu : GeneratesImage b H u)
    (ht : ∀ j, u j ∈ T) (he : joint a b H ≤ joint a b T) : H ≤ T := by
  have hj : H ⊓ b.ker ≤ T ⊓ b.ker := by
    have hl : H ⊓ b.ker ≤ (joint a b T).comap a := Subgroup.map_le_iff_le_comap.mp he
    rw [joint,Subgroup.comap_map_eq] at hl
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (Subgroup.mem_sup_of_normal_right.mp (hl hx))
    have hy' : y ∈ b.ker := (b.ker.mul_mem_cancel_left hz.2).mp hx.2
    have : y ∈ a.ker ⊓ b.ker := ⟨hy,hy'⟩
    rw [hin,Subgroup.mem_bot] at this
    rwa [this,mul_one]
  intro x hx
  obtain ⟨y,hy,he'⟩ := hu.2 T ht (Subgroup.mem_map_of_mem b hx)
  have hm : x*y⁻¹ ∈ H ⊓ b.ker := ⟨H.mul_mem hx (H.inv_mem hy.1),b.mem_ker.mpr
    (by rw [map_mul,map_inv,he',mul_inv_cancel])⟩
  simpa using T.mul_mem (hj hm).1 hy.2

lemma reach_map_proj {ρ : G →* Perm X} {s : Set X} (h : Pres ρ s)
    (H : Subgroup G) (x : s) :
    Nat.card (Reach ((cut h).range.subtype.comp (H.map (proj h)).subtype) x) =
      Nat.card (Reach (ρ.comp H.subtype) x.val) := by
  let u : Reach ((cut h).range.subtype.comp (H.map (proj h)).subtype) x →
      Reach (ρ.comp H.subtype) x.val := fun y => by
    refine ⟨y.val.val, ?_⟩
    obtain ⟨g,hg⟩ := y.property
    obtain ⟨g,hg'⟩ := g
    obtain ⟨k,hk,rfl⟩ := hg'
    exact ⟨⟨k,hk⟩,congrArg Subtype.val hg⟩
  refine Nat.card_congr (Equiv.ofBijective u ⟨?_,?_⟩)
  · intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Reach (ρ.comp H.subtype) x.val => z.val) he))
  · rintro ⟨_,g,rfl⟩
    exact ⟨⟨_,⟨_,Subgroup.mem_map_of_mem (proj h) g.property⟩,rfl⟩,rfl⟩

end

omit [Finite G] in
lemma long_choice (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    (pg : IsPGroup p G) (b : G →* E) (ρ : E →* Perm X) (hi : Function.Injective ρ)
    (H : Subgroup G) (hl : LongAction (ρ.comp (H.map b).subtype) (100000000 * 3^k)) :
    ∃ u : Fin (Nat.card X / 36) → G, GeneratesImage b H u := by
  have ph := (pg.to_subgroup H).map b
  obtain ⟨v,hv⟩ := long_generators ph (all_sections hp23 k hk ph _
    (hi.comp (H.map b).subtype_injective) hl)
  exact image_choice b H v hv

lemma merge_long_short (hp23 : p = 2 ∨ p = 3) {n r d : ℕ} (h : r+d = n) :
    ((p:ℝ)^(n:ℝ)) ^ (d/36 : ℕ) * qbase p r ≤ qbase p n := by
  have hp0 := ppos p
  unfold qbase
  rw [← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  have hdiv : (↑(d/36 : ℕ) : ℝ)*36 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 36
  subst n
  push_cast
  have h1 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (r:ℝ)+d by positivity)
  rcases hp23 with rfl | rfl <;> norm_num <;>
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) d, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (Nat.cast_nonneg (α := ℝ) d),sq_nonneg (d:ℝ)]

lemma split_cost (hp23 : p = 2 ∨ p = 3) (pg : IsPGroup p G)
    {ρ : G →* Perm X} (hi : Function.Injective ρ) (s : Set X) (M N : ℕ) :
    cnt (Fin (Nat.card (sᶜ : Set X) / 36) → G) *
      bd p N (Nat.card s) (shortCost M * Nat.card s) ≤
      bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  have h := size_add s
  rw [cnt_fun,Nat.card_fin,cnt_wt pg,bd,bd,mul_left_comm]
  have hp0 := ppos p
  have ha : (p:ℝ)^(wt p G:ℝ) ≤ (p:ℝ)^(Nat.card X:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (pone p) (by exact_mod_cast wperm_le pg ρ hi)
  apply mul_le_mul (pow_le_pow_right₀ (grid_one _) (Nat.mul_le_mul_left _ (by omega))) _
    (mul_nonneg (by positivity) (qbase_pos _ _).le) (pow_nonneg (grid_pos _).le _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _)
    (qbase_pos _ _).le).trans (merge_long_short hp23 h)

end Lifting

/-!
Counting in a faithful permutation p-group for p equal to two or three
-/

section Split

variable {I : Type} [Finite I]

lemma split_fixed (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M N C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) {ρ : G →* Perm X} (hi : Function.Injective ρ) (hn : Nat.card X ≤ N)
    {s : Set X} (hs : Pres ρ s) (H : I → Subgroup G) (hin : Function.Injective H)
    (hshort : ∀ i x, x ∈ s → Nat.card (Reach (ρ.comp (H i).subtype) x) ≤ C)
    (hlong : ∀ i x, x ∉ s → C ≤ Nat.card (Reach (ρ.comp (H i).subtype) x)) :
    cnt I ≤ bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  let a := proj hs
  let b := proj hs.compl
  have ha := pg.of_surjective _ (onto_proj hs)
  have hlong' (i : I) :
      LongAction ((cut hs.compl).range.subtype.comp ((H i).map b).subtype) (100000000 * 3^k) := by
    intro x
    dsimp only [b]
    rw [reach_map_proj,← he]
    exact hlong i x.val x.property
  choose u hu using fun i => long_choice hp23 k hk pg b (cut hs.compl).range.subtype
    (cut hs.compl).range.subtype_injective (H i) (hlong' i)
  have hs' (i : I) : ShortAction ((cut hs).range.subtype.comp (joint a b (H i)).subtype) C := by
    intro x
    change Nat.card (Reach ((cut hs).range.subtype.comp
      (((H i) ⊓ b.ker).map (proj hs)).subtype) x) ≤ C
    rw [reach_map_proj]
    have hsub : Reach (ρ.comp ((H i) ⊓ b.ker).subtype) x.val ⊆
        Reach (ρ.comp (H i).subtype) x.val := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨g.val,g.property.1⟩,rfl⟩
    exact (Nat.card_le_card_of_injective (Set.inclusion hsub)
      (Set.inclusion_injective hsub)).trans (hshort i x.val x.property)
  refine le_trans ?_ (split_cost hp23 pg hi s M N)
  apply cnt_fibers u
  intro j
  have hle (i l : {i // u i = j}) (h : joint a b (H i.val) ≤ joint a b (H l.val)) :
      H i.val ≤ H l.val :=
    generation_le (cuts_inj hi hs) (hu i.val) (by rw [i.property.trans l.property.symm]; exact (hu l.val).1) h
  have hin' : Function.Injective (fun i : {i // u i = j} => joint a b (H i.val)) :=
    fun i l h => Subtype.ext (hin (le_antisymm (hle i l h.le) (hle l i h.ge)))
  exact short_count hp23 hc _ (by have := size_add s; omega) ha (cut hs).range.subtype_injective
    _ hin' (fun i => hs' i.val)

def shortSet (ρ : G →* Perm X) (C : ℕ) (H : Subgroup G) : Set X :=
  {x | Nat.card (Reach (ρ.comp H.subtype) x) ≤ C}

omit [Finite G] [Finite X] in
lemma reach_of {ρ : G →* Perm X} {H T : Subgroup G} (h : H ≤ T) (x : X) :
    Reach ((ρ.comp T.subtype).comp (H.subgroupOf T).subtype) x =
      Reach (ρ.comp H.subtype) x := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val.val,g.property⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨⟨g.val,h g.property⟩,g.property⟩,rfl⟩

lemma split_color (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) {ρ : G →* Perm X} (hi : Function.Injective ρ)
    (s : Set X) (H : I → Subgroup G) (hin : Function.Injective H)
    (hs : ∀ i, shortSet ρ C (H i) = s) :
    cnt I ≤ bd p (Nat.card X) (Nat.card X) (shortCost M * Nat.card X) := by
  let T := colorSub ρ s
  have hle (i : I) : H i ≤ T := by
    intro g hg x
    rw [← hs i]
    apply propext
    have h : ρ g x ∈ Reach (ρ.comp (H i).subtype) x := ⟨⟨g,hg⟩,rfl⟩
    change Nat.card (Reach (ρ.comp (H i).subtype) (ρ g x)) ≤ C ↔
      Nat.card (Reach (ρ.comp (H i).subtype) x) ≤ C
    rw [reach_iff _ h]
  have hp' : Pres (ρ.comp T.subtype) s :=
    fun g x hx => (iff_of_eq (g.property x)).mpr hx
  refine split_fixed hp23 k hk he hc (pg.to_subgroup T) (hi.comp T.subtype_injective) le_rfl hp'
    _ (family_of hin hle) ?_ ?_
  · intro i x hx
    rw [reach_of (hle i)]
    rw [← hs i] at hx
    exact hx
  · intro i x hx
    rw [reach_of (hle i)]
    rw [← hs i] at hx
    exact le_of_not_ge hx

def permCost (M : ℕ) := 1 + shortCost M

lemma small_prime_count (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ bd p (Nat.card X) (Nat.card X) (permCost M * Nat.card X) := by
  rw [permCost,add_mul,one_mul,← bd_mul]
  have h : cnt (Set X) ≤ grid (Nat.card X) ^ Nat.card X := by
    rw [cnt_set]
    exact pow_le_pow_left₀ (by norm_num) (grid_two _) _
  refine (cnt_fibers (shortSet ρ C) ?_).trans (mul_le_mul_of_nonneg_right h (bd_pos _ _ _ _).le)
  exact fun s => split_color hp23 k hk he hc pg hi s Subtype.val Subtype.val_injective
    (fun i => i.property)

end Split

/-!
Uniform prime bound

At primes at least five the general weight bound and Legendre's formula
suffice. The error from the small primes is a power of n + 2 with exponent
linear in n. Choose a common absolute coefficient for n log₂ n.
-/

section Prime

variable {I : Type} [Finite I]

lemma change_base (p : ℕ) [hp : Fact p.Prime] {a : ℝ} (ha : 0 ≤ a) :
    (p:ℝ)^a ≤ (2:ℝ)^(((p:ℝ)-1)*a) := by
  have hnat : p ≤ 2^(p-1) := by
    have h := Nat.lt_two_pow_self (n := p-1)
    have := hp.out.pos
    omega
  have hle : (p:ℝ) ≤ 2^((p:ℝ)-1) := by
    rw [← show ((p-1:ℕ):ℝ) = (p:ℝ)-1 by rw [Nat.cast_sub hp.out.pos,Nat.cast_one],Real.rpow_natCast]
    exact_mod_cast hnat
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  exact Real.rpow_le_rpow (by positivity) hle ha

lemma small_price (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    qbase p n ≤ (2:ℝ)^((n:ℝ)^2/16 + 4*n) := by
  have hp0 := ppos p
  refine (change_base p (by positivity : 0 ≤ ((n:ℝ)/p)^2/4 + 2*n)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases hp23 with rfl | rfl <;> norm_num <;>
    nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]

lemma large_price (hp5 : 5 ≤ p) (pg : IsPGroup p G)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ (2:ℝ)^((Nat.card X:ℝ)^2/16 + 4*Nat.card X) := by
  have wh := (wperm pg ρ hi).1
  have hm : ((p:ℝ)-1) * wt p G ≤ Nat.card X := by
    rw [← show ((p-1:ℕ):ℝ) = (p:ℝ)-1 by rw [Nat.cast_sub hp.out.pos,Nat.cast_one]]
    exact_mod_cast wh
  have hw : 4*(wt p G:ℝ) ≤ Nat.card X :=
    (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ p - (1:ℝ) by
      have : (5:ℝ) ≤ p := by exact_mod_cast hp5
      linarith) (Nat.cast_nonneg _)).trans hm
  refine (subgroup_count pg).trans ((change_base _ (by positivity)).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [hm, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (wt p G)),
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (Nat.card X)),
    Nat.cast_nonneg (α := ℝ) (Nat.card X)]

lemma uniform_count (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ grid (Nat.card X) ^ (permCost M * Nat.card X) *
      (2:ℝ)^((Nat.card X:ℝ)^2/16 + 4*Nat.card X) := by
  by_cases hp23 : p = 2 ∨ p = 3
  · exact (small_prime_count hp23 k hk he hc pg ρ hi).trans
      (mul_le_mul_of_nonneg_left (small_price hp23 _) (pow_nonneg (grid_pos _).le _))
  · have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      have : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp.out)
      omega
    exact (large_price hp5 pg ρ hi).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (grid_one _)))

lemma grid_power (n t : ℕ) (hn : 2 ≤ n) :
    grid n ^ (t*n) ≤ (2:ℝ)^(2*(t:ℝ)*n*Real.logb 2 n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : grid n ≤ (n:ℝ)^2 := by unfold grid; nlinarith
  refine (pow_le_pow_left₀ (grid_pos n).le hle _).trans (le_of_eq ?_)
  rw [show 2*(t:ℝ)*n*Real.logb 2 n = Real.logb 2 (n:ℝ) * (↑(2*(t*n) : ℕ) : ℝ)
    by push_cast; ring,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_logb
    (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hn0, Real.rpow_natCast,← pow_mul]

lemma absorb_grid (n t : ℕ) (hn : 2 ≤ n) :
    grid n ^ (t*n) * (2:ℝ)^((n:ℝ)^2/16 + 4*n) ≤
      (2:ℝ)^((n:ℝ)^2/16 + (2*(t:ℝ)+4)*n*Real.logb 2 n) := by
  have hlog : (1:ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  refine (mul_le_mul_of_nonneg_right (grid_power n t hn) (by positivity :
    0 ≤ (2:ℝ)^((n:ℝ)^2/16 + 4*n))).trans ?_
  rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

def PrimeBudget (γ : ℝ) : Prop :=
  ∀ (p n : ℕ), p.Prime → p ≤ n → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ ρ : G →* Perm (Fin n), Function.Injective ρ →
    (Nat.card (Subgroup G):ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + γ*n*Real.logb 2 n)

theorem prime_bound : ∃ γ : ℝ, 0 ≤ γ ∧ PrimeBudget γ := by
  have hpos : 0 < gain := by unfold gain; norm_num
  obtain ⟨k,hk⟩ := exists_nat_gt (1002 / gain)
  let C := 100000000 * 3^k
  let M := C.factorial
  refine ⟨2*(permCost M:ℝ) + 4,by positivity,?_⟩
  intro p n hp hn G _ _ pg ρ hi
  have : Fact p.Prime := ⟨hp⟩
  have h := uniform_count k ((div_lt_iff₀ hpos).mp hk) (C := C) (M := M) rfl le_rfl pg ρ hi
  rw [Nat.card_fin] at h
  exact h.trans (absorb_grid n _ (hp.two_le.trans hn))

end Prime

end PermEstimate
end

/-!
The following nilpotent cover and the Sylow degree lemmas are adapted from the
repository proofs of Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H1
and its sibling H2. The cover count is adapted from the corresponding
reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.
We count subgroups directly in the faithful Sylow actions.
-/

section
open scoped BigOperators Pointwise
open Equiv

namespace NCover

variable {G : Type} [Group G] [Finite G]

-- Project onto one Sylow factor of the finite nilpotent group.
private theorem projection [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card G).primeFactors) :
    ∃ (P : Sylow p G) (f : G →* P), Function.Surjective f ∧ ¬ p ∣ Nat.card f.ker := by
  classical
  let i : (Nat.card G).primeFactors := ⟨p, hp⟩
  let P : Sylow p G := default
  let e := (Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)).symm
  let f := ((Pi.evalMonoidHom (fun Q : Sylow p G => Q) P).comp
    (Pi.evalMonoidHom (fun j : (Nat.card G).primeFactors => ∀ Q : Sylow (j : ℕ) G, Q) i)).comp
    e.toMonoidHom
  have hs : Function.Surjective f := by
    intro x
    exact ⟨e.symm (Pi.mulSingle i (Pi.mulSingle P x)), by simp [f]⟩
  refine ⟨P, f, hs, ?_⟩
  have hi : f.ker.index = Nat.card P := by
    rw [Subgroup.index_ker, f.range_eq_top_of_surjective hs, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hc := f.ker.card_mul_index
  rw [hi, ← P.1.index_mul_card] at hc
  have he : Nat.card f.ker = P.1.index := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  rw [he]
  exact P.not_dvd_index

-- The kernel has order prime to p, also after restriction to H.
-- Thus projecting H preserves the p-part of its order.
private theorem coordSize {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (f : G →* P) (hf : Function.Surjective f) (hk : ¬ p ∣ Nat.card f.ker)
    (H : Subgroup G) :
    (H.map f).index = p ^ H.index.factorization p := by
  classical
  let k := f.ker.subgroupOf H
  have hn : ¬ p ∣ Nat.card k := fun d => hk
    (d.trans (Subgroup.card_comap_dvd_of_injective f.ker H.subtype H.subtype_injective))
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
  have h2 := k.card_mul_index
  change Nat.card k * f.ker.relIndex H = _ at h2
  rw [Subgroup.relIndex_ker] at h2
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow hp.out).mp
    (P.card_eq_multiplicity ▸ (H.map f).index_dvd_card)
  rw [he, ← Nat.factorization_pow_self hp.out (n := b), ← he]
  congr 1
  have val (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).factorization p = a.factorization p + b.factorization p := by
    simp [Nat.factorization_mul ha hb]
  have eqv := congrArg (fun n : ℕ => n.factorization p)
    (show Nat.card k * Nat.card (H.map f) * H.index =
      Nat.card f.ker * (Nat.card (H.map f) * (H.map f).index) by
        rw [h2, H.card_mul_index, (H.map f).card_mul_index, h1])
  rw [val _ _ (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') H.index_ne_zero_of_finite,
    val _ _ Nat.card_pos.ne' Nat.card_pos.ne',
    val _ _ Nat.card_pos.ne' (mul_ne_zero Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite),
    val _ _ Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd hk] at eqv
  omega

private abbrev Axis (m p : ℕ) := Fin (p ^ m.factorization p)
private abbrev Grid (m : ℕ) := ∀ p : m.primeFactors, Axis m p
private noncomputable def selected (m : ℕ) (p : m.primeFactors) :
    Sylow (p : ℕ) (Perm (Axis m p)) := default
private abbrev Actors (m : ℕ) := ∀ p : m.primeFactors, selected m p

private theorem nilActors (m : ℕ) : Group.IsNilpotent (Actors m) := by
  have (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have (p : m.primeFactors) : Group.IsNilpotent (selected m p) :=
    (selected m p).isPGroup'.isNilpotent
  exact Group.isNilpotent_pi

private def actGrid (m : ℕ) : Actors m →* Perm (Grid m) where
  toFun u := Equiv.piCongrRight fun p => (u p).val
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def cardEquiv {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A = Nat.card B) : A ≃ B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

private theorem fitAxis {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hP : IsPGroup p P)
    {A B : Type} [MulAction P A] [Finite A] [Finite B] (h : Nat.card A = Nat.card B)
    (L : Sylow p (Perm B)) :
    ∃ e : A ≃ B, ∀ g : P, ∃ u : L, ∀ x : A, e (g • x) = u.val (e x) := by
  classical
  let e := cardEquiv h
  let rho := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom P A)
  obtain ⟨Q, hQ⟩ := (hP.of_surjective rho.rangeRestrict rho.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (Perm B) Q L
  refine ⟨e.trans b, fun g => ?_⟩
  have hu : (MulAut.conj b) (rho g) ∈ L := by
    rw [← hb]
    exact ⟨rho g, hQ ⟨g, rfl⟩, rfl⟩
  refine ⟨⟨_, hu⟩, fun x => ?_⟩
  change b (e (g • x)) = b (e (g • e.symm (b.symm (b (e x)))))
  simp

private theorem oneAxis [Group.IsNilpotent G] (H : Subgroup G)
    (p : H.index.primeFactors) :
    ∃ (K : Subgroup G) (c : G ⧸ H → Axis H.index p),
      H ≤ K ∧ K.index = (p : ℕ) ^ H.index.factorization p ∧
      (∀ x y : G, c x = c y ↔ x⁻¹*y ∈ K) ∧
      ∀ g : G, ∃ u : selected H.index p, ∀ z, c (g • z) = u.val (c z) := by
  classical
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd := (Nat.dvd_of_mem_primeFactors p.2).trans H.index_dvd_card
  obtain ⟨P, f, hf, hk⟩ := projection (G := G) (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩)
  let J := H.map f
  have hsize := coordSize P f hf hk H
  obtain ⟨e, he⟩ := fitAxis (A := P ⧸ J) P.isPGroup'
    (by rw [Nat.card_fin]; exact hsize) (selected H.index p)
  let t : G ⧸ H → P ⧸ J := Quotient.map' f (fun a b hab => by
    apply (QuotientGroup.leftRel_apply).2
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f (QuotientGroup.leftRel_apply.mp hab))
  refine ⟨J.comap f, e ∘ t, Subgroup.le_comap_map f H, (J.index_comap_of_surjective hf).trans hsize, ?_, ?_⟩
  · intro x y
    change e (QuotientGroup.mk (f x)) = e (QuotientGroup.mk (f y)) ↔ f (x⁻¹*y) ∈ J
    rw [e.injective.eq_iff, QuotientGroup.eq, map_mul, map_inv]
  · intro g
    obtain ⟨u, hu⟩ := he (f g)
    refine ⟨u, fun z => Quotient.inductionOn' z (fun x => ?_)⟩
    change e (QuotientGroup.mk (f (g*x))) = u.val (e (QuotientGroup.mk (f x)))
    rw [map_mul]
    exact hu (QuotientGroup.mk (f x))

private theorem fitCosets [Group.IsNilpotent G] (H : Subgroup G) :
    ∃ e : G ⧸ H ≃ Grid H.index, ∀ g : G, ∃ u : Actors H.index,
      ∀ z, e (g • z) = actGrid _ u (e z) := by
  classical
  choose K c hle hsize hsame hact using oneAxis H
  let J := iInf K
  have hHJ : H ≤ J := le_iInf hle
  -- Every prime-power factor of the original index divides the intersection index.
  have hJI : H.index ∣ J.index := by
    apply (Nat.factorization_le_iff_dvd H.index_ne_zero_of_finite J.index_ne_zero_of_finite).mp
    intro p
    by_cases hp : p ∈ H.index.primeFactors
    · have hd := Subgroup.index_dvd_of_le (iInf_le K ⟨p, hp⟩)
      rw [hsize] at hd
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization J.index_ne_zero_of_finite).mp hd
    · have hz : H.index.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ H.index.factorization.support by simpa using hp))
      rw [hz]
      exact Nat.zero_le _
  have hEq : H = J := by
    by_contra hn
    exact (not_lt_of_ge (Nat.le_of_dvd J.index_ne_zero_of_finite.bot_lt hJI)) (Subgroup.index_strictAnti (lt_of_le_of_ne hHJ hn))
  let t : G ⧸ H → Grid H.index := fun z p => c p z
  have hinj : Function.Injective t := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ x =>
      induction b using Quotient.inductionOn' with
      | _ y =>
        intro h
        apply QuotientGroup.eq.mpr
        rw [hEq]
        exact Subgroup.mem_iInf.mpr fun p => (hsame p x y).mp (congrFun h p)
  refine ⟨Equiv.ofBijective t ((Nat.bijective_iff_injective_and_card t).mpr ⟨hinj, ?_⟩), ?_⟩
  · change H.index = Nat.card (∀ p : H.index.primeFactors, Axis H.index p)
    rw [Nat.card_pi]
    simpa only [Axis, Nat.card_fin] using Nat.prod_primeFactors_coe_pow_factorization H.index_ne_zero_of_finite
  · intro g
    choose u hu using fun p => hact p g
    exact ⟨u, fun z => funext fun p => hu p z⟩

private abbrev Block {n : ℕ} (a : Nat.Partition n) := ↥a.parts.toEnumFinset
private abbrev degree {n : ℕ} {a : Nat.Partition n} (j : Block a) := j.val.1
private abbrev Model {n : ℕ} (a : Nat.Partition n) := Σ j : Block a, Grid (degree j)
private abbrev BlockActors {n : ℕ} (a : Nat.Partition n) := ∀ j : Block a, Actors (degree j)

private noncomputable def blockAct {n : ℕ} (a : Nat.Partition n) : BlockActors a →* Perm (Model a) :=
  (Perm.sigmaCongrRightHom _).comp (MonoidHom.pi fun j =>
    (actGrid (degree j)).comp (Pi.evalMonoidHom _ j))

private theorem matchIndices {I J : Type} [Fintype I] [Fintype J] (m : I → ℕ) (d : J → ℕ)
    (h : Finset.univ.val.map m = Finset.univ.val.map d) :
    ∃ r : I ≃ J, ∀ i, d (r i) = m i := by
  classical
  have hc {A : Type} [Fintype A] (f : A → ℕ) (k : ℕ) :
      Nat.card {i // f i = k} = (Finset.univ.val.map f).count k := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
      ← Finset.filter_val, eq_comm]
  let v (k : ℕ) : {i // m i = k} ≃ {j // d j = k} := cardEquiv (by rw [hc, hc, h])
  exact ⟨Equiv.ofFiberEquiv v, Equiv.ofFiberEquiv_map v⟩

private theorem fitCosetsOfSize [Group.IsNilpotent G] (H : Subgroup G) (m : ℕ)
    (hm : H.index = m) :
    ∃ e : G ⧸ H ≃ Grid m, ∀ g : G, ∃ u : Actors m, ∀ z, e (g • z) = actGrid m u (e z) := by
  subst m
  exact fitCosets H

private theorem modelAction {n : ℕ} (S : Subgroup (Perm (Fin n))) [Group.IsNilpotent S] :
    ∃ (a : Nat.Partition n) (E : Model a ≃ Fin n),
      ∀ g : S, ∃ u : BlockActors a, ∀ x, E (blockAct a u x) = g.val (E x) := by
  classical
  let I := Quotient (MulAction.orbitRel S (Fin n))
  let : Fintype I := Fintype.ofFinite _
  let H (i : I) := MulAction.stabilizer S i.out
  let m (i : I) := (H i).index
  let E₀ : Fin n ≃ Σ i : I, S ⧸ H i := MulAction.selfEquivSigmaOrbitsQuotientStabilizer S (Fin n)
  let a : Nat.Partition n := {
    parts := Finset.univ.val.map m
    parts_pos := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
      exact (H i).index_ne_zero_of_finite.bot_lt
    parts_sum := by
      change ∑ i, m i = n
      simpa only [Nat.card_sigma, Nat.card_fin, m, Subgroup.index] using Nat.card_congr E₀.symm }
  have hD : Finset.univ.val.map (degree (a := a)) = a.parts := by
    change Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ)) = _
    rw [← Multiset.map_map]
    rw [← Finset.attach_eq_univ, Finset.attach_val, Multiset.attach_map_val]
    exact a.parts.map_toEnumFinset_fst
  -- Match equal-sized orbits to the numbered occurrences of that part.
  obtain ⟨r, hr⟩ := matchIndices m (degree (a := a)) hD.symm
  choose e he using fun j : Block a => fitCosetsOfSize (H (r.symm j)) (degree j)
    (by simpa using (hr (r.symm j)).symm)
  let E : Model a ≃ Fin n := ((Equiv.sigmaCongrRight fun j => (e j).symm).trans
    (Equiv.sigmaCongrLeft (β := fun i => S ⧸ H i) r.symm)).trans E₀.symm
  refine ⟨a, E, fun g => ?_⟩
  choose u hu using fun j => he j g
  refine ⟨u, ?_⟩
  rintro ⟨j, x⟩
  have hx : (e j).symm (actGrid _ (u j) x) = g • (e j).symm x := by
    apply (e j).injective
    simpa using (hu j ((e j).symm x)).symm
  change MulAction.ofQuotientStabilizer S _ ((e j).symm (actGrid _ (u j) x)) =
    g • MulAction.ofQuotientStabilizer S _ ((e j).symm x)
  rw [hx, MulAction.ofQuotientStabilizer_smul]

variable {n : ℕ}

-- A Sylow subgroup is already visible on the axes carrying its prime.
-- We charge their disjoint union to the original blocks.
private abbrev Label (a : Nat.Partition n) := Σ j : Block a, (degree j).primeFactors
private abbrev primeOf {a : Nat.Partition n} (i : Label a) : ℕ := i.2.val
private abbrev Line {a : Nat.Partition n} (i : Label a) := Axis (degree i.1) i.2
private abbrev Points (a : Nat.Partition n) (p : ℕ) :=
  Σ i : {i : Label a // primeOf i = p}, Line i.val

private theorem axis_sum (m : ℕ) (hm : 0 < m) :
    (∑ q : m.primeFactors, Nat.card (Axis m q)) ≤ m := by
  let f (q : m.primeFactors) := (q : ℕ) ^ m.factorization q
  have big (q : m.primeFactors) : 2 ≤ f q := by
    have h : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using q.property)
    have hp := Nat.prime_of_mem_primeFactors q.property
    exact hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ h))
  have bound (s : Finset m.primeFactors) : (∑ q ∈ s, f q) ≤ ∏ q ∈ s, f q := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s h ih =>
      rw [Finset.sum_insert h, Finset.prod_insert h]
      rcases s.eq_empty_or_nonempty with rfl | ⟨r,hr⟩
      · simp
      refine (Nat.add_le_add_left ih _).trans (Nat.add_le_mul (big q) ?_)
      exact (big r).trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr).trans ih)
  simpa only [Axis,Nat.card_fin,f] using
    (bound Finset.univ).trans (Nat.prod_primeFactors_coe_pow_factorization hm.ne').ge

private theorem budget (a : Nat.Partition n) (s : Finset ℕ) :
    (∑ p : s, Nat.card (Points a p)) ≤ n := by
  classical
  let J := Σ i : Label a, Line i
  let forget : (Σ p : s, Points a p) → J := fun z => ⟨z.2.1.1,z.2.2⟩
  have hinj : Function.Injective forget := by
    rintro ⟨p,⟨i,hi⟩,x⟩ ⟨q,⟨j,hj⟩,y⟩ h
    change (⟨i,x⟩ : J) = ⟨j,y⟩ at h
    cases h
    have : p = q := Subtype.ext (hi.symm.trans hj)
    subst q
    rfl
  rw [← Nat.card_sigma]
  refine (Nat.card_le_card_of_injective forget hinj).trans ?_
  unfold J
  rw [Nat.card_sigma,Fintype.sum_sigma]
  have sum : ∑ j : Block a, degree j = n := by
    change (Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ))).sum = _
    rw [← Multiset.map_map,← Finset.attach_eq_univ,Finset.attach_val,Multiset.attach_map_val,
      a.parts.map_toEnumFinset_fst,a.parts_sum]
  exact (Finset.sum_le_sum fun j _ =>
    axis_sum (degree j) (a.parts_pos (Multiset.mem_of_mem_toEnumFinset j.property))).trans sum.le

private theorem faithful (a : Nat.Partition n) {p : ℕ} (hp : p.Prime)
    (P : Sylow p (BlockActors a)) :
    ∃ f : P →* Perm (Fin (Nat.card (Points a p))), Function.Injective f := by
  classical
  let F : P →* Perm (Points a p) :=
    (Perm.sigmaCongrRightHom _).comp (MonoidHom.pi fun i : {i : Label a // primeOf i = p} =>
      ((selected (degree i.val.1) i.val.2).1.subtype).comp
        ((Pi.evalMonoidHom _ i.val.2).comp ((Pi.evalMonoidHom _ i.val.1).comp P.1.subtype)))
  let e := Finite.equivFinOfCardEq (show Nat.card (Points a p) = _ from rfl)
  refine ⟨e.permCongrHom.toMonoidHom.comp F,e.permCongrHom.injective.comp ?_⟩
  apply (MonoidHom.ker_eq_bot_iff F).mp
  apply eq_bot_iff.mpr
  intro g hg
  change F g = 1 at hg
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  funext j q
  by_cases h : (q : ℕ) = p
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    let i : {i : Label a // primeOf i = p} := ⟨⟨j,q⟩,h⟩
    have hx := congrArg (fun σ : Perm (Points a p) => σ ⟨i,x⟩) hg
    exact eq_of_heq (Sigma.ext_iff.mp hx).2
  · let π : P →* selected (degree j) q :=
      (Pi.evalMonoidHom _ q).comp ((Pi.evalMonoidHom _ j).comp P.1.subtype)
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_orderOf_dvd_pow g
    obtain ⟨l,hl⟩ := (selected (degree j) q).isPGroup'.exists_orderOf_dvd_pow (π g)
    change π g = 1
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (Nat.coprime_pow_primes l k (Nat.prime_of_mem_primeFactors q.property) hp h)
      hl ((orderOf_map_dvd π g).trans hk))

-- An index with no prime divisor is one. Apply this inside H to H ∩ K.
private theorem determined {D : Type} [Group D] [Finite D] [Group.IsNilpotent D]
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) (H K : Subgroup D)
    (eq : ∀ p, H.comap (P p).1.subtype = K.comap (P p).1.subtype) : H ≤ K := by
  let L := K.comap H.subtype
  suffices L.index = 1 from fun x hx => show (⟨x,hx⟩ : H) ∈ L by
    rw [Subgroup.index_eq_one.mp this]; trivial
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  letI : Fact p.Prime := ⟨hp⟩
  let i : (Nat.card D).primeFactors := ⟨p,Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans (L.index_dvd_card.trans H.card_subgroup_dvd_card),Nat.card_pos.ne'⟩⟩
  let Q : Sylow p H := default
  apply Q.not_dvd_index
  refine hd.trans (Subgroup.index_dvd_of_le ?_)
  intro x hx
  obtain ⟨R,hR⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
  have h : x.val ∈ (P i).1 := (R.isPGroup'.le_sylow_of_normal (P i))
    (hR (Subgroup.mem_map_of_mem _ hx))
  have hx' : (⟨_,h⟩ : P i) ∈ H.comap (P i).1.subtype := x.2
  rw [eq] at hx'
  exact hx'



open PermEstimate

private theorem perm_factorial_bound (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (n : ℝ)) * (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hPow : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn0,
      Real.rpow_natCast]
  have hFin : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  calc
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hFin]
      exact_mod_cast n.factorial_le_pow
    _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) * Real.logb 2 n) := by
      rw [hPow, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hlog)]

lemma sum_cost {I : Type} [Fintype I] (m : I → ℕ) (n : ℕ) (γ : ℝ)
    (hm : ∀ i, 2 ≤ m i) (hn : ∑ i, m i ≤ n) (hγ : 0 ≤ γ) :
    (∑ i, ((m i:ℝ)^2/16 + γ*(m i:ℝ)*Real.logb 2 (m i:ℝ))) ≤
      (n:ℝ)^2/16 + γ*(n:ℝ)*Real.logb 2 (n:ℝ) := by
  have hsum : (∑ i, (m i : ℝ)) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hnpos)
  have hsq : ∑ i, (m i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.cast_nonneg (m i)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i)) hsum 2)
  calc
    _ ≤ ∑ i, ((m i:ℝ)^2/16 + γ*(m i:ℝ)*Real.logb 2 (n:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm₀ : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i from lt_of_lt_of_le (by decide) (hm i))
      have hmn : (m i:ℝ) ≤ n := (Finset.single_le_sum
        (fun j _ => Nat.cast_nonneg (m j)) hi).trans hsum
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) hm₀ hmn) (mul_nonneg hγ (Nat.cast_nonneg _)))
    _ = (∑ i, (m i:ℝ)^2) / 16 + γ * (∑ i, (m i:ℝ)) * Real.logb 2 (n:ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hsq (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hγ) hlogn)

private theorem blockBound {γ : ℝ} (hγ : 0 ≤ γ) (count : PrimeBudget γ)
    (a : Nat.Partition n) :
    cnt (Subgroup (BlockActors a)) ≤ (2:ℝ)^((n:ℝ)^2/16 + γ*n*Real.logb 2 n) := by
  classical
  let D := BlockActors a
  have (j : Block a) : Group.IsNilpotent (Actors (degree j)) := nilActors _
  letI : Group.IsNilpotent D := Group.isNilpotent_pi
  let S := (Nat.card D).primeFactors
  let P (p : S) : Sylow p D := default
  let m (p : S) := Nat.card (Points a p)
  let c (p : S) : ℝ := (m p:ℝ)^2/16 + γ*(m p:ℝ)*Real.logb 2 (m p:ℝ)
  have each (p : S) : 2 ≤ m p ∧ (Nat.card (Subgroup (P p)):ℝ) ≤ (2:ℝ) ^ c p := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    letI : Fact (p : ℕ).Prime := ⟨hp⟩
    obtain ⟨f,hf⟩ := faithful a hp (P p)
    have hd := Nat.dvd_of_mem_primeFactors p.property
    rw [← (P p).1.card_mul_index] at hd
    have dvd := ((hp.dvd_mul.mp hd).resolve_right (P p).not_dvd_index).trans
      (Subgroup.card_dvd_of_injective f hf)
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at dvd
    have le := hp.dvd_factorial.mp dvd
    exact ⟨hp.two_le.trans le, count p (m p) hp le _ (P p).isPGroup' f hf⟩
  let tag (H : Subgroup D) (p : S) := H.comap (P p).1.subtype
  have inj : Function.Injective tag := fun H K h =>
    le_antisymm (determined P H K (congrFun h)) (determined P K H (congrFun h.symm))
  calc
    _ ≤ cnt (∀ p : S, Subgroup (P p)) := cnt_inj tag inj
    _ ≤ ∏ p : S, (2:ℝ) ^ c p := by
      rw [cnt,Nat.card_pi,Nat.cast_prod]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p _ => (each p).2)
    _ = (2:ℝ) ^ (∑ p : S, c p) := (Real.rpow_sum_of_pos (by norm_num) c Finset.univ).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sum_cost m n γ (fun p => (each p).1) (budget a S) hγ)

-- Count the partition, one change of coordinates and a subgroup of the
-- block product. Every nilpotent subgroup is the image of such a subgroup.
theorem total {γ : ℝ} (hγ : 0 ≤ γ) (hc : PrimeBudget γ) (hn : 2 ≤ n) :
    (Nat.card {H : Subgroup (Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2:ℝ)^((n:ℝ)^2/16 + (γ+2)*n*Real.logb 2 n) := by
  classical
  let G := Perm (Fin n)
  let Y := {H : Subgroup G // Group.IsNilpotent H}
  let Reps (a : Nat.Partition n) := (Model a ≃ Fin n) × Subgroup (BlockActors a)
  let φ (a : Nat.Partition n) (e : Model a ≃ Fin n) : BlockActors a →* G :=
    e.permCongrHom.toMonoidHom.comp (blockAct a)
  let decode (z : Σ a, Reps a) := z.2.2.map (φ z.1 z.2.1)
  have code (H : Y) : ∃ z, decode z = H.val := by
    letI := H.property
    obtain ⟨a,e,he⟩ := modelAction H.val
    refine ⟨⟨a,e,H.val.comap (φ a e)⟩,Subgroup.map_comap_eq_self ?_⟩
    intro x hx
    obtain ⟨u,hu⟩ := he ⟨x,hx⟩
    refine ⟨u,Equiv.ext fun y => ?_⟩
    change e (blockAct a u (e.symm y)) = x y
    simpa using hu (e.symm y)
  choose tag htag using code
  let q := (n:ℝ)^2/16 + γ*n*Real.logb 2 n
  have part : (Fintype.card (Nat.Partition n) : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [Real.rpow_natCast]
    have le := Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
      Nat.Partition.ofComposition_surj
    rw [composition_card] at le
    exact_mod_cast le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1))
  have coord (a : Nat.Partition n) : cnt (Model a ≃ Fin n) ≤ cnt G := by
    by_cases h : Nonempty (Model a ≃ Fin n)
    · let e := Classical.choice h
      exact Nat.cast_le.mpr (Nat.card_congr (Equiv.equivCongr e (Equiv.refl (Fin n)))).le
    have : IsEmpty (Model a ≃ Fin n) := not_nonempty_iff.mp h
    rw [cnt_empty]; exact cnt_nonneg _
  calc
    _ ≤ cnt (Σ a, Reps a) := cnt_inj tag fun x y h =>
      Subtype.ext ((htag x).symm.trans ((congrArg decode h).trans (htag y)))
    _ = ∑ a : Nat.Partition n, cnt (Reps a) := by simp only [cnt,Nat.card_sigma,Nat.cast_sum]
    _ ≤ ∑ _ : Nat.Partition n, cnt G * (2:ℝ)^q := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold Reps
      rw [cnt_prod]
      exact mul_le_mul (coord a) (blockBound hγ hc a) (cnt_nonneg _) (cnt_nonneg _)
    _ ≤ (2:ℝ)^(2*(n:ℝ)*Real.logb 2 n) * (2:ℝ)^q := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right part (cnt_nonneg G)).trans
        (perm_factorial_bound n hn)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      unfold q
      congr 1
      ring
end NCover

end

theorem RoneyDougalTracey.case3 : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.H1 := by
  classical
  obtain ⟨γ, hγ, hCounts⟩ := PermEstimate.prime_bound
  refine ⟨γ + 2, by positivity, ?_⟩
  intro n
  by_cases hn : 1 < n
  · exact NCover.total hγ hCounts hn
  · have hle : n ≤ 1 := Nat.le_of_not_lt hn
    have hcard : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} ≤ 1 := by
      have : Subsingleton (Fin n) := ⟨fun x y => Fin.ext (by omega)⟩
      have : Subsingleton (Equiv.Perm (Fin n)) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
      have : Subsingleton (Subgroup (Equiv.Perm (Fin n))) := ⟨fun x y => by
        ext g
        rw [Subsingleton.elim g 1]
        simp⟩
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
    have hexp : 0 ≤ (n : ℝ) ^ 2 / 16 + (γ + 2) * (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    calc
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + (γ + 2) * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) hexp
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.lean (@Qwert-ly)
section
-- Adapted from proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H2.R1.H2.lean (same author, generalized to arbitrary Monotone g and all n).

-- Credit: @Qwert-ly

/-
We charge extra generators to points fixed by the final bounded-orbit subgroup.
A large prime divisor gives a long cycle and a cheap stabilizer chain. For the
other primes we arrange the rows in recursively ordered Sylow orbits. An orbit
potential and a width bound leave few strict extensions. Their generators come
from a short list of Sylow subgroups, so each costs only linearly many bits.
The only reduction to solvable groups takes place on bounded orbits.
-/

/- Orbit lengths and the increase of a truncated orbit sum along stabilizer chains -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def len (K : Subgroup G) (x : X) : ℕ := Nat.card (orbit K x)

theorem len_pos (K : Subgroup G) (x : X) : 0 < len K x :=
  by
    let _ : Nonempty (orbit K x) := ⟨⟨x, mem_orbit_self _⟩⟩
    exact Nat.card_pos

theorem orb_sub {J K : Subgroup G} (h : J ≤ K) (x : X) : orbit J x ⊆ orbit K x := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, h g.2⟩, rfl⟩

theorem len_mono {J K : Subgroup G} (h : J ≤ K) (x : X) : len J x ≤ len K x :=
  Nat.card_le_card_of_injective (Set.inclusion (orb_sub h x)) (Set.inclusion_injective _)

theorem len_eq {K : Subgroup G} {x y : X} (h : y ∈ orbit K x) :
    len K y = len K x := by
  unfold len
  rw [orbit_eq_iff.mpr h]

def cap (T : ℕ) (K : Subgroup G) (x : X) : ℝ := min 1 ((T : ℝ) / len K x)

def pot (X : Type) [Fintype X] [MulAction G X] (T : ℕ) (K : Subgroup G) : ℝ :=
  ∑ x : X, cap T K x

theorem cap_le {J K : Subgroup G} (h : J ≤ K) (T : ℕ) (x : X) :
    cap T K x ≤ cap T J x := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast len_pos J x)
    (by exact_mod_cast len_mono h x)

theorem pot_le {J K : Subgroup G} (h : J ≤ K) (T : ℕ) :
    pot X T K ≤ pot X T J :=
  Finset.sum_le_sum fun x _ => cap_le h T x

theorem pot_nonneg (K : Subgroup G) (T : ℕ) : 0 ≤ pot X T K := by
  apply Finset.sum_nonneg
  intro i _
  unfold cap
  positivity

theorem pot_card (K : Subgroup G) (T : ℕ) : pot X T K ≤ (Fintype.card X : ℝ) := by
  simpa [pot] using (Finset.sum_le_sum (s := Finset.univ) (f := cap T K)
    (g := fun _ : X => (1 : ℝ)) (fun _ _ => min_le_left _ _))

theorem pot_gain {J K : Subgroup G} (h : J ≤ K) {T : ℕ} {x : X}
    (ht : T ≤ len J x) (hd : 2 * len J x ≤ len K x) :
    (T : ℝ) / 2 ≤ pot X T J - pot X T K := by
  classical
  let s := (orbit J x).toFinset
  have hs : s.card = len J x := by
    simp [s, len, Nat.card_eq_fintype_card]
  have hJ : (0 : ℝ) < len J x := by exact_mod_cast len_pos J x
  have hD : 2 * (len J x : ℝ) ≤ len K x := by exact_mod_cast hd
  have hT : (T : ℝ) ≤ len J x := by exact_mod_cast ht
  have hsmall : cap T K x ≤ (T : ℝ) / (2 * len J x) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hD)
  have hbig : cap T J x = (T : ℝ) / len J x :=
    min_eq_right ((div_le_iff₀ hJ).mpr (by simpa))
  unfold pot
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _i ∈ s, ((T : ℝ) / len J x - (T : ℝ) / (2 * len J x)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hs]
      field_simp
      ring
    _ ≤ ∑ y ∈ s, (cap T J y - cap T K y) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy' : y ∈ orbit J x := Set.mem_toFinset.mp hy
      have eq1 : cap T J y = cap T J x := by unfold cap; rw [len_eq hy']
      have eq2 : cap T K y = cap T K x := by unfold cap; rw [len_eq (orb_sub h x hy')]
      rw [eq1, eq2, hbig]
      exact sub_le_sub_left hsmall _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => sub_nonneg.mpr (cap_le h T y))

def cut (K : Subgroup G) (x : X) : Subgroup G := K ⊓ stabilizer G x

theorem card_cut (K : Subgroup G) (x : X) : len K x * Nat.card (cut K x) = Nat.card K := by
  have e : (stabilizer K x).map K.subtype = cut K x := by
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, hg⟩
    · rintro ⟨ha,hx⟩
      exact ⟨⟨a,ha⟩, hx, rfl⟩
  rw [← e, Subgroup.card_map_of_injective K.subtype_injective]
  unfold len
  rw [Nat.card_congr (orbitEquivQuotientStabilizer K x), ← Subgroup.index_eq_card]
  exact Subgroup.index_mul_card _

theorem len_double {J K : Subgroup G} {x : X} (h : J < K) (hc : cut K x ≤ J) :
    2 * len J x ≤ len K x := by
  have e : cut J x = cut K x := le_antisymm (inf_le_inf h.le le_rfl) (le_inf hc inf_le_right)
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := cut K x))
  rw [mul_assoc, card_cut K, ← e, card_cut J]
  obtain ⟨j,hj⟩ := Subgroup.card_dvd_of_le h.le
  have hlt : Nat.card J < Nat.card K := by
    change Nat.card (J : Set G) < Nat.card (K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard h
  rw [hj] at hlt ⊢
  have : 2 ≤ j := by
    by_contra! hbad
    exact (not_le_of_gt hlt) (by simpa using Nat.mul_le_mul_left (Nat.card J) (show j ≤ 1 by omega))
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ this

end OMA.Lane
end

/- Reading the stabilizer chain in the order given by a list of points -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def finish (K : Subgroup G) : List X → Subgroup G
  | [] => K
  | x :: xs => finish (cut K x) xs

def score (w : Subgroup G → X → ℕ) (K : Subgroup G) : List X → ℕ
  | [] => 0
  | x :: xs => w K x + score w (cut K x) xs

theorem finish_cat (K : Subgroup G) (a b : List X) :
    finish K (a ++ b) = finish (finish K a) b := by
  induction a generalizing K with
  | nil => rfl
  | cons x xs ih => exact ih (cut K x)

theorem score_cat (w : Subgroup G → X → ℕ) (K : Subgroup G) (a b : List X) :
    score w K (a ++ b) = score w K a + score w (finish K a) b := by
  induction a generalizing K with
  | nil => simp [score, finish]
  | cons x xs ih => simp only [List.cons_append, score, finish, ih, add_assoc]

theorem score_le_length {w : Subgroup G → X → ℕ} (hw : ∀ K x, w K x ≤ 1)
    (K : Subgroup G) (l : List X) : score w K l ≤ l.length := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, List.length_cons, add_comm]
    exact Nat.add_le_add (ih _) (hw _ _)

theorem mem_finish {l : List X} {K : Subgroup G} {g : G} :
    g ∈ finish K l ↔ g ∈ K ∧ ∀ x ∈ l, g • x = x := by
  induction l generalizing K with
  | nil => simp [finish]
  | cons x xs ih =>
    simp only [finish, ih, cut, Subgroup.mem_inf, mem_stabilizer_iff, List.forall_mem_cons,
      and_assoc]

theorem finish_le (K : Subgroup G) (l : List X) : finish K l ≤ K :=
  fun _ h => (mem_finish.mp h).1

theorem finish_le_cut {K : Subgroup G} {l : List X} {x : X} (h : x ∈ l) :
    finish K l ≤ cut K x := fun _ hg =>
  ⟨(mem_finish.mp hg).1, (mem_finish.mp hg).2 x h⟩

def base (A K : Subgroup G) (x : X) : Subgroup G :=
  K ⊓ (A ⊔ cut K x)

theorem base_cut (A K : Subgroup G) (x : X) : cut K x ≤ base A K x :=
  le_inf inf_le_left le_sup_right

def mark (A K : Subgroup G) (x : X) : ℕ :=
  if 2 * len (base A K x) x ≤ len K x then 1 else 0

def above (t : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if t ≤ len K x then 1 else 0

def hit (A : Subgroup G) (t : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if len (base A K x) x < t ∧ t ≤ len K x then 1 else 0

theorem mark_le (A K : Subgroup G) (x : X) : mark A K x ≤ 1 := by unfold mark; split <;> omega
theorem above_le (t : ℕ) (K : Subgroup G) (x : X) : above t K x ≤ 1 := by
  unfold above; split <;> omega

def carries (g : G) (J K : Subgroup G) : Prop := ∀ u ∈ J, g * u * g⁻¹ ∈ K

theorem carries_mono {g : G} {J K H : Subgroup G} (h : carries g J K) (hl : H ≤ J) :
    carries g H K := fun u hu => h u (hl hu)

theorem carries_cut {g : G} {J K : Subgroup G} (h : carries g J K) (x : X) :
    carries g (cut J x) (cut K (g • x)) := by
  rintro u ⟨hu,hx⟩
  refine ⟨h _ hu, mem_stabilizer_iff.mpr ?_⟩
  rw [mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hx]

theorem carries_len {g : G} {J K : Subgroup G} (h : carries g J K) (x : X) :
    len J x ≤ len K (g • x) := by
  have hs (y : orbit J x) : g • (y : X) ∈ orbit K (g • x) := by
    obtain ⟨y, ⟨u,rfl⟩⟩ := y
    refine ⟨⟨g * (u : G) * g⁻¹, h _ u.2⟩, ?_⟩
    change (g * (u : G) * g⁻¹) • (g • x) = g • ((u : G) • x)
    rw [mul_smul, inv_smul_smul, mul_smul]
  apply Nat.card_le_card_of_injective (fun y => (⟨_, hs y⟩ : orbit K (g • x)))
  intro u v e
  exact Subtype.ext (MulAction.injective g (congrArg Subtype.val e))

theorem carries_base {g : G} {J K A : Subgroup G} (hg : g ∈ A) {x : X}
    (h : carries g J K) (hl : J ≤ cut K (g • x)) :
    carries g J (base A K (g • x)) := by
  intro u hu
  exact ⟨h u hu, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hg)
    (Subgroup.mem_sup_right (hl hu))) (Subgroup.inv_mem _ (Subgroup.mem_sup_left hg))⟩

def shift (g : G) (l : List X) : List X := l.map (fun x => g • x)

theorem score_compare {g : G} {J K A : Subgroup G} (hg : g ∈ A) (h : carries g J K)
    (l : List X) (hl : J ≤ finish K (shift g l)) (t : ℕ) :
    score (above t) J l + score (hit A t) K (shift g l) ≤ score (above t) K (shift g l) := by
  induction l generalizing J K with
  | nil => simp [score, shift]
  | cons x xs ih =>
    change J ≤ finish (cut K (g • x)) (shift g xs) at hl
    have hstep := ih (carries_cut h x) (le_trans inf_le_left hl)
    have hlen := carries_len (carries_base hg h (hl.trans (finish_le _ _))) x
    have hbig : len (base A K (g • x)) (g • x) ≤ len K (g • x) := len_mono inf_le_left _
    change above t J x + score (above t) (cut J x) xs +
       (hit A t K (g • x) + score (hit A t) (cut K (g • x)) (shift g xs)) ≤
       above t K (g • x) + score (above t) (cut K (g • x)) (shift g xs)
    unfold above hit at *
    split_ifs <;> omega

theorem score_hit_le (A K : Subgroup G) (t : ℕ) (l : List X) :
    score (hit A t) K l ≤ score (above t) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, score]
    exact Nat.add_le_add (by unfold hit above; split_ifs <;> omega) (ih _)

end OMA.Lane
end

/- Extending a subgroup by elements of nested Sylow subgroups -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def sourceSet (Y : Set G) (K : Subgroup G) : Prop :=
  ∀ J : Subgroup G, J < K → ∃ g ∈ Y, g ∈ K ∧ g ∉ J

def pays (Y : Set G) (B K : Subgroup G) (b : ℝ) : Prop :=
  ∃ S : Finset G, (S : Set G) ⊆ Y ∧ (S.card : ℝ) ≤ b ∧
    K ≤ B ⊔ Subgroup.closure (S : Set G)

theorem pays_mono {Y Z : Set G} {B K : Subgroup G} {b c : ℝ}
    (h : pays Y B K b) (hY : Y ⊆ Z) (hb : b ≤ c) :
    pays Z B K c := by
  obtain ⟨S,hS,hs,hk⟩ := h
  exact ⟨S,hS.trans hY,hs.trans hb,hk⟩

theorem pays_triv (Y : Set G) {B K : Subgroup G} {b : ℝ} (h : K ≤ B) (hb : 0 ≤ b) :
    pays Y B K b :=
  ⟨∅, by simp, by simpa using hb, h.trans le_sup_left⟩

theorem pays_step {Y : Set G} {B K J A : Subgroup G} {b c : ℝ}
    (h1 : pays Y B K b) (h2 : pays Y A J c) (h : B ≤ A ⊔ J) :
    pays Y A K (b+c) := by
  classical
  obtain ⟨S,hS,hs,hk⟩ := h1
  obtain ⟨T,hT,ht,hj⟩ := h2
  refine ⟨S ∪ T, by simpa only [Finset.coe_union] using Set.union_subset hS hT, ?_, ?_⟩
  · exact le_trans (show ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) by
      exact_mod_cast Finset.card_union_le _ _) (add_le_add hs ht)
  · rw [Finset.coe_union, Subgroup.closure_union]
    refine hk.trans (sup_le (h.trans (sup_le le_sup_left (hj.trans ?_))) ?_)
    · exact sup_le_sup le_rfl le_sup_right
    · exact le_sup_left.trans le_sup_right

theorem pay_extend {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K) (x : X) (T : ℕ) (hT : 0 < T) :
    ∀ B : Subgroup G, cut K x ≤ B → B ≤ K →
      pays Y B K (((T - len B x : ℕ) : ℝ) +
        (2 / (T : ℝ)) * (pot X T B - pot X T K)) := by
  classical
  intro B
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    intro hC hB
    rcases hB.eq_or_lt with he | hlt
    · subst B
      exact pays_triv _ le_rfl (by simp)
    obtain ⟨g,hg,hgK,hgB⟩ := hY B hlt
    let J := B ⊔ Subgroup.closure {g}
    have hBJ : B < J := lt_of_le_of_ne le_sup_left (by
      intro he
      exact hgB (he.symm ▸ (Subgroup.mem_sup_right
        (Subgroup.subset_closure (Set.mem_singleton g)) : g ∈ J)))
    have hJK : J ≤ K := sup_le hB ((Subgroup.closure_le K).mpr (Set.singleton_subset_iff.mpr hgK))
    have hd : 2 * len B x ≤ len J x :=
      len_double hBJ (le_trans (inf_le_inf hJK le_rfl : cut J x ≤ cut K x) hC)
    have step := ih J hBJ (hC.trans hBJ.le) hJK
    have one : pays Y B J 1 :=
      ⟨{g}, by simpa using hg, by simp, by simp [J]⟩
    apply pays_mono (pays_step step one (show J ≤ B ⊔ J from le_sup_right)) (Set.Subset.refl _)
    by_cases ht : T ≤ len B x
    · have ht' : 0 < (T : ℝ) := by exact_mod_cast hT
      have hgain := pot_gain hBJ.le ht hd
      have hgain' : 1 ≤ 2 / (T : ℝ) * (pot X T B - pot X T J) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht']
        linarith
      rw [Nat.sub_eq_zero_of_le ht, Nat.sub_eq_zero_of_le (by omega : T ≤ len J x)]
      push_cast
      linarith
    · have hpos := len_pos B x
      have hstep : ((T - len J x : ℕ) : ℝ) + 1 ≤ ((T - len B x : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T - len J x + 1 ≤ T - len B x)
      have hgain := mul_le_mul_of_nonneg_left (pot_le (X := X) hBJ.le T)
        (show (0 : ℝ) ≤ 2 / T by positivity)
      linarith

theorem pay_row {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K)
    (A : Subgroup G) (x : X) {T : ℕ} (hT : 0 < T) :
    pays Y (A ⊔ cut K x) K ((T : ℝ) * mark A K x +
      (2 / (T : ℝ)) * (pot X T (cut K x) - pot X T K)) := by
  have hm := pot_le (X := X) (show cut K x ≤ K from inf_le_left) T
  rcases (show base A K x ≤ K from inf_le_left).eq_or_lt with he|hlt
  · exact pays_triv _ (he.symm.le.trans inf_le_right) (by
      have := sub_nonneg.mpr hm
      positivity)
  have hmark : mark A K x = 1 := if_pos (len_double hlt (base_cut _ _ _))
  have hp := pay_extend hY x T hT _ (base_cut A K x) inf_le_left
  obtain ⟨S,hS,hs,hk⟩ := hp
  refine ⟨S,hS,hs.trans ?_,hk.trans (sup_le_sup (show base A K x ≤ A ⊔ cut K x from inf_le_right) le_rfl)⟩
  rw [hmark, Nat.cast_one, mul_one]
  exact add_le_add (by exact_mod_cast Nat.sub_le _ _)
    (mul_le_mul_of_nonneg_left (sub_le_sub (pot_le (X := X) (base_cut A K x) T) le_rfl)
      (by positivity))

def menu (q : ℕ) (K : Subgroup G) (P : ∀ p : ℕ, Sylow p K) : Set G :=
  {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ ((P p) : Subgroup K).map K.subtype}

def smooth (q : ℕ) (K : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p ≤ q

theorem menu_source {q : ℕ} {K : Subgroup G} (hs : smooth q K) (P : ∀ p : ℕ, Sylow p K) :
    sourceSet (menu q K P) K := by
  intro J hJ
  by_contra h
  apply hJ.ne
  refine Subgroup.eq_of_le_of_card_ge hJ.le (Nat.le_of_dvd Nat.card_pos ?_)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
    have _ : Fact p.Prime := ⟨hp⟩
    have hq := hs p hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk)
    have hle : ((P p) : Subgroup K).map K.subtype ≤ J := by
      intro g hg
      by_contra hgj
      exact h ⟨g, ⟨p,hp,hq,hg⟩, Subgroup.map_subtype_le _ hg, hgj⟩
    exact (Sylow.pow_dvd_card_of_pow_dvd_card (P p) hpk).trans
      ((dvd_of_eq (Subgroup.card_map_of_injective K.subtype_injective).symm).trans
        (Subgroup.card_dvd_of_le hle))

theorem menu_lift {J K : Subgroup G} (hl : J ≤ K) (q : ℕ) (P : ∀ p : ℕ, Sylow p J) :
    ∃ Q : ∀ p : ℕ, Sylow p K, menu q J P ⊆ menu q K Q := by
  have h (p : ℕ) : ∃ R : Sylow p K,
      ((P p) : Subgroup J).map (Subgroup.inclusion hl) ≤ R :=
    ((P p).isPGroup'.map (Subgroup.inclusion hl)).exists_le_sylow
  choose Q hQ using h
  refine ⟨Q, ?_⟩
  rintro g ⟨p,hp,hq,x,hx,rfl⟩
  exact ⟨p,hp,hq,Subgroup.inclusion hl x,hQ _ ⟨x,hx,rfl⟩,rfl⟩

theorem pay_word {q T : ℕ} (hT : 0 < T) (A K : Subgroup G) (l : List X) (hs : smooth q K) :
    ∃ P : ∀ p : ℕ, Sylow p K, pays (menu q K P) (A ⊔ finish K l) K
      ((T : ℝ) * score (mark A) K l + (2 / (T : ℝ)) * (pot X T (finish K l) - pot X T K)) := by
  induction l generalizing K with
  | nil =>
    refine ⟨fun _ => default, pays_triv _ le_sup_right ?_⟩
    simp [score, finish]
  | cons x xs ih =>
    have hle : cut K x ≤ K := inf_le_left
    obtain ⟨P, hpay⟩ := ih (cut K x) (fun p hp hd =>
      hs _ hp (hd.trans (Subgroup.card_dvd_of_le hle)))
    obtain ⟨Q,hQ⟩ := menu_lift hle q P
    have hrow := pay_row (menu_source hs Q) A x hT
    have hpay' := pays_mono hpay hQ le_rfl
    have H := pays_step hrow hpay' (sup_le_sup (le_sup_left : A ≤ A ⊔ finish (cut K x) xs) le_rfl)
    refine ⟨Q, pays_mono H (Set.Subset.refl _) ?_⟩
    rw [score, finish, Nat.cast_add]
    exact le_of_eq (by ring)

end OMA.Lane
end

/- Recursive orders on transitive p-group orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def pack (b : ℕ → List X) : ℕ → List X
  | 0 => []
  | i+1 => pack b i ++ b i

theorem mem_pack {b : ℕ → List X} {n : ℕ} {x : X} :
    x ∈ pack b n ↔ ∃ i < n, x ∈ b i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.mem_append, ih]
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]

theorem len_pack (b : ℕ → List X) (n m : ℕ) (h : ∀ i < n, (b i).length = m) :
    (pack b n).length = n * m := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.length_append, h n (by omega), ih (fun i hi => h i (by omega)), Nat.succ_mul]

theorem score_pack (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X) (n : ℕ) :
    score w K (pack b n) = ∑ i ∈ range n, score w (finish K (pack b i)) (b i) := by
  induction n with
  | zero => simp [pack,score]
  | succ n ih => rw [pack, score_cat, ih, Finset.sum_range_succ]

theorem cast_score_pack (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X) (n : ℕ) :
    (score w K (pack b n) : ℝ) = ∑ i ∈ range n, (score w (finish K (pack b i)) (b i) : ℝ) := by
  rw [score_pack, Nat.cast_sum]

def homogeneous (K : Subgroup G) (l : List X) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, len K x = len K y

def links (A K : Subgroup G) (b : ℕ → List X) (p : ℕ) : Prop :=
  ∀ i, i+1 < p → ∃ g ∈ A, shift g (b (i+1)) = b i ∧
    carries g (finish K (pack b (i+1))) (finish K (pack b i))

inductive Grid (A : Subgroup G) (p : ℕ) : ℕ → Subgroup G → List X → Prop
  | leaf (K : Subgroup G) (x : X) : Grid A p 0 K [x]
  | node {k : ℕ} {K : Subgroup G} (b : ℕ → List X)
      (sub : ∀ i, i < p → Grid A p k (finish K (pack b i)) (b i))
      (hom : homogeneous K (pack b p)) (link : links A K b p) : Grid A p (k+1) K (pack b p)

theorem Grid.size {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l) :
    l.length = p ^ k := by
  induction h with
  | leaf => simp
  | @node k K b hs hh ht ih =>
    rw [len_pack b p (p^k) ih, pow_succ']

theorem Grid.flat {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l) :
    homogeneous K l := by
  cases h with
  | leaf => simp [homogeneous]
  | node _ _ hh _ => exact hh

theorem links_score {A K : Subgroup G} {b : ℕ → List X} {p : ℕ}
    (h : links A K b p) (t : ℕ) (i : ℕ) (hi : i+1 < p) :
    score (above t) (finish K (pack b (i+1))) (b (i+1)) +
      score (hit A t) (finish K (pack b i)) (b i) ≤
      score (above t) (finish K (pack b i)) (b i) := by
  obtain ⟨g,hg,he,hc⟩ := h i hi
  have hnext : finish K (pack b (i+1)) ≤ finish (finish K (pack b i)) (shift g (b (i+1))) := by
    rw [he, pack, finish_cat]
  simpa only [he] using score_compare hg hc (b (i+1)) hnext t

theorem grid_one_layer {A K : Subgroup G} {p k : ℕ} {l : List X}
    (h : Grid A p (k+1) K l) (hp : 0 < p) (t : ℕ) :
    score (hit A t) K l ≤ p^k := by
  cases h with
  | node b hs hh ht =>
    let a (i : ℕ) := score (above t) (finish K (pack b i)) (b i)
    let u (i : ℕ) := score (hit A t) (finish K (pack b i)) (b i)
    have hh' : ∀ j < p, a j + ∑ i ∈ range j, u i ≤ a 0 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hl : a (j+1) + u j ≤ a j := links_score ht t j hj
        rw [Finset.sum_range_succ]
        specialize ih (by omega)
        omega
    have hu : ∀ j, u j ≤ a j := fun _ => score_hit_le _ _ _ _
    have ha : a 0 ≤ p^k := (score_le_length (above_le t) _ _).trans (hs 0 hp).size.le
    rw [score_pack]
    change ∑ i ∈ range p, u i ≤ _
    have e : ∑ i ∈ range p, u i = ∑ i ∈ range (p-1), u i + u (p-1) := by
      simpa only [Nat.sub_add_cancel hp] using (Finset.sum_range_succ u (p-1))
    rw [e]
    specialize hh' (p-1) (by omega)
    specialize hu (p-1)
    omega

end OMA.Lane
end

/- An estimate for rows whose orbit length belongs to a prescribed range -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem drop_bound {p : ℕ} (hp : 2 ≤ p) {u v : ℕ → ℝ} {U V e r : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hr : 0 ≤ r)
    (hu : ∑ i ∈ range p, u i = (p : ℝ) * U)
    (hv : ∑ i ∈ range p, v i = (p : ℝ) * V)
    (hprev : ∀ i < p, u i + e * v i ^ 2 ≤ 2 * e + r)
    (h0 : v 0 ^ 2 ≤ 1) (h01 : v 1 + u 0 ≤ v 0) :
    U + e * V ^ 2 ≤ 2 * e + (r - e^3 / (16 * p)) := by
  classical
  let gap (i : ℕ) : ℝ := (2 * e + r) - (u i + e * (2 * V * v i - V ^ 2))
  have hgap (i : ℕ) (hi : i < p) : e * (v i - V) ^ 2 ≤ gap i := by
    unfold gap
    linarith [hprev i hi]
  have hstrong : ∃ i < p, e^3 / 16 ≤ gap i := by
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    by_cases hc : u 0 ≤ e / 2
    · refine ⟨0, hp0, ?_⟩
      have hh := mul_le_mul_of_nonneg_left h0 he.le
      have he2 : e ^ 2 ≤ 1 := by nlinarith
      have he3 := mul_le_mul_of_nonneg_left he2 he.le
      have hsq := mul_nonneg he.le (sq_nonneg (v 0 - V))
      unfold gap
      linarith
    · by_cases h : e/4 ≤ v 0 - V
      · refine ⟨0,hp0,le_trans ?_ (hgap 0 hp0)⟩
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity : 0 ≤ e/4) h 2) he.le
        linarith
      · refine ⟨1,hp1,le_trans ?_ (hgap 1 hp1)⟩
        have hh : e/4 ≤ V - v 1 := by linarith
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ e/4) hh 2) he.le
        linarith
  obtain ⟨j,hj,hg⟩ := hstrong
  have hsum := hg.trans (Finset.single_le_sum (f := gap)
    (fun i hi => (mul_nonneg he.le (sq_nonneg _)).trans (hgap i (mem_range.mp hi))) (mem_range.mpr hj))
  unfold gap at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hv, Finset.sum_const,
     Finset.card_range, nsmul_eq_mul,nsmul_eq_mul] at hsum
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  apply le_of_mul_le_mul_left _ hp'
  rw [mul_add (p : ℝ) (2*e), mul_sub (p : ℝ) r, ← mul_div_assoc]
  have heq : (p : ℝ) * e^3 / (16 * p) = e^3 / 16 := by field_simp
  rw [heq]
  linarith

def freq (w : Subgroup G → X → ℕ) (K : Subgroup G) (l : List X) : ℝ :=
  (score w K l : ℝ) / l.length

theorem freq_pack {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X)
    (hb : ∀ i < p, (b i).length = d) :
    ∑ i ∈ range p, freq w (finish K (pack b i)) (b i) = (p : ℝ) * freq w K (pack b p) := by
  unfold freq
  calc
    _ = ∑ i ∈ range p, (score w (finish K (pack b i)) (b i) : ℝ) / d := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hb i (mem_range.mp hi)]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← cast_score_pack, len_pack b p d hb, Nat.cast_mul]
      field_simp

theorem freq_above (t : ℕ) (K : Subgroup G) (l : List X) : freq (above t) K l ^ 2 ≤ 1 := by
  have h0 : 0 ≤ freq (above t) K l := by unfold freq; positivity
  have h1 : freq (above t) K l ≤ 1 := by
    unfold freq
    exact div_le_one_of_le₀ (by exact_mod_cast score_le_length (above_le t) K l) (by positivity)
  nlinarith

def stepSize (e : ℝ) (p : ℕ) : ℝ := e ^ 3 / (16 * p)

theorem grid_estimate {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l)
    (hp : 2 ≤ p) (t : ℕ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    freq (hit A t) K l + e * freq (above t) K l ^ 2 ≤
      2 * e + max 0 (1 - k * stepSize e p) := by
  induction h with
  | leaf K x =>
    have h1 : freq (hit A t) K [x] ≤ 1 := by
      simp only [freq, score, List.length_cons, List.length_nil, Nat.cast_one,
        add_zero, zero_add, div_one]
      unfold hit
      split <;> norm_num
    have h2 := mul_le_mul_of_nonneg_left (freq_above t K [x]) he.le
    simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    linarith
  | @node k K b hs _ ht ih =>
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    have hl (i : ℕ) (hi : i < p) := (hs i hi).size
    have h01 := links_score ht t 0 hp1
    have hcomp : freq (above t) (finish K (pack b 1)) (b 1) +
        freq (hit A t) (finish K (pack b 0)) (b 0) ≤ freq (above t) (finish K (pack b 0)) (b 0) := by
      unfold freq
      rw [hl 1 hp1, hl 0 hp0, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h01) (by positivity)
    have hu := freq_pack hp0 (pow_pos hp0 k) (hit A t) K b hl
    have hv := freq_pack hp0 (pow_pos hp0 k) (above t) K b hl
    have hdrop := drop_bound hp he he1 (le_max_left 0 (1 - k * stepSize e p)) hu hv ih
      (freq_above t _ _) hcomp
    apply hdrop.trans
    apply add_le_add_right
    change max 0 _ - stepSize e p ≤ _
    have hd : 0 ≤ stepSize e p := by unfold stepSize; positivity
    push_cast
    rcases max_choice (0 : ℝ) (1 - k * stepSize e p) with h|h
    · rw [h]
      exact (sub_nonpos.mpr hd).trans (le_max_left _ _)
    · rw [h]
      exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

theorem grid_thin {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
      ∀ {A K : Subgroup G} {l : List X}, Grid A p k K l →
      ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ d * l.length := by
  let e := min 1 (d/2)
  have he : 0 < e := by unfold e; positivity
  have hp' : 0 < p := by omega
  have hs : 0 < stepSize e p := by unfold stepSize; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / stepSize e p)
  refine ⟨n, ?_⟩
  intro k hk G X _ _ _ _ A K l h t
  have hm := grid_estimate h hp t he (min_le_left _ _)
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
  have hk' := (div_lt_iff₀ hs).mp (hn.trans_le hnk)
  rw [max_eq_left (sub_nonpos.mpr hk'.le)] at hm
  have hle : freq (hit A t) K l ≤ d := by
    linarith [mul_nonneg he.le (sq_nonneg (freq (above t) K l)),
      (show e ≤ d/2 from min_le_right _ _)]
  have hl : (0 : ℝ) < l.length := by rw [h.size]; positivity
  exact (div_le_iff₀ hl).mp hle

end OMA.Lane
end

/- A second potential for bounding the cost of many strict extensions -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def wt (K : Subgroup G) (x : X) : ℝ := 1 / Real.sqrt (len K x)

def energy (X : Type) [Fintype X] [MulAction G X] (K : Subgroup G) : ℝ :=
  ∑ x : X, wt K x

theorem wt_le {J K : Subgroup G} (h : J ≤ K) (x : X) : wt K x ≤ wt J x :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast len_pos J x))
    (Real.sqrt_le_sqrt (by exact_mod_cast len_mono h x))

theorem energy_le {J K : Subgroup G} (h : J ≤ K) : energy X K ≤ energy X J :=
  Finset.sum_le_sum fun x _ => wt_le h x

theorem energy_nonneg (K : Subgroup G) : 0 ≤ energy X K := by
  apply Finset.sum_nonneg
  intro i _
  unfold wt
  positivity

theorem energy_card (K : Subgroup G) : energy X K ≤ (Fintype.card X : ℝ) := by
  have h (x : X) : wt K x ≤ 1 := by
    have hl : (1 : ℝ) ≤ (len K x : ℝ) := by
      exact_mod_cast (show 1 ≤ len K x from len_pos K x)
    have hr : 1 ≤ Real.sqrt (len K x) := by simpa using Real.sqrt_le_sqrt hl
    exact div_le_self zero_le_one hr
  simpa [energy] using (Finset.sum_le_sum (s := Finset.univ) (f := wt K)
    (g := fun _ : X => (1 : ℝ)) (fun x _ => h x))

theorem energy_gain {J K : Subgroup G} (h : J ≤ K) {x : X}
    (hd : 2 * len J x ≤ len K x) :
    Real.sqrt (len J x) / 4 ≤ energy X J - energy X K := by
  classical
  let s := (orbit J x).toFinset
  have hs : s.card = len J x := by
    simp [s, len, Nat.card_eq_fintype_card]
  have hJ : (0 : ℝ) < len J x := by exact_mod_cast len_pos J x
  have hK : (0 : ℝ) < len K x := by exact_mod_cast len_pos K x
  have hD : 2 * (len J x : ℝ) ≤ len K x := by exact_mod_cast hd
  have hsj := Real.sqrt_pos.mpr hJ
  have hsk := Real.sqrt_pos.mpr hK
  have hm : 4 * Real.sqrt (len J x) ≤ 3 * Real.sqrt (len K x) := by
    nlinarith [Real.sq_sqrt hJ.le, Real.sq_sqrt hK.le]
  have hsmall : wt K x ≤ 3 / (4 * Real.sqrt (len J x)) := by
    unfold wt
    exact (div_le_div_iff₀ hsk (by positivity)).mpr (by linarith)
  unfold energy
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _i ∈ s, (wt J x - 3 / (4 * Real.sqrt (len J x))) := by
      rw [Finset.sum_const, nsmul_eq_mul, hs]
      unfold wt
      field_simp
      nlinarith [Real.sq_sqrt hJ.le]
    _ ≤ ∑ y ∈ s, (wt J y - wt K y) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy' : y ∈ orbit J x := Set.mem_toFinset.mp hy
      have eq1 : wt J y = wt J x := by unfold wt; rw [len_eq hy']
      have eq2 : wt K y = wt K x := by unfold wt; rw [len_eq (orb_sub h x hy')]
      rw [eq1, eq2]
      exact sub_le_sub_left hsmall _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => sub_nonneg.mpr (wt_le h y))

def mass (K : Subgroup G) (l : List X) : ℝ :=
  l.length + (energy X (finish K l) - energy X K)

theorem mass_ge (K : Subgroup G) (l : List X) : (l.length : ℝ) ≤ mass K l :=
  le_add_of_nonneg_right (sub_nonneg.mpr (energy_le (finish_le _ _)))

theorem mass_nonneg (K : Subgroup G) (l : List X) : 0 ≤ mass K l :=
  (Nat.cast_nonneg _).trans (mass_ge _ _)

theorem mass_cat (K : Subgroup G) (a b : List X) :
    mass K (a ++ b) = mass K a + mass (finish K a) b := by
  simp only [mass, List.length_append, Nat.cast_add, finish_cat]
  ring

def small (A : Subgroup G) (q : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if len K x < 2^q then mark A K x else 0

theorem small_le (A K : Subgroup G) (q : ℕ) (l : List X) :
    score (small A q) K l ≤ score (mark A) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, score]
    exact Nat.add_le_add (by unfold small; split <;> omega) (ih _)

theorem small_succ (A K : Subgroup G) (q : ℕ) (l : List X) :
    score (small A (q+1)) K l ≤ score (small A q) K l + score (hit A (2^q)) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score,score,score]
    have h : small A (q+1) K x ≤ small A q K x + hit A (2^q) K x := by
      unfold small mark hit
      rw [pow_succ]
      split_ifs <;> omega
    specialize ih (cut K x)
    omega

theorem small_score {A K : Subgroup G} {l : List X} {c : ℝ}
    (hc : ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ c) (q : ℕ) :
    (score (small A q) K l : ℝ) ≤ (q : ℝ) * c := by
  induction q with
  | zero =>
    have hz : score (small A 0) K l = 0 := by
      clear hc
      induction l generalizing K with
      | nil => rfl
      | cons x xs ih =>
        rw [score, ih, small, pow_zero, if_neg (not_lt.mpr (len_pos K x)), add_zero]
    simp [hz]
  | succ q ih =>
    have h := Nat.cast_le (α := ℝ) |>.mpr (small_succ A K q l)
    rw [Nat.cast_add] at h
    rw [Nat.cast_succ]
    linarith [hc (2^q)]

end OMA.Lane
end

/- Separating small, intermediate and large orbit lengths -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem high_score {A K J : Subgroup G} {l : List X} {M : ℕ}
    (hl : J ≤ K) (hm : ∀ x ∈ l, len K x = M) (r : ℕ) :
    score (mark A) J l ≤ score (small A r) J l + score (hit A (M/2+1)) J l ∨
    Real.sqrt ((2:ℝ)^r) / 4 ≤ energy X (finish J l) - energy X K := by
  induction l generalizing J with
  | nil => exact Or.inl le_rfl
  | cons x xs ih =>
    have hx : len K x = M := hm x (by simp)
    have hlen := (len_mono hl x).trans hx.le
    by_cases hbad : 2^r ≤ len J x ∧ 2 * len J x ≤ M
    · right
      have hgain := energy_gain hl (x := x) (hbad.2.trans hx.ge)
      rw [finish]
      have hl' : finish (cut J x) xs ≤ J := (finish_le _ _).trans inf_le_left
      have ht : (2:ℝ)^r ≤ len J x := by exact_mod_cast hbad.1
      exact le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht) (by norm_num))
        (hgain.trans (sub_le_sub (energy_le hl') le_rfl))
    have hpt : mark A J x ≤ small A r J x + hit A (M/2+1) J x := by
      unfold small mark hit
      split_ifs <;> omega
    rcases ih (J := cut J x) (inf_le_left.trans hl) (fun y hy => hm y (by simp [hy])) with h|h
    · left
      rw [score,score,score]
      omega
    · exact Or.inr h

def band (A : Subgroup G) (q r : ℕ) (e : ℝ) (K : Subgroup G) (l : List X) : Prop :=
  (score (mark A) K l : ℝ) + score (small A q) K l ≤
    score (small A r) K l + e * mass K l

theorem band_cat {A K : Subgroup G} {q r : ℕ} {e : ℝ} {l m : List X}
    (h : band A q r e K l) (h' : band A q r e (finish K l) m) :
    band A q r e K (l ++ m) := by
  unfold band at *
  simp only [score_cat, Nat.cast_add, mass_cat, mul_add]
  linarith

theorem band_local {A K : Subgroup G} {q r : ℕ} {e c : ℝ} {l : List X}
    (hh : homogeneous K l) (hpos : 0 < l.length) (he : 0 ≤ e)
    (hc : ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ c)
    (hlow : ((q : ℝ) + 1) * c ≤ e * l.length)
    (hhi : (l.length : ℝ) ≤ e * (Real.sqrt ((2:ℝ)^r) / 4)) :
    band A q r e K l := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos hpos)
  let M := len K x
  have hm : ∀ y ∈ l, len K y = M := fun y hy => hh y hy x hx
  have hs := small_score hc q
  have hen := sub_nonneg.mpr (energy_le (X := X) (finish_le K l))
  unfold band mass
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans (hc 0)
  rcases high_score (A := A) le_rfl hm r with h|h
  · have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_add] at h'
    linarith [hc (M/2+1), mul_nonneg he hen]
  · have hx' := mul_le_mul_of_nonneg_left h he
    have hlen : (score (mark A) K l : ℝ) ≤ l.length := by
      exact_mod_cast score_le_length (mark_le A) K l
    linarith [Nat.cast_nonneg (α := ℝ) (score (small A r) K l)]

theorem band_grid {A K : Subgroup G} {p k n q r : ℕ} {e : ℝ} {l : List X}
    (h : Grid A p k K l) (hne : n ≤ k)
    (hb : ∀ (J : Subgroup G) (w : List X), Grid A p n J w → band A q r e J w) :
    band A q r e K l := by
  induction h with
  | leaf K x =>
    have he : n = 0 := by omega
    subst n
    exact hb _ _ (.leaf K x)
  | @node k K b hs hh ht ih =>
    rcases hne.eq_or_lt with heq|hlt
    · subst n
      exact hb _ _ (.node b hs hh ht)
    · suffices ∀ j ≤ p, band A q r e K (pack b j) from this p le_rfl
      intro j hj
      induction j with
      | zero => simp [pack, band, score, mass, finish]
      | succ j hi =>
        exact band_cat (hi (by omega)) (ih j (by omega) (by omega))

def Bounds (p n q r : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X}, Grid A p n K l → band A q r e K l

theorem exists_band {p : ℕ} (hp : 2 ≤ p) (q : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ n r : ℕ, Bounds p n q r e := by
  have hp' : 0 < p := by omega
  obtain ⟨n,hn⟩ := grid_thin hp (show 0 < e / ((q : ℝ) + 1) by positivity)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((4 * (p : ℝ)^n / e)^2)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n,r,?_⟩
  intro G X _ _ _ _ A K l h
  apply band_local h.flat (by rw [h.size]; positivity) he.le (hn n le_rfl h)
  · exact le_of_eq (by field_simp)
  · rw [h.size, Nat.cast_pow]
    have hh : 4 * (p : ℝ)^n / e ≤ Real.sqrt ((2:ℝ)^r) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hr.le
    linarith [(div_le_iff₀ he).mp hh]

def LayerCost (p n r j : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → n ≤ k →
      (j : ℝ) * score (mark A) K l ≤ score (small A r) K l + j * (e * mass K l)

theorem reach_layer {p : ℕ} (hp : 2 ≤ p) {e : ℝ} (he : 0 < e) (j : ℕ) :
    ∃ n r : ℕ, LayerCost p n r j e := by
  induction j with
  | zero =>
    refine ⟨0,0,?_⟩
    intro G X _ _ _ _ A K l k h hk
    simp
  | succ j ih =>
    obtain ⟨n,q,hq⟩ := ih
    obtain ⟨m,r,hr⟩ := exists_band hp q he
    refine ⟨max n m,r,?_⟩
    intro G X _ _ _ _ A K l k h hk
    have h₁ := hq h ((le_max_left _ _).trans hk)
    have h₂ := band_grid h ((le_max_right _ _).trans hk) (A := A) (q := q) (r := r)
      (e := e) (fun _ _ h' => hr h')
    unfold band at h₂
    rw [Nat.cast_succ]
    linarith

def Sparse (p n : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → n ≤ k →
      (score (mark A) K l : ℝ) ≤ e * mass K l

theorem sparse_fixed {p : ℕ} (hp : 2 ≤ p) {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, Sparse p n e := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2 / e)
  obtain ⟨n,r,hr⟩ := reach_layer hp (show 0 < e / 2 by positivity) j
  refine ⟨n,?_⟩
  intro G X _ _ _ _ A K l k h hk
  have h₁ := hr h hk
  have h₂ : (score (small A r) K l : ℝ) ≤ mass K l :=
    le_trans (by exact_mod_cast (small_le A K r l).trans (score_le_length (mark_le A) K l))
      (mass_ge K l)
  have h₃ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hj).le (mass_nonneg K l)
  have hj' : 0 < (j : ℝ) := lt_trans (by positivity) hj
  apply le_of_mul_le_mul_left _ hj'
  linarith

end OMA.Lane
end

/- A single orbit cutoff for every prime -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem square_log_aux (k : ℕ) : (k + 1)^2 ≤ 4 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _|_|k
    · decide
    · decide
    · calc
        _ ≤ 2 * (k + 1 + 1 + 1)^2 := by nlinarith [Nat.zero_le (k^2), Nat.zero_le k]
        _ ≤ 2 * (4 * 2 ^ (k+1+1)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ 2 (k+1+1)]; ring

theorem log_est {p : ℕ} (hp : 0 < p) :
    (Nat.log 2 p : ℝ) + 1 ≤ 2 * Real.sqrt p := by
  have h := (square_log_aux (Nat.log 2 p)).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hp.ne'))
  have h' : ((Nat.log 2 p : ℝ) + 1)^2 ≤ 4 * p := by exact_mod_cast h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]

theorem sparse_big {e : ℝ} (he : 0 < e) (p : ℕ) (hp : 2 ≤ p)
    (hbig : 9 / e ≤ Real.sqrt p) : Sparse p 1 e := by
  have hp' : 0 < p := by omega
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'
  let q := 4 * (Nat.log 2 p + 1)
  have hs : 1 ≤ Real.sqrt p := by
    have hh : (1:ℝ) ≤ p := by exact_mod_cast hp'
    simpa using Real.sqrt_le_sqrt hh
  have hmul : 9 ≤ Real.sqrt p * e := (div_le_iff₀ he).mp hbig
  have hsq := Real.sq_sqrt hp0.le
  have h9 : 9 * Real.sqrt p ≤ e * p := by
    have := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (p : ℝ))
    linarith [congrArg (fun z : ℝ => e * z) hsq]
  have hlo : ((q : ℝ) + 1) * 1 ≤ e * p := by
    unfold q
    push_cast
    linarith [log_est hp']
  have hhi : (p : ℝ) ≤ e * (Real.sqrt ((2:ℝ)^q) / 4) := by
    have e4 : (4 : ℝ) ≤ e * p := by linarith
    have h2 : (p : ℝ)^2 ≤ Real.sqrt ((2:ℝ)^q) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      have hp2 : (p : ℝ) ≤ 2 ^ (Nat.log 2 p + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
      unfold q
      rw [Nat.mul_comm 4, pow_mul, ← pow_mul]
      exact pow_le_pow_left₀ hp0.le hp2 4
    linarith [mul_le_mul_of_nonneg_left h2 he.le, mul_le_mul_of_nonneg_right e4 hp0.le]
  intro G X _ _ _ _ A K l k h hk
  have hb : band A q q e K l := by
    apply band_grid h hk
    intro J w hw
    have hl : w.length = p := by simpa using hw.size
    refine band_local hw.flat (by omega) he.le (c := 1) (fun t => ?_) (by rw [hl]; exact hlo)
      (by rw [hl]; exact hhi)
    exact_mod_cast (show score (hit A t) J w ≤ 1 by simpa using grid_one_layer hw hp' t)
  unfold band at hb
  linarith

theorem uniform_grid {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (p : ℕ), 2 ≤ p →
      ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
      ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → C ≤ l.length →
      (score (mark A) K l : ℝ) ≤ e * mass K l := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((9/e)^2)
  have all (p : ℕ) : ∃ n, 2 ≤ p → Sparse p n e := by
    by_cases hp : 2 ≤ p
    · obtain ⟨n, hn⟩ := sparse_fixed hp he
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose n hn using all
  let C := max 2 ((range P).sup fun p => p ^ n p)
  refine ⟨C,le_max_left _ _,?_⟩
  intro p hp G X _ _ _ _ A K l k h hlen
  by_cases hl : p < P
  · have hh : p ^ n p ≤ p ^ k := by
      rw [← h.size]
      exact le_trans (Finset.le_sup (f := fun p => p ^ n p) (mem_range.mpr hl))
        ((le_max_right _ _).trans hlen)
    exact hn p hp h ((pow_le_pow_iff_right₀ (by omega : 1 < p)).mp hh)
  · have hk : 1 ≤ k := by
      have he' : 2 ≤ p ^ k := (le_max_left _ _).trans (hlen.trans h.size.le)
      by_contra! h0
      rw [show k = 0 by omega, pow_zero] at he'
      omega
    have hbig : 9 / e ≤ Real.sqrt p := (Real.le_sqrt (by positivity) (by positivity)).mpr
      (hP.le.trans (by exact_mod_cast le_of_not_gt hl))
    exact sparse_big he p hp hbig h hk

end OMA.Lane
end

/- Splitting a transitive p-group action along an index p subgroup -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem cover_prime_index {p : ℕ} [hp : Fact p.Prime] (R : Subgroup G)
    [R.Normal] (hi : R.index = p) :
    ∃ g : G, ∀ u : G, ∃ i < p, (g ^ i)⁻¹ * u ∈ R := by
  classical
  have hc : Nat.card (G ⧸ R) = p := by rw [← R.index_eq_card,hi]
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ R) p (by rw [hc])
  let f (i : Fin p) := v ^ (i : ℕ)
  have hf : Function.Injective f := by
    intro i j he
    have hi' : (i : ℕ) ∈ Set.Iio (orderOf v) := by rw [hv]; exact i.isLt
    have hj' : (j : ℕ) ∈ Set.Iio (orderOf v) := by rw [hv]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi' hj' he)
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [Nat.card_fin, hc]⟩).2
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective R v
  refine ⟨g,fun u => ?_⟩
  obtain ⟨i,h⟩ := hs (QuotientGroup.mk' R u)
  refine ⟨i,i.isLt,?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' R _ = 1
  rw [map_mul,map_inv,map_pow, show (QuotientGroup.mk' R g) ^ i.val = _ from h, inv_mul_cancel]

theorem split_orbit {p k : ℕ} [hp : Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P)
    (x : X) (ho : len P x = p ^ (k+1)) :
    ∃ (Q : Subgroup G) (g : G), Q ≤ P ∧ IsPGroup p Q ∧ len Q x = p ^ k ∧
      (∀ u ∈ P, carries u Q Q) ∧ g ∈ P ∧
      ∀ y ∈ orbit P x, ∃ i < p, (g^i)⁻¹ • y ∈ orbit Q x := by
  classical
  let H := stabilizer P x
  obtain ⟨d,hd⟩ := (hP.to_subgroup H).exists_card_eq
  have hix : H.index = p ^ (k+1) := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer P x)]
    exact ho
  have hcard : Nat.card P = p ^ (k+d+1) := by
    rw [← H.index_mul_card, hix, hd, ← pow_add, show k+1+d=k+d+1 by omega]
  have hdv : p^(k+d) ∣ Nat.card P := hcard ▸ pow_dvd_pow p (Nat.le_succ _)
  obtain ⟨R,hR,hHR⟩ := Sylow.exists_subgroup_card_pow_prime_le p hdv H hd (by omega)
  have hi : R.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R))
    rw [Subgroup.index_mul_card, hcard, hR, pow_succ']
  have hnorm : R.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hi,hcard,hp.out.pow_minFac (Nat.succ_ne_zero _)])
  obtain ⟨g,hg⟩ := cover_prime_index R hi
  let Q := R.map P.subtype
  have hqp : Q ≤ P := Subgroup.map_subtype_le _
  have he : cut Q x = cut P x := by
    refine le_antisymm (inf_le_inf hqp le_rfl) ?_
    rintro u ⟨hu,hux⟩
    exact ⟨⟨⟨u,hu⟩,hHR hux,rfl⟩,hux⟩
  have hq : len Q x = p ^ k := by
    have hpq : Nat.card P = p * Nat.card Q := by
      rw [← R.index_mul_card, hi, show Nat.card Q = Nat.card R from
        Subgroup.card_map_of_injective P.subtype_injective]
    have hlen : p * len Q x = len P x := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := cut P x))
      rw [card_cut P, mul_assoc, ← he, card_cut Q, hpq]
    rw [ho, pow_succ'] at hlen
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos hlen
  refine ⟨Q,g,hqp,(hP.to_subgroup R).map P.subtype,hq,?_,g.2,?_⟩
  · intro u hu
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_, hnorm.conj_mem a ha (⟨u,hu⟩ : P), rfl⟩
  · rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi',hmem⟩ := hg a
    refine ⟨i,hi',⟨(P.subtype ((g^i)⁻¹ * a)), ⟨_,hmem,rfl⟩⟩,?_⟩
    change P.subtype ((g^i)⁻¹ * a) • x = ((g : G)^i)⁻¹ • ((a : G) • x)
    rw [map_mul,map_inv,map_pow,mul_smul]
    rfl

end OMA.Lane
end

/- Construction of the recursive orders and their transporters -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def guarded (P K : Subgroup G) (a : G) : Prop :=
  ∀ u ∈ P, carries (a * u * a⁻¹) K K

theorem carries_finish {g : G} {J K : Subgroup G} (h : carries g J K) {s t : List X}
    (hh : ∀ y ∈ t, g⁻¹ • y ∈ s) : carries g (finish J s) (finish K t) := by
  intro u hu
  apply mem_finish.mpr
  obtain ⟨hu',hi⟩ := mem_finish.mp hu
  refine ⟨h _ hu',fun y hy => ?_⟩
  rw [mul_smul,mul_smul,hi _ (hh y hy),smul_inv_smul]

theorem len_of_guarded {P K : Subgroup G} {a : G} (h : guarded P K a) (x : X)
    (u : G) (hu : u ∈ P) : len K ((a*u) • x) = len K (a • x) := by
  have h₁ := carries_len (h u hu) (a • x)
  have h₂ := carries_len (h u⁻¹ (P.inv_mem hu)) ((a*u) • x)
  rw [← mul_smul, show a * u * a⁻¹ * a = a * u by group] at h₁
  rw [← mul_smul, show a * u⁻¹ * a⁻¹ * (a*u) = a by group] at h₂
  exact le_antisymm h₂ h₁

theorem mem_shift {a : G} {y : X} {l : List X} :
    y ∈ shift a l ↔ a⁻¹ • y ∈ l := by
  unfold shift
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · exact fun h => ⟨_, h, smul_inv_smul _ _⟩

theorem mem_shift_orbit {a : G} {P : Subgroup G} {x : X} {l : List X}
    (hl : ∀ y, y ∈ l ↔ y ∈ orbit P x) (y : X) :
    y ∈ shift a l ↔ ∃ u ∈ P, (a * u) • x = y := by
  rw [mem_shift, hl]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.2, by rw [mul_smul]; exact (eq_inv_smul_iff.mp hu)⟩
  · rintro ⟨u,hu,rfl⟩
    rw [mul_smul,inv_smul_smul]
    exact ⟨⟨u,hu⟩,rfl⟩

theorem shift_pack (a : G) (b : ℕ → List X) (n : ℕ) :
    shift a (pack b n) = pack (fun i => shift a (b i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, ← ih]
    exact List.map_append

theorem shift_shift (a b : G) (l : List X) :
    shift a (shift b l) = shift (a*b) l := by
  simp [shift, List.map_map, Function.comp_def, mul_smul]

theorem links_powers {A P K : Subgroup G} (hPA : P ≤ A) {a g : G} (ha : a ∈ A)
    (hg : g ∈ P) (h : guarded P K a) (l : List X) (p : ℕ) :
    links A K (fun i => shift (a * g^i) l) p := by
  let v := a * g⁻¹ * a⁻¹
  have he (i : ℕ) : shift v (shift (a*g^(i+1)) l) = shift (a*g^i) l := by
    rw [shift_shift, pow_succ']
    congr 1
    unfold v
    group
  intro i _
  refine ⟨v,A.mul_mem (A.mul_mem ha (A.inv_mem (hPA hg))) (A.inv_mem ha),he i,?_⟩
  apply carries_finish (h g⁻¹ (P.inv_mem hg))
  intro y hy
  obtain ⟨j,hj,hmem⟩ := mem_pack.mp hy
  refine mem_pack.mpr ⟨j+1, by omega, ?_⟩
  rw [← he j, mem_shift] at hmem
  exact hmem

theorem inner_guard {P Q K : Subgroup G} {a g : G} (hg : g ∈ P)
    (h : guarded P K a) (hqp : Q ≤ P) (hn : ∀ v ∈ P, carries v Q Q)
    {l : List X} {x : X} (hl : ∀ y, y ∈ l ↔ y ∈ orbit Q x) (i : ℕ) :
    guarded Q (finish K (pack (fun j => shift (a * g^j) l) i)) (a*g^i) := by
  intro u hu
  let w := g^i * u * (g^i)⁻¹
  have hw : w ∈ Q := hn _ (P.pow_mem hg i) _ hu
  rw [show a * g^i * u * (a*g^i)⁻¹ = a * w * a⁻¹ by unfold w; group]
  apply carries_finish (h w (hqp hw))
  intro y hy
  obtain ⟨j,hj,hmem⟩ := mem_pack.mp hy
  refine mem_pack.mpr ⟨j,hj,?_⟩
  obtain ⟨v,hv,rfl⟩ := (mem_shift_orbit hl _).mp hmem
  let z := (g^j)⁻¹ * w⁻¹ * ((g^j)⁻¹)⁻¹
  have hz : z ∈ Q := hn _ (P.inv_mem (P.pow_mem hg j)) _ (Q.inv_mem hw)
  refine (mem_shift_orbit hl _).mpr ⟨z*v,Q.mul_mem hz hv,?_⟩
  rw [← mul_smul]
  congr 1
  unfold z
  group

theorem orbit_word {p : ℕ} [hp : Fact p.Prime] (A : Subgroup G) (x : X) (k : ℕ)
    (P : Subgroup G) (hP : IsPGroup p P) (hPA : P ≤ A) (ho : len P x = p ^ k) :
    ∃ l : List X, (∀ y, y ∈ l ↔ y ∈ orbit P x) ∧
      ∀ a ∈ A, ∀ K : Subgroup G, guarded P K a → Grid A p k K (shift a l) := by
  induction k generalizing P with
  | zero =>
    refine ⟨[x],?_,fun a _ K _ => .leaf K (a • x)⟩
    intro y
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact mem_orbit_self _
    · intro hy
      have hh : Nat.card (orbit P x) = 1 := by simpa [len] using ho
      haveI := (Nat.card_eq_one_iff_unique.mp hh).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨y,hy⟩ : orbit P x)
        ⟨x,mem_orbit_self _⟩)
  | succ k ih =>
    obtain ⟨Q,g,hqp,hQ,hq,hn,hg,hcover⟩ := split_orbit hP x ho
    obtain ⟨l,hl,hgrid⟩ := ih Q hQ (hqp.trans hPA) hq
    let b (i : ℕ) := shift (g^i) l
    have he (y : X) : y ∈ pack b p ↔ y ∈ orbit P x := by
      rw [mem_pack]
      constructor
      · rintro ⟨i,hi,hy⟩
        obtain ⟨u,hu,rfl⟩ := (mem_shift_orbit hl _).mp hy
        exact ⟨⟨_,P.mul_mem (P.pow_mem hg i) (hqp hu)⟩,rfl⟩
      · intro hy
        obtain ⟨i,hi,h⟩ := hcover y hy
        exact ⟨i,hi,mem_shift.mpr ((hl _).mpr h)⟩
    refine ⟨pack b p,he,?_⟩
    intro a ha K h
    have hhom : homogeneous K (shift a (pack b p)) := by
      intro y hy z hz
      obtain ⟨v,hv,rfl⟩ := (mem_shift_orbit he _).mp hy
      obtain ⟨w,hw,rfl⟩ := (mem_shift_orbit he _).mp hz
      rw [len_of_guarded h x v hv,len_of_guarded h x w hw]
    have heq : shift a (pack b p) = pack (fun i => shift (a*g^i) l) p := by
      rw [shift_pack]
      simp only [b,shift_shift]
    rw [heq] at hhom ⊢
    refine Grid.node _ (fun i _ => ?_) hhom (links_powers hPA ha hg h l p)
    exact hgrid _ (A.mul_mem ha (hPA (P.pow_mem hg i))) _ (inner_guard hg h hqp hn hl i)

end OMA.Lane
end

/- Averaging to find elements that enlarge short orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem code_count {U V : Type} [Finite U] [Finite V] (T : V → Type)
    [∀ v, Finite (T v)] (decode : ∀ v, T v → U) {c d : ℕ}
    (h : ∀ x : U, ∃ v t, decode v t = x)
    (hc : ∀ v, c * Nat.card (T v) ≤ d) :
    c * Nat.card U ≤ Nat.card V * d := by
  classical
  letI := Fintype.ofFinite V
  let f : (Σ v, T v) → U := fun z => decode z.1 z.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v,t,ht⟩ := h x
    exact ⟨⟨v,t⟩,ht⟩
  refine (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma, Finset.mul_sum]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := univ) (fun v _ => hc v)

theorem enumerate {U : Type} [Finite U] [Nonempty U] {n : ℕ} (h : Nat.card U ≤ n) :
    ∃ f : Fin n → U, Function.Surjective f := by
  classical
  haveI := Fintype.ofFinite U
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := U) (β := Fin n)
    (by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h)
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

theorem trapped_card (x : X) {C : ℕ} (h : 2*C ≤ Nat.card (orbit G x)) (f : Fin C → X) :
    2 * Nat.card {g : G // g • x ∈ Set.range f} ≤ Nat.card G := by
  classical
  let Z := {g : G // g • x ∈ Set.range f}
  let rep (i : Fin C) := Function.invFun (fun g : G => g • x) (f i)
  have hr (g : Z) : ∃ i, f i = g.val • x := g.2
  choose j hj using hr
  have hs (g : Z) : (rep (j g))⁻¹ * g.val ∈ stabilizer G x := by
    have hrep : rep (j g) • x = f (j g) :=
      Function.invFun_eq (f := fun u : G => u • x) ⟨g.val,(hj g).symm⟩
    rw [mem_stabilizer_iff, mul_smul, ← hj g, ← hrep, inv_smul_smul]
  let e (g : Z) : Fin C × stabilizer G x := (j g,⟨_,hs g⟩)
  have he : Function.Injective e := by
    intro a b eq
    have ej : j a = j b := congrArg Prod.fst eq
    have ee : (rep (j a))⁻¹ * a.val = (rep (j b))⁻¹ * b.val :=
      congrArg (fun z : Fin C × stabilizer G x => z.2.val) eq
    rw [ej] at ee
    exact Subtype.ext (mul_left_cancel ee)
  refine (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective e he)).trans ?_
  rw [Nat.card_prod, Nat.card_fin, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), ← Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem many_moves (C k : ℕ) (hk : (Fintype.card X)^(C+1) < 2^k) :
    ∃ u : Fin k → G, ∀ x : X, 2*C ≤ Nat.card (orbit G x) →
      ∀ f : Fin C → X, ∃ i, u i • x ∉ Set.range f := by
  classical
  let B := {x : X // 2*C ≤ Nat.card (orbit G x)}
  let V := B × (Fin C → X)
  let T (v : V) := Fin k → {g : G // g • v.1.val ∈ Set.range v.2}
  let dec (v : V) (w : T v) (i : Fin k) := (w i).val
  have hc (v : V) : 2^k * Nat.card (T v) ≤ Nat.card G ^ k := by
    unfold T
    rw [Nat.card_fun, Nat.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left (trapped_card _ v.1.2 v.2) _
  by_contra! hn
  have h (u : Fin k → G) : ∃ v w, dec v w = u := by
    obtain ⟨x,hx,f,hf⟩ := hn u
    exact ⟨(⟨x,hx⟩,f),fun i => ⟨u i,hf i⟩,rfl⟩
  have count := code_count T dec h hc
  rw [Nat.card_fun,Nat.card_fin] at count
  have hv : Nat.card V < 2^k := by
    unfold V
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
    apply lt_of_le_of_lt _ hk
    rw [pow_succ']
    have hb : Nat.card B ≤ Nat.card X :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := X)] at hb ⊢
    exact Nat.mul_le_mul_right _ hb
  exact (not_lt_of_ge count) (Nat.mul_lt_mul_of_pos_right hv (pow_pos Nat.card_pos k))

theorem grow {P : Subgroup G} (C k : ℕ) (hk : (Fintype.card X)^(C+1) < 2^k) :
    ∃ u : Fin k → G, (∀ i, u i ∈ P) ∧
      ∀ x : X, 2*C ≤ len P x → C ≤ len (Subgroup.closure (Set.range u)) x := by
  classical
  obtain ⟨u,hu⟩ := many_moves (G := P) C k hk
  let w (i : Fin k) := (u i : G)
  let L := Subgroup.closure (Set.range w)
  refine ⟨w,fun i => (u i).2,?_⟩
  intro x hx
  change C ≤ Nat.card (orbit L x)
  by_contra! hc
  let _ : Nonempty (orbit L x) := ⟨⟨x,mem_orbit_self _⟩⟩
  obtain ⟨f,hf⟩ := enumerate hc.le
  obtain ⟨i,hi⟩ := hu x hx (fun j => (f j : X))
  have hl : w i ∈ L := Subgroup.subset_closure ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hf ⟨w i • x, ⟨⟨w i,hl⟩,rfl⟩⟩
  exact hi ⟨j,congrArg Subtype.val hj⟩

end OMA.Lane
end

/- Choosing small generating sets inside Sylow subgroups -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem full_card (G : Type) [Group G] [Finite G] [MulAction G X] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), ← Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem sylow_orbit_dvd {p a : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (x : X)
    (h : p^a ∣ Nat.card (orbit G x)) : p^a ∣ len (P : Subgroup G) x := by
  let J : Subgroup G := P
  have hd : Nat.card (orbit G x) ∣ J.index * len J x := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := cut J x))
    rw [mul_assoc J.index, card_cut, Subgroup.index_mul_card]
    exact (Nat.mul_dvd_mul_left _ (Subgroup.card_dvd_of_le
      (show cut J x ≤ stabilizer G x from inf_le_right))).trans (dvd_of_eq (full_card G x))
  exact (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm.dvd_of_dvd_mul_left (h.trans hd)

theorem large_prime_power {m N : ℕ} (hm : N.factorial < m) :
    ∃ p a : ℕ, p.Prime ∧ p^a ∣ m ∧ N < p^a := by
  by_contra! h
  have hd : m ∣ N.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp ha
    exact Nat.dvd_factorial (pow_pos hp.pos _) (h p a hp ha)
  exact (not_le_of_gt hm) (Nat.le_of_dvd N.factorial_pos hd)

def ready (A : Subgroup G) (C : ℕ) (x : X) : Prop :=
  ∃ (p : ℕ) (P : Subgroup G), p.Prime ∧ IsPGroup p P ∧ P ≤ A ∧
    ∀ y ∈ orbit G x, C ≤ len P y

theorem starting_moves (C k q : ℕ) (hC : 1 ≤ C)
    (hk : (Fintype.card X)^(C+1) < 2^k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ q)
    (hlarge : ∀ x : X, (2*C).factorial < Nat.card (orbit G x)) :
    ∃ w : Fin (q+1) × Fin k → G, ∀ x : X, ready (Subgroup.closure (Set.range w)) C x := by
  classical
  let S (i : Fin (q+1)) := (default : Sylow i.val G)
  choose u hu hu' using fun i : Fin (q+1) => grow (P := (S i : Subgroup G)) C k hk
  let w (z : Fin (q+1) × Fin k) := u z.1 z.2
  refine ⟨w, fun x => ?_⟩
  obtain ⟨p,a,hp,hd,ha⟩ := large_prime_power (hlarge x)
  have _ : Fact p.Prime := ⟨hp⟩
  have ha' : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at ha
    omega
  have hq : p ≤ q := hs p hp ((dvd_pow_self _ ha').trans
    (hd.trans (dvd_of_mul_right_eq _ (full_card G x))))
  let i : Fin (q+1) := ⟨p,by omega⟩
  let P := Subgroup.closure (Set.range (u i))
  have hP : P ≤ S i := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨j,rfl⟩
    exact hu i j)
  have hgp : IsPGroup p P :=
    (S i).isPGroup'.of_injective (Subgroup.inclusion hP) (Subgroup.inclusion_injective _)
  refine ⟨p,P,hp,hgp,Subgroup.closure_mono ?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩
  · intro y hy
    have hd' : p^a ∣ Nat.card (orbit G y) := by rw [orbit_eq_iff.mpr hy]; exact hd
    exact hu' i y (ha.le.trans (Nat.le_of_dvd (len_pos _ _)
      (sylow_orbit_dvd (p := p) (S i) y hd')))

end OMA.Lane
end

/- Combining the orders and paying for the stabilizer chain -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

open scoped Classical

def nice (A K : Subgroup G) (s : Finset X) (e : ℝ) : Prop :=
  ∃ l : List X, (∀ x, x ∈ l ↔ x ∈ s) ∧ l.length = s.card ∧
    (score (mark A) K l : ℝ) ≤ e * mass K l

def stable (P : Subgroup G) (s : Finset X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ orbit P x, y ∈ s

theorem stable_orbit (P : Subgroup G) (x : X) : stable P (orbit P x).toFinset := by
  intro y hy z hz
  rw [Set.mem_toFinset] at hy ⊢
  rwa [← orbit_eq_iff.mpr hy]

theorem stable_step {P K : Subgroup G} {s : Finset X} (hs : stable P s)
    (hK : guarded P K 1) {l : List X} (hl : ∀ x, x ∈ l ↔ x ∈ s) :
    guarded P (finish K l) 1 := by
  intro u hu
  apply carries_finish (hK u hu)
  intro y hy
  rw [hl,one_mul,inv_one,mul_one]
  exact hs y ((hl _).mp hy) _ ⟨⟨_,P.inv_mem hu⟩,rfl⟩

theorem stable_plan {A P : Subgroup G} {e : ℝ} (s : Finset X) (K : Subgroup G)
    (hs : stable P s) (hK : guarded P K 1)
    (hgood : ∀ x ∈ s, ∀ J : Subgroup G, guarded P J 1 →
       nice A J (orbit P x).toFinset e) : nice A K s e := by
  classical
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨[], by simp, by simp, by simp [score,mass,finish]⟩
    let t := (orbit P x).toFinset
    have ht : t ⊆ s := fun y hy => hs x hx y (Set.mem_toFinset.mp hy)
    have hxt : x ∈ t := Set.mem_toFinset.mpr (mem_orbit_self x)
    obtain ⟨l,hl,hc,hb⟩ := hgood x hx K hK
    have hsub : s \ t ⊂ s := ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' hx)).2 hxt⟩
    have hs' : stable P (s \ t) := by
      intro u hu v hv
      obtain ⟨hu',hut⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hs u hu' v hv,fun hvt =>
        hut (stable_orbit P x v hvt u (mem_orbit_symm.mp hv))⟩
    obtain ⟨m,hm,hc',hb'⟩ := ih (s \ t) hsub (finish K l) hs'
      (stable_step (stable_orbit P x) hK hl) (fun z hz => hgood z (mem_sdiff.mp hz).1)
    refine ⟨l ++ m,?_,?_,?_⟩
    · intro z
      rw [List.mem_append, hl, hm, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun hh => ht hh) And.left,
        fun hh => or_iff_not_imp_left.mpr fun h => ⟨hh,h⟩⟩
    · rw [List.length_append,hc,hc',Finset.card_sdiff_of_subset ht]
      exact Nat.add_sub_of_le (Finset.card_le_card ht)
    · rw [score_cat, Nat.cast_add, mass_cat, mul_add]
      exact add_le_add hb hb'

def cutoff (C : ℕ) (e : ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → C ≤ l.length →
    (score (mark A) K l : ℝ) ≤ e * mass K l

theorem good_orbit {A K P : Subgroup G} {p C : ℕ} {e : ℝ} (h : cutoff C e)
    [hp : Fact p.Prime] (hP : IsPGroup p P) (hPA : P ≤ A)
    (hK : guarded P K 1) (x : X) (hx : C ≤ len P x) :
    nice A K (orbit P x).toFinset e := by
  obtain ⟨k,hk⟩ := hP.card_orbit x
  obtain ⟨l,hl,hw⟩ := orbit_word A x k P hP hPA hk
  have hg : Grid A p k K l := by simpa [shift] using hw 1 A.one_mem K hK
  have he : l.length = len P x := hg.size.trans hk.symm
  refine ⟨l,fun y => by simpa using hl y,?_,h _ hp.out.two_le hg (hx.trans he.ge)⟩
  simp [he,len,Nat.card_eq_fintype_card]

theorem top_orb (G : Type) [Group G] [MulAction G X] (x : X) :
    orbit (⊤ : Subgroup G) x = orbit G x := by
  refine le_antisymm (orbit_subgroup_subset _ _) ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a,trivial⟩,rfl⟩

theorem good_plan {A : Subgroup G} {C : ℕ} {e : ℝ} (h : cutoff C e)
    (hA : ∀ x : X, ready A C x) : nice A ⊤ (univ : Finset X) e := by
  apply stable_plan (P := ⊤) _ _ (fun _ _ _ _ => mem_univ _) (by intro u hu v hv; trivial)
  intro x _ J hJ
  obtain ⟨p,P,hp,hP,hPA,hbig⟩ := hA x
  letI : Fact p.Prime := ⟨hp⟩
  rw [top_orb]
  have hs : stable P (orbit G x).toFinset := by
    intro y hy z hz
    rw [Set.mem_toFinset] at hy ⊢
    rw [← orbit_eq_iff.mpr hy]
    exact orbit_subgroup_subset _ _ hz
  apply stable_plan _ _ hs (fun g _ => hJ g trivial)
  intro y hy L hL
  exact good_orbit h hP hPA hL y (hbig y (Set.mem_toFinset.mp hy))

def inert (G X : Type) [Group G] [MulAction G X] : Subgroup G :=
  fixingSubgroup G (Set.univ : Set X)

theorem inert_mem (x : G) : x ∈ inert G X ↔ ∀ u : X, x • u = u := by
  simp [inert,mem_fixingSubgroup_iff]

theorem plan_to_menu {C k q : ℕ} (h : cutoff C (1 / 65536)) (hC : 1 ≤ C)
    (hk : (Fintype.card X)^(C+1) < 2^k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ q)
    (hlarge : ∀ x : X, (2*C).factorial < Nat.card (orbit G x)) :
    ∃ (w : Fin (q+1) × Fin k → G) (P : ∀ p : ℕ, Sylow p G) (S : Finset G),
      (S : Set G) ⊆ {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ (P p : Subgroup G)} ∧
      32 * S.card ≤ Fintype.card X ∧
      Subgroup.closure (Set.range w) ⊔ inert G X ⊔ Subgroup.closure (S : Set G) = ⊤ := by
  obtain ⟨w,hw⟩ := starting_moves C k q hC hk hs hlarge
  let A := Subgroup.closure (Set.range w)
  obtain ⟨l,hl,hc,hb⟩ := good_plan h hw
  rw [Finset.card_univ] at hc
  have htop : finish (⊤ : Subgroup G) l = inert G X := by
    ext g
    simp [mem_finish,hl,inert_mem]
  have hs' : smooth q (⊤ : Subgroup G) := by simpa [smooth,Subgroup.card_top]
  obtain ⟨R,S,hS,hsize,hgen⟩ := pay_word (T := 128) (by decide) A ⊤ l hs'
  choose P hP using fun p => ((R p).isPGroup'.map (⊤ : Subgroup G).subtype).exists_le_sylow
  refine ⟨w,P,S,?_,?_,?_⟩
  · intro g hg
    obtain ⟨p,hp,hq,hg'⟩ := hS hg
    exact ⟨p,hp,hq,hP p hg'⟩
  · have hm : mass (⊤ : Subgroup G) l ≤ 2 * (Fintype.card X : ℝ) := by
      unfold mass
      rw [hc]
      linarith [energy_nonneg (X := X) (⊤ : Subgroup G), energy_card (X := X) (finish (⊤ : Subgroup G) l)]
    have hR : 32 * (S.card : ℝ) ≤ Fintype.card X := by
      norm_num at hsize
      dsimp [A] at hsize
      linarith [pot_card (X := X) (finish (⊤ : Subgroup G) l) 128,
        pot_nonneg (X := X) (⊤ : Subgroup G) 128, Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
    exact_mod_cast hR
  · rw [htop] at hgen
    exact top_le_iff.mp hgen

end OMA.Lane
end

/- Reduction to a solvable subgroup when all orbits have bounded size -/

noncomputable section
namespace OMA.Lane
open Subgroup
variable {G T : Type} [Group G] [Finite G] [Group T]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H2.R1.lean (via repo)
private theorem solvable_subgroupOf {G : Type} [Group G] (Q A : Subgroup G)
    [Group.IsSolvable Q] : Group.IsSolvable (Q.subgroupOf A) := by
  let f : Q.subgroupOf A →* Q :=
    { toFun := fun x => ⟨x.1.1,x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Group.isSolvable_of_isSolvable_injective (f := f)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : Q => (y : G)) h)))

private theorem solvable_sup_normal {G : Type} [Group G] (A Q : Subgroup G)
    [Q.Normal] [Group.IsSolvable A] [Group.IsSolvable Q] :
    Group.IsSolvable (A ⊔ Q : Subgroup G) := by
  have e := QuotientGroup.quotientInfEquivProdNormalQuotient A Q
  let _ : Group.IsSolvable (Q.subgroupOf (A ⊔ Q)) := solvable_subgroupOf Q _
  let _ : Group.IsSolvable ((A ⊔ Q : Subgroup G) ⧸ Q.subgroupOf (A ⊔ Q)) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact (Group.isSolvable_iff_subgroup_quotient (Q.subgroupOf (A ⊔ Q))).mpr
    ⟨inferInstance,inferInstance⟩


def detected (G T : Type) [Group G] [Group T] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ f : G →* T, f g ≠ 1

def reduced (G T : Type) [Group G] : Prop :=
  ∃ (S : Subgroup G) (z : T → G), Group.IsSolvable S ∧
    ∀ L : Subgroup G, S ≤ L → (∀ t, z t ∈ L) → L = ⊤

theorem choose_conjugators {M Q R : Subgroup G} [M.Normal] (f : G →* T)
    (hker : M ⊓ f.ker ≤ R) (hQ : Q ≤ M)
    (hn : normalizer (Q : Set G) ⊔ M = ⊤) (hc : normalClosure (Q : Set G) = M) :
    ∃ v : T → G, (∀ t, v t ∈ M) ∧ ∀ L : Subgroup G, R ≤ L →
      (∀ t, ∀ q ∈ Q, v t * q * (v t)⁻¹ ∈ L) → M ≤ L := by
  classical
  have hv (t : T) : ∃ v ∈ M, (∃ x ∈ M, ∃ q ∈ Q, f (x * q * x⁻¹) = t) →
      ∃ q ∈ Q, f (v * q * v⁻¹) = t := by
    by_cases h : ∃ x ∈ M, ∃ q ∈ Q, f (x * q * x⁻¹) = t
    · obtain ⟨x,hx,h⟩ := h
      exact ⟨x,hx,fun _ => h⟩
    · exact ⟨1,M.one_mem,fun he => (h he).elim⟩
  choose v hm hv' using hv
  refine ⟨v,hm,?_⟩
  intro L hR hL
  have hall (x : G) (hx : x ∈ M) (q : G) (hq : q ∈ Q) : x * q * x⁻¹ ∈ L := by
    let t := f (x*q*x⁻¹)
    obtain ⟨r,hr,he⟩ := hv' t ⟨x,hx,q,hq,rfl⟩
    have h1 := hL t r hr
    have h2 : (v t * r * (v t)⁻¹)⁻¹ * (x * q * x⁻¹) ∈ L := by
      apply hR
      refine hker ⟨M.mul_mem (M.inv_mem (M.mul_mem (M.mul_mem (hm t) (hQ hr)) (M.inv_mem (hm t))))
        (M.mul_mem (M.mul_mem hx (hQ hq)) (M.inv_mem hx)), ?_⟩
      change f ((v t * r * (v t)⁻¹)⁻¹ * (x * q * x⁻¹)) = 1
      rw [map_mul, map_inv, he]
      exact inv_mul_cancel _
    simpa only [mul_inv_cancel_left] using L.mul_mem h1 h2
  rw [← hc]
  apply (Subgroup.closure_le L).mpr
  intro y hy
  obtain ⟨q,hq,hqy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨u,rfl⟩ := isConj_iff.mp hqy
  have hu : u ∈ M ⊔ normalizer (Q : Set G) := by rw [sup_comm,hn]; trivial
  obtain ⟨x,hx,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
  have h' := hall x hx _ ((Subgroup.mem_normalizer_iff.mp hz q).mp hq)
  simpa only [mul_inv_rev, mul_assoc] using! h'

theorem reduced_step {M Q R : Subgroup G} [Qsub : Group.IsSolvable Q]
    [R.Normal] [Group.IsSolvable R] (hN : normalizer (Q : Set G) ⊔ M = ⊤)
    (v : T → G) (hv : ∀ t, v t ∈ M)
    (gen : ∀ L : Subgroup G, R ≤ L →
      (∀ t, ∀ q ∈ Q, v t * q * (v t)⁻¹ ∈ L) → M ≤ L)
    (ih : reduced (normalizer (Q : Set G)) T) : reduced G T := by
  let N := normalizer (Q : Set G)
  obtain ⟨S,z,hS,hs⟩ := ih
  let W := Q.subgroupOf N
  let B := (S ⊔ W).map N.subtype
  have hW : Group.IsSolvable W := solvable_subgroupOf Q N
  have hWn : W.Normal := Subgroup.normal_in_normalizer
  have hSW := solvable_sup_normal S W
  have hB : Group.IsSolvable B := by
    let e := (S ⊔ W : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨B ⊔ R,fun t => v t * (z t : G),solvable_sup_normal B R,?_⟩
  intro L hle hz
  have hBL := (sup_le_iff.mp hle).1
  have hQL : Q ≤ L := by
    have hW' : W.map N.subtype = Q := by
      rw [show W = Q.subgroupOf N from rfl, Subgroup.subgroupOf_map_subtype,
        inf_of_le_left Subgroup.le_normalizer]
    rw [← hW']
    exact (Subgroup.map_mono le_sup_right).trans hBL
  have hML : M ≤ L := by
    apply gen L (sup_le_iff.mp hle).2
    intro t q hq
    have hin : ((z t : G)⁻¹) ∈ normalizer (Q : Set G) := N.inv_mem (z t).2
    have hq' := hQL ((Subgroup.mem_normalizer_iff.mp hin q).mp hq)
    have hh := L.mul_mem (L.mul_mem (hz t) hq') (L.inv_mem (hz t))
    change v t * (z t : G) * ((z t : G)⁻¹ * q * ((z t : G)⁻¹)⁻¹) *
      (v t * (z t : G))⁻¹ ∈ L at hh
    convert hh using 1
    group
  have hNL : N ≤ L := by
    have hSL : S ≤ L.subgroupOf N := fun x hx =>
      hBL ⟨x,Subgroup.mem_sup_left hx,rfl⟩
    have hzL (t : T) : z t ∈ L.subgroupOf N := by
      change (z t : G) ∈ L
      simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hML (hv t))) (hz t)
    have htop := hs _ hSL hzL
    intro x hx
    have : (⟨x,hx⟩ : N) ∈ L.subgroupOf N := by rw [htop]; trivial
    exact this
  exact top_le_iff.mp (hN ▸ sup_le hNL hML)

theorem local_reduced (T : Type) [Group T] :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      detected G T → reduced G T := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn hdet
    by_cases hs : Group.IsSolvable G
    · exact ⟨⊤,fun _ => 1,inferInstance,fun L hl _ => top_le_iff.mp hl⟩
    have hns : ¬ Group.IsSolvable (⊤ : Subgroup G) := by
      intro h
      exact hs (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
        (fun x => ⟨⟨x,trivial⟩,rfl⟩))
    obtain ⟨M,hM⟩ := exists_minimal_of_wellFoundedLT
      (fun H : Subgroup G => H.Normal ∧ ¬ Group.IsSolvable H) ⟨⊤,inferInstance,hns⟩
    let _ : M.Normal := hM.1.1
    obtain ⟨R,hR⟩ := exists_maximal_of_wellFoundedGT
      (fun H : Subgroup G => H.Normal ∧ H ≤ M ∧ Group.IsSolvable H)
      ⟨⊥,inferInstance,bot_le,inferInstance⟩
    have hRn : R.Normal := hR.1.1
    have hRs : Group.IsSolvable R := hR.1.2.2
    have hRM : R < M := lt_of_le_of_ne hR.1.2.1 (by
      intro he
      exact hM.1.2 (he ▸ hRs))
    have large (U : Subgroup G) [U.Normal] (hu : U ≤ M) (hR' : ¬ U ≤ R) : U = M := by
      by_cases hsol : Group.IsSolvable U
      · have hle : R ⊔ U ≤ R := hR.2
          ⟨inferInstance,sup_le hRM.le hu,solvable_sup_normal R U⟩ le_sup_left
        exact (hR' (le_sup_right.trans hle)).elim
      exact le_antisymm hu (hM.2 ⟨inferInstance,hsol⟩ hu)
    obtain ⟨x,hx,hxr⟩ := SetLike.exists_of_lt hRM
    obtain ⟨f,hf⟩ := hdet x (fun he => hxr (he.symm ▸ R.one_mem))
    have hker : M ⊓ f.ker ≤ R := by
      by_contra h
      have he := large (M ⊓ f.ker) inf_le_left h
      exact hf (MonoidHom.mem_ker.mp ((show M ≤ f.ker from he.ge.trans inf_le_right) hx))
    have hsm : smooth (Nat.card M) M := fun _ _ h => Nat.le_of_dvd Nat.card_pos h
    obtain ⟨y,⟨p,hp,_,hy⟩,_,hyr⟩ := menu_source hsm (fun p => default) R hRM
    let _ : Fact p.Prime := ⟨hp⟩
    let P : Sylow p M := default
    let Q := (P : Subgroup M).map M.subtype
    let N := normalizer (Q : Set G)
    have hQ : Q ≤ M := Subgroup.map_subtype_le _
    have hQ' : ¬ Q ≤ R := fun h => hyr (h hy)
    let _ : Group.IsNilpotent Q := (P.isPGroup'.map M.subtype).isNilpotent
    have hc : normalClosure (Q : Set G) = M :=
      large _ (Subgroup.normalClosure_le_normal hQ) (fun h => hQ' (le_normalClosure.trans h))
    have hnM : N ⊔ M = ⊤ := Sylow.normalizer_sup_eq_top P
    have hnlt : N ≠ ⊤ := by
      intro he
      have : Q.Normal := Subgroup.normalizer_eq_top_iff.mp he
      have heq := large Q hQ hQ'
      exact hM.1.2 (heq ▸ (inferInstance : Group.IsSolvable Q))
    have hncard : Nat.card N < n := by
      rw [← hn, ← N.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hnlt)
    have hdN : detected N T := by
      intro a ha
      obtain ⟨ψ,hψ⟩ := hdet a (fun h => ha (Subtype.ext h))
      exact ⟨ψ.comp N.subtype,hψ⟩
    obtain ⟨v,hv,hgen⟩ := choose_conjugators f hker hQ hnM hc
    exact reduced_step hnM v hv hgen (ih _ hncard N rfl hdN)

end OMA.Lane
end

/- The nilpotent seed lemma for solvable groups with bounded orbits -/

namespace OMA.Lane

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean (via repo)
def SeedBound : Prop :=
  ∀ C : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
      (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
      ∃ k : ℕ, (k : ℝ) ≤ B * Real.sqrt n ∧
        ∀ S : Subgroup D, ∃ (A : Subgroup D) (x : Fin k → D),
          Group.IsNilpotent A ∧ A ⊔ Subgroup.closure (Set.range x) = S

end OMA.Lane

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H1.lean (via repo)
-- Theorem 7 for solvable subgroups with bounded orbits, with the target restated locally.
namespace Erdos1162H1Proof

open scoped BigOperators
open Finset Subgroup

/- Section 1: Elementary Finite Group Helpers -/

lemma orderOf_eq_prime_pow_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨n, hn⟩ := hP g
  have hdvd : orderOf g ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

lemma exists_finset_sup_closure_eq_top {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ X : Finset G, X.card ≤ Nat.log 2 H.index ∧ H ⊔ Subgroup.closure (X : Set G) = ⊤ := by
  classical
  suffices ∀ m : ℕ, ∀ K : Subgroup G, K.index = m →
      ∃ X : Finset G, X.card ≤ Nat.log 2 m ∧ K ⊔ Subgroup.closure (X : Set G) = ⊤ by
    exact this H.index H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hKm
    by_cases htop : K = ⊤
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      simp [htop]
    · have hne : ∃ g : G, g ∉ K := by
        by_contra hall
        push Not at hall
        apply htop
        ext g
        simp [hall g]
      obtain ⟨g, hg⟩ := hne
      let K' : Subgroup G := K ⊔ Subgroup.closure {g}
      have hle : K ≤ K' := le_sup_left
      have hlt : K < K' := lt_of_le_of_ne hle (fun heq => by
        have hmem : g ∈ K' := Subgroup.mem_sup_right (subset_closure (Set.mem_singleton g))
        exact hg (heq ▸ hmem))
      have hcard_lt : Nat.card K < Nat.card K' := by
        have hsub : (K : Set G) ⊂ (K' : Set G) := hlt
        change Nat.card (K : Set G) < Nat.card (K' : Set G)
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hle
      have hposK : 0 < Nat.card K := Nat.card_pos
      have h2le : 2 * Nat.card K ≤ Nat.card K' := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hqlt
          have hq1 : q = 0 ∨ q = 1 := by omega
          rcases hq1 with rfl | rfl
          · simp at hq; omega
          · simp at hq; omega
        nlinarith
      have hmul1 : K.index * Nat.card K = Nat.card G := K.index_mul_card
      have hmul2 : K'.index * Nat.card K' = Nat.card G := K'.index_mul_card
      have hidx_pos : 0 < K'.index := by
        have hposG : 0 < Nat.card G := Nat.card_pos
        by_contra h0
        have h0' : K'.index = 0 := by omega
        rw [h0', zero_mul] at hmul2
        omega
      have h2idx : 2 * K'.index ≤ K.index := by nlinarith
      have hlt_idx : K'.index < m := by omega
      obtain ⟨X', hX'card, hX'eq⟩ := ih K'.index hlt_idx K' rfl
      refine ⟨insert g X', ?_, ?_⟩
      · have hlog : Nat.log 2 K'.index + 1 ≤ Nat.log 2 m := by
          have hle2 : 2 * K'.index ≤ m := by omega
          calc Nat.log 2 K'.index + 1 = Nat.log 2 (K'.index * 2) := by
                rw [Nat.log_mul_base (by norm_num) (by omega)]
            _ = Nat.log 2 (2 * K'.index) := by rw [mul_comm]
            _ ≤ Nat.log 2 m := Nat.log_mono_right hle2
        exact (Finset.card_insert_le g X').trans (by omega)
      · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
        exact hX'eq

lemma isNilpotent_sup_of_commute {G : Type*} [Group G] (A B : Subgroup G)
    [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  let f : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2)
        (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun p q => by
        ext
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc p.1.1 * q.1.1 * (p.2.1 * q.2.1)
            = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hcomm q.1.1 q.1.2 p.2.1 p.2.2]
          _ = p.1.1 * p.2.1 * (q.1.1 * q.2.1) := by group }
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hle : (⊤ : Subgroup (A ⊔ B : Subgroup G)) ≤ f.range := by
      have hmap : (A ⊔ B : Subgroup G) ≤ f.range.map (A ⊔ B).subtype := by
        refine sup_le ?_ ?_
        · intro a ha
          refine ⟨⟨a, Subgroup.mem_sup_left ha⟩, ⟨(⟨a, ha⟩, 1), ?_⟩, rfl⟩
          ext; simp [f]
        · intro b hb
          refine ⟨⟨b, Subgroup.mem_sup_right hb⟩, ⟨(1, ⟨b, hb⟩), ?_⟩, rfl⟩
          ext; simp [f]
      intro x _
      have hx := hmap x.2
      rw [Subgroup.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact (Subtype.ext hyx) ▸ hy
    exact top_unique hle
  have : Group.IsNilpotent (A × B) := Group.isNilpotent_prod
  exact Group.nilpotent_of_surjective f hsurj

lemma commute_of_coprime_order_nilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {a b : G} (hcop : Nat.Coprime (orderOf a) (orderOf b)) :
    a * b = b * a := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp ‹_›
  have hcomm_prod : e.symm a * e.symm b = e.symm b * e.symm a := by
    funext q Q
    have hqprime : Nat.Prime (q : ℕ) := Nat.prime_of_mem_primeFactors q.2
    let proj : G →* (Q : Subgroup G) :=
      (Pi.evalMonoidHom _ Q).comp ((Pi.evalMonoidHom _ q).comp e.symm.toMonoidHom)
    have ha_dvd : orderOf (proj a) ∣ orderOf a := orderOf_map_dvd proj a
    have hb_dvd : orderOf (proj b) ∣ orderOf b := orderOf_map_dvd proj b
    have hcop_q : Nat.Coprime (orderOf (proj a)) (orderOf (proj b)) :=
      (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
    obtain ⟨ka, hka⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj a)
    obtain ⟨kb, hkb⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj b)
    have hcases : ka = 0 ∨ kb = 0 := by
      by_contra hboth
      push Not at hboth
      have hpa : (q : ℕ) ∣ orderOf (proj a) := by
        rw [hka]; exact dvd_pow_self _ hboth.1
      have hpb : (q : ℕ) ∣ orderOf (proj b) := by
        rw [hkb]; exact dvd_pow_self _ hboth.2
      have hdvd1 : (q : ℕ) ∣ 1 := by
        rw [← hcop_q.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
      exact hqprime.not_dvd_one hdvd1
    change proj a * proj b = proj b * proj a
    rcases hcases with h0 | h0
    · rw [h0, pow_zero] at hka
      have h1 : proj a = 1 := orderOf_eq_one_iff.mp hka
      simp [h1]
    · rw [h0, pow_zero] at hkb
      have h1 : proj b = 1 := orderOf_eq_one_iff.mp hkb
      simp [h1]
  calc a * b = e (e.symm a * e.symm b) := by simp
    _ = e (e.symm b * e.symm a) := by rw [hcomm_prod]
    _ = b * a := by simp

lemma derivedSeries_eq_bot_of_card_le {G : Type*} [Group G] [Finite G] [hS : Group.IsSolvable G]
    {M : ℕ} (hM : Nat.card G ≤ M) : derivedSeries G M = ⊥ := by
  have hstep : ∀ k : ℕ, derivedSeries G k ≠ ⊥ →
      Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    intro k hk
    have hle : derivedSeries G (k + 1) ≤ derivedSeries G k :=
      derivedSeries_antitone (G := G) (Nat.le_succ k)
    have hlt : derivedSeries G (k + 1) < derivedSeries G k := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hconst : ∀ j : ℕ, derivedSeries G (k + j) = derivedSeries G k := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, ih,
            ← derivedSeries_succ, heq]
      obtain ⟨m, hm⟩ := hS
      have hbot : derivedSeries G (k + m) = ⊥ := by
        have hle2 : derivedSeries G (k + m) ≤ derivedSeries G m :=
          derivedSeries_antitone (G := G) (by omega)
        rw [hm] at hle2
        exact le_bot_iff.mp hle2
      rw [hconst m] at hbot
      exact hk hbot
    have hsub : (derivedSeries G (k + 1) : Set G) ⊂ (derivedSeries G k : Set G) := hlt
    change Nat.card (derivedSeries G (k + 1) : Set G) < Nat.card (derivedSeries G k : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hdec : ∀ k : ℕ, derivedSeries G k = ⊥ ∨ Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
    intro k
    induction k with
    | zero =>
      right
      simp [derivedSeries_zero]
    | succ k ih =>
      rcases ih with hbot | hle
      · left
        have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
          derivedSeries_antitone (G := G) (Nat.le_succ k)
        rw [hbot] at h2
        exact le_bot_iff.mp h2
      · by_cases hbot : derivedSeries G k = ⊥
        · left
          have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
            derivedSeries_antitone (G := G) (Nat.le_succ k)
          rw [hbot] at h2
          exact le_bot_iff.mp h2
        · right
          have hlt := hstep k hbot
          omega
  rcases hdec M with hbot | hle
  · exact hbot
  · have hpos : 0 < Nat.card (derivedSeries G M) := Nat.card_pos
    omega

/- Section 2: Elementary Abelian `p`-Group as `ZMod p`-Vector Space and Coprime Action -/

section ZModModule

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def moduleExp {V : Type*} [AddCommGroup V] (h : ∀ v : V, p • v = 0) :
    Module (ZMod p) V := AddCommGroup.zmodModule h

lemma zmod_cast_ne_zero_of_coprime {m : ℕ} (hcop : Nat.Coprime p m) : (m : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
  have hd1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  exact hp.out.not_dvd_one hd1

/-- Coprime action 1-cocycle lifting: `C_P(K) · V = P` when `V ⊲ H` is elementary abelian
of exponent `p`, `V ≤ P`, `K` is a `p'`-subgroup, and `[K, P] ≤ V`. -/
lemma coprime_lift_centralizer {H : Type*} [Group H] [Finite H]
    (V P K : Subgroup H) [hVn : V.Normal]
    (hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVexp : ∀ a ∈ V, a ^ p = 1)
    (hKcop : Nat.Coprime p (Nat.card K))
    (hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V)
    (x : H) (hx : x ∈ P) :
    ∃ w ∈ V, ∀ k ∈ K, k * (x * w) * k⁻¹ = x * w := by
  classical
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := moduleExp hexpAdd
  letI : Fintype K := Fintype.ofFinite K
  let conjV : K → (Additive V →ₗ[ZMod p] Additive V) := fun k =>
    AddMonoidHom.toZModLinearMap p (MulAut.conjNormal (H := V) k.1).toMonoidHom.toAdditive
  let f : K → Additive V := fun k => Additive.ofMul ⟨x⁻¹ * (k.1 * x * k.1⁻¹), hKP k.1 k.2 x hx⟩
  have hcocycle : ∀ k₁ k₂ : K, f (k₁ * k₂) = f k₁ + conjV k₁ (f k₂) := by
    intro k₁ k₂
    change Additive.ofMul (⟨x⁻¹ * (k₁.1 * k₂.1 * x * (k₁.1 * k₂.1)⁻¹), _⟩ : V) =
      Additive.ofMul (⟨x⁻¹ * (k₁.1 * x * k₁.1⁻¹) * (k₁.1 * (x⁻¹ * (k₂.1 * x * k₂.1⁻¹)) * k₁.1⁻¹), _⟩ : V)
    congr 1; ext; group
  let s : Additive V := ∑ k : K, f k
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hKcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let wAdd : Additive V := c • s
  have hshift : ∀ k₁ : K, conjV k₁ wAdd + f k₁ = wAdd := by
    intro k₁
    have hsum : conjV k₁ s = ∑ k₂ : K, conjV k₁ (f k₂) := map_sum (conjV k₁) f Finset.univ
    have hreidx : (∑ k₂ : K, f (k₁ * k₂)) = s :=
      Fintype.sum_equiv (Equiv.mulLeft k₁) _ _ (fun _ => rfl)
    have hadd_sum : ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) =
        (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hsum,
        Nat.card_eq_fintype_card]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    have hrel : s = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      calc s = ∑ k₂ : K, f (k₁ * k₂) := hreidx.symm
        _ = ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) :=
            Finset.sum_congr rfl (fun k₂ _ => hcocycle k₁ k₂)
        _ = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := hadd_sum
    calc conjV k₁ wAdd + f k₁
        = c • conjV k₁ s + (c * (Nat.card K : ZMod p)) • f k₁ := by
          have hc1 : c * (Nat.card K : ZMod p) = 1 := inv_mul_cancel₀ hc_ne
          rw [hc1, one_smul]
          exact congrArg (· + f k₁) (map_smul (conjV k₁) c s)
      _ = c • conjV k₁ s + c • ((Nat.card K : ZMod p) • f k₁) := by rw [mul_smul]
      _ = c • ((Nat.card K : ZMod p) • f k₁ + conjV k₁ s) := by rw [smul_add, add_comm]
      _ = c • s := by rw [← hrel]
      _ = wAdd := rfl
  let w : V := Additive.toMul wAdd
  refine ⟨w.1, w.2, fun k hk => ?_⟩
  have h1 := hshift ⟨k, hk⟩
  have h2 : (k * w.1 * k⁻¹) * (x⁻¹ * (k * x * k⁻¹)) = w.1 := by
    have h3 := congrArg (fun z : Additive V => (Additive.toMul z).1) h1
    exact h3
  have h4 : (x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹) = w.1 := by
    rw [hVcomm _ (hKP k hk x hx) _ (hVn.conj_mem _ w.2 k), h2]
  calc k * (x * w.1) * k⁻¹
      = x * ((x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹)) := by group
    _ = x * w.1 := by rw [h4]

end ZModModule

/- Section 3: Coprime actions, simple quotients and iterative kernel descent -/

section RepTheory

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

structure LinAction (p : ℕ) (G V : Type*) [Group G] [AddCommGroup V] [Module (ZMod p) V] where
  act : G → (V →ₗ[ZMod p] V)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ g₁ g₂ : G, act (g₁ * g₂) = (act g₁).comp (act g₂)

namespace LinAction

variable (ρ : LinAction p G V)

lemma act_mul_apply (g₁ g₂ : G) (v : V) : ρ.act (g₁ * g₂) v = ρ.act g₁ (ρ.act g₂ v) := by
  rw [ρ.act_mul]; rfl

lemma act_inv_act (g : G) (v : V) : ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← ρ.act_mul_apply, inv_mul_cancel, ρ.act_one]; rfl

lemma act_act_inv (g : G) (v : V) : ρ.act g (ρ.act g⁻¹ v) = v := by
  rw [← ρ.act_mul_apply, mul_inv_cancel, ρ.act_one]; rfl

def IsInv (K : Subgroup G) (U : Submodule (ZMod p) V) : Prop :=
  ∀ k ∈ K, ∀ v ∈ U, ρ.act k v ∈ U

def IsIrred (K : Subgroup G) (W : Submodule (ZMod p) V) : Prop :=
  W ≠ ⊥ ∧ ρ.IsInv K W ∧ ∀ U ≤ W, ρ.IsInv K U → U = ⊥ ∨ U = W

def fixedSubspace (K : Subgroup G) : Submodule (ZMod p) V where
  carrier := {v : V | ∀ k ∈ K, ρ.act k v = v}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero _
  smul_mem' := fun c {a} ha k hk => by rw [map_smul, ha k hk]

lemma isInv_fixedSubspace (K : Subgroup G) : ρ.IsInv K (ρ.fixedSubspace K) := by
  intro k hk v hv k' hk'
  rw [hv k hk, hv k' hk']

lemma isInv_top (K : Subgroup G) : ρ.IsInv K ⊤ := fun _ _ _ _ => trivial

lemma isInv_inf {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊓ W) :=
  fun k hk v hv => ⟨hU k hk v hv.1, hW k hk v hv.2⟩

lemma isInv_sup {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊔ W) := by
  intro k hk v hv
  rw [Submodule.mem_sup] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  rw [map_add]
  exact Submodule.add_mem_sup (hU k hk u hu) (hW k hk w hw)

lemma isInv_iSup {ι : Type*} {K : Subgroup G} {U : ι → Submodule (ZMod p) V}
    (hU : ∀ i, ρ.IsInv K (U i)) : ρ.IsInv K (⨆ i, U i) := by
  intro k hk v hv
  induction hv using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hU i k hk x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

def actionKer (K : Subgroup G) (W : Submodule (ZMod p) V) : Subgroup G where
  carrier := {k : G | k ∈ K ∧ ∀ w ∈ W, ρ.act k w = w}
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, fun w hw => by
    rw [ρ.act_mul_apply, hb.2 w hw, ha.2 w hw]⟩
  one_mem' := ⟨K.one_mem, fun w _ => by rw [ρ.act_one]; rfl⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, fun w hw => by
    calc ρ.act a⁻¹ w = ρ.act a⁻¹ (ρ.act a w) := by rw [ha.2 w hw]
      _ = w := ρ.act_inv_act a w⟩

lemma actionKer_le (K : Subgroup G) (W : Submodule (ZMod p) V) : ρ.actionKer K W ≤ K :=
  fun _ h => h.1

def IsEquiv (K : Subgroup G) (W₁ W₂ : Submodule (ZMod p) V) : Prop :=
  ∃ e : W₁ ≃ₗ[ZMod p] W₂, ∀ k ∈ K, ∀ (w₁ w₁' : W₁), w₁'.1 = ρ.act k w₁.1 →
    (e w₁' : V) = ρ.act k (e w₁).1

lemma isEquiv_refl {K : Subgroup G} {W : Submodule (ZMod p) V} : ρ.IsEquiv K W W :=
  ⟨LinearEquiv.refl (ZMod p) W, fun _ _ _ _ h => h⟩

lemma isEquiv_symm {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (h : ρ.IsEquiv K W₁ W₂) : ρ.IsEquiv K W₂ W₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun k hk w₂ w₂' hw => ?_⟩
  let u : W₁ := e.symm w₂
  let u' : W₁ := ⟨ρ.act k u.1, hW₁ k hk u.1 u.2⟩
  have heu' : (e u' : V) = w₂'.1 := by
    rw [he k hk u u' rfl, hw]
    simp [u]
  have heq : e u' = w₂' := Subtype.ext heu'
  have : e.symm w₂' = u' := by rw [← heq, LinearEquiv.symm_apply_apply]
  rw [this]

lemma isEquiv_trans {K : Subgroup G} {W₁ W₂ W₃ : Submodule (ZMod p) V}
    (hW₂ : ρ.IsInv K W₂) (h12 : ρ.IsEquiv K W₁ W₂) (h23 : ρ.IsEquiv K W₂ W₃) :
    ρ.IsEquiv K W₁ W₃ := by
  obtain ⟨e₁, he₁⟩ := h12
  obtain ⟨e₂, he₂⟩ := h23
  refine ⟨e₁.trans e₂, fun k hk w₁ w₁' hw => ?_⟩
  have hmid : (e₁ w₁' : V) = ρ.act k (e₁ w₁).1 := he₁ k hk w₁ w₁' hw
  exact he₂ k hk (e₁ w₁) (e₁ w₁') hmid

lemma actionKer_eq_of_isEquiv {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (heq : ρ.IsEquiv K W₁ W₂) :
    ρ.actionKer K W₁ = ρ.actionKer K W₂ := by
  obtain ⟨e, he⟩ := heq
  ext k
  simp only [actionKer, Subgroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₂ hw₂ => ?_⟩
    let w₁ : W₁ := e.symm ⟨w₂, hw₂⟩
    have hfix : ρ.act k w₁.1 = w₁.1 := hact w₁.1 w₁.2
    have h1 := he k hk w₁ w₁ hfix.symm
    have hew : (e w₁ : V) = w₂ := by simp [w₁]
    rw [hew] at h1
    exact h1.symm
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₁ hw₁ => ?_⟩
    let u : W₁ := ⟨w₁, hw₁⟩
    let u' : W₁ := ⟨ρ.act k w₁, hW₁ k hk w₁ hw₁⟩
    have h1 := he k hk u u' rfl
    have h2 : ρ.act k (e u).1 = (e u).1 := hact (e u).1 (e u).2
    have h3 : e u' = e u := Subtype.ext (h1.trans h2)
    have h4 : u' = u := e.injective h3
    exact congrArg Subtype.val h4

/-- Maschke's theorem for `K`-invariant subspaces when `p ∤ |K|`. -/
lemma maschke {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {U W : Submodule (ZMod p) V} (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) (hUW : U ≤ W) :
    ∃ U' ≤ W, ρ.IsInv K U' ∧ U ⊔ U' = W ∧ U ⊓ U' = ⊥ := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let U0 : Submodule (ZMod p) W := U.comap W.subtype
  obtain ⟨Q0, hQ0⟩ := Submodule.exists_isCompl U0
  let projW : W →ₗ[ZMod p] W := U0.subtype.comp (Submodule.linearProjOfIsCompl U0 Q0 hQ0)
  have hproj_mem : ∀ w : W, (projW w : V) ∈ U := fun w =>
    (Submodule.linearProjOfIsCompl U0 Q0 hQ0 w).2
  have hproj_id : ∀ u : W, (u : V) ∈ U → projW u = u := by
    intro u hu
    change (U0.subtype (Submodule.linearProjOfIsCompl U0 Q0 hQ0 u)) = u
    have hu0 : u ∈ U0 := hu
    have h1 : Submodule.linearProjOfIsCompl U0 Q0 hQ0 u = ⟨u, hu0⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hQ0 ⟨u, hu0⟩
    rw [h1]; rfl
  let actW : K → (W →ₗ[ZMod p] W) := fun k =>
    { toFun := fun w => ⟨ρ.act k.1 w.1, hW k.1 k.2 w.1 w.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
  have hactW_mul : ∀ k₁ k₂ : K, ∀ w : W, actW (k₁ * k₂) w = actW k₁ (actW k₂ w) :=
    fun k₁ k₂ w => Subtype.ext (ρ.act_mul_apply k₁.1 k₂.1 w.1)
  have hactW_inv : ∀ k : K, ∀ w : W, actW k (actW k⁻¹ w) = w :=
    fun k w => Subtype.ext (ρ.act_act_inv k.1 w.1)
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let avg : W →ₗ[ZMod p] W := c • ∑ k : K, (actW k).comp (projW.comp (actW k⁻¹))
  have havg_apply : ∀ w : W, avg w = c • ∑ k : K, actW k (projW (actW k⁻¹ w)) := fun w => by
    simp [avg]
  have havg_mem : ∀ w : W, (avg w : V) ∈ U := by
    intro w
    rw [havg_apply, Submodule.coe_smul_of_tower]
    refine U.smul_mem c ?_
    rw [AddSubmonoidClass.coe_finset_sum]
    exact U.sum_mem (fun k _ => hU k.1 k.2 _ (hproj_mem _))
  have havg_id : ∀ u : W, (u : V) ∈ U → avg u = u := by
    intro u hu
    have hterm : ∀ k : K, actW k (projW (actW k⁻¹ u)) = u := by
      intro k
      have h1 : (actW k⁻¹ u : V) ∈ U := hU k⁻¹.1 k⁻¹.2 u.1 hu
      rw [hproj_id _ h1, hactW_inv]
    rw [havg_apply]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have havg_equiv : ∀ k₀ : K, ∀ w : W, avg (actW k₀ w) = actW k₀ (avg w) := by
    intro k₀ w
    rw [havg_apply, havg_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k₀⁻¹) _ _ (fun k => ?_)
    change actW k (projW (actW k⁻¹ (actW k₀ w))) =
      actW k₀ (actW (k₀⁻¹ * k) (projW (actW (k₀⁻¹ * k)⁻¹ w)))
    rw [← hactW_mul, ← hactW_mul, mul_inv_cancel_left]
    congr 2
    rw [mul_inv_rev, inv_inv]
  let U' : Submodule (ZMod p) V := (LinearMap.ker avg).map W.subtype
  refine ⟨U', ?_, ?_, ?_, ?_⟩
  · rintro v ⟨w, -, rfl⟩
    exact w.2
  · intro k hk v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨actW ⟨k, hk⟩ w, ?_, rfl⟩
    change avg (actW ⟨k, hk⟩ w) = 0
    have hw0 : avg w = 0 := hw
    rw [havg_equiv ⟨k, hk⟩ w, hw0, map_zero]
  · refine le_antisymm (sup_le hUW (by rintro v ⟨w, -, rfl⟩; exact w.2)) ?_
    intro v hv
    let w : W := ⟨v, hv⟩
    have h1 : (avg w : V) ∈ U := havg_mem w
    have h2 : (w - avg w : V) ∈ U' := by
      refine ⟨w - avg w, ?_, rfl⟩
      change avg (w - avg w) = 0
      rw [map_sub, havg_id (avg w) (havg_mem w), sub_self]
    have hsum : (avg w : V) + (w - avg w : V) = v := by simp [w]
    rw [← hsum]
    exact Submodule.add_mem_sup h1 h2
  · rw [eq_bot_iff]
    intro v ⟨hvU, hvU'⟩
    rcases hvU' with ⟨w, hw, rfl⟩
    have hw0 : avg w = 0 := hw
    have hid := havg_id w hvU
    rw [hw0] at hid
    exact Submodule.mem_bot (ZMod p) |>.mpr (congrArg Subtype.val hid.symm)

/-- Every `K`-invariant subspace decomposes as an independent finite direct sum of irreducibles. -/
lemma exists_irred_decomp {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    (W : Submodule (ZMod p) V) (hW : ρ.IsInv K W) :
    ∃ (m : ℕ) (U : Fin m → Submodule (ZMod p) V),
      (∀ i, ρ.IsIrred K (U i)) ∧ (⨆ i, U i) = W ∧ iSupIndep U := by
  classical
  -- A maximal independent family spans W. Otherwise its invariant
  -- complement contains a minimal nonzero invariant subspace.
  letI : Finite (Submodule (ZMod p) V) := Finite.of_injective _ SetLike.coe_injective
  let ok := fun s : Finset (Submodule (ZMod p) V) =>
    s.SupIndep id ∧ ∀ X ∈ s, X ≤ W ∧ ρ.IsIrred K X
  obtain ⟨s,⟨ind,good⟩,maximal⟩ := exists_maximal_of_wellFoundedGT ok
    ⟨∅,Finset.supIndep_empty id,by simp⟩
  let B := s.sup id
  have hB : B ≤ W := Finset.sup_le fun X h => (good X h).1
  have inv : ρ.IsInv K B := by
    rw [show B = ⨆ X : s, X.val by simp [B,Finset.sup_eq_iSup,iSup_subtype]]
    exact ρ.isInv_iSup (U:=fun X : s => X.val) fun X => (good X.val X.property).2.2.1
  have full : B = W := by
    by_contra fail
    obtain ⟨D,dw,di,sd,meet⟩ := ρ.maschke hcop inv hW hB
    have dn : D ≠ ⊥ := fun e => fail (by simpa [e] using sd)
    obtain ⟨X,xd,⟨xi,xn⟩,minimal⟩ := exists_minimal_le_of_wellFoundedLT
      (fun X => ρ.IsInv K X ∧ X ≠ ⊥) D ⟨di,dn⟩
    have irr : ρ.IsIrred K X :=
      ⟨xn,xi,fun Y yx yi => or_iff_not_imp_left.mpr fun yn => le_antisymm yx (minimal ⟨yi,yn⟩ yx)⟩
    have dis : Disjoint X B := (disjoint_iff.mpr meet).symm.mono_left xd
    have ok' : ok (insert X s) := by
      refine ⟨ind.insert dis,?_⟩
      simpa only [Finset.forall_mem_insert] using And.intro (And.intro (xd.trans dw) irr) good
    have mem := maximal ok' (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
    exact xn (dis.eq_bot_of_le (Finset.le_sup (f := id) mem))
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨_, fun i => (e i).val,fun i => (good _ (e i).property).2, ?_,ind.independent.comp e.injective⟩
  rw [← full]
  refine le_antisymm (iSup_le fun i => Finset.le_sup (f := id) (e i).2) ?_
  refine Finset.sup_le fun X h => ?_
  simpa using (le_iSup (fun i => (e i).val) (e.symm ⟨X,h⟩))

/-- To separate the summands it suffices to take one maximal invariant
subspace missing their span. Every summand surviving in the quotient maps
isomorphically onto the same image. At most one can survive, contradicting
the zero sum there. The summands need not be given as a direct sum. -/
lemma cyclic_gen_distinct_irred {K : Subgroup G} {ι : Type*} [Fintype ι]
    (U : ι → Submodule (ZMod p) V)
    (hirr : ∀ i, ρ.IsIrred K (U i))
    (hnoniso : ∀ i j, i ≠ j → ¬ ρ.IsEquiv K (U i) (U j))
    (w : ι → V) (hw_mem : ∀ i, w i ∈ U i) (hw_ne : ∀ i, w i ≠ 0)
    (M : Submodule (ZMod p) V) (hMinv : ρ.IsInv K M) (hsum : (∑ i, w i) ∈ M) :
    (⨆ i, U i) ≤ M := by
  classical
  let S := ⨆ i, U i
  by_contra bad
  obtain ⟨N, hMN, ⟨hN,miss⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun X => ρ.IsInv K X ∧ ¬S ≤ X) M ⟨hMinv,bad⟩
  have dis (i) (h : ¬ U i ≤ N) : U i ⊓ N = ⊥ :=
    ((hirr i).2.2 _ inf_le_left (ρ.isInv_inf (hirr i).2.1 hN)).resolve_right
      (fun e => h (e ▸ inf_le_right : U i ≤ N))
  let A := S.map N.mkQ
  let q (i) : U i →ₗ[ZMod p] A :=
    (N.mkQ.comp (U i).subtype).codRestrict A fun x => ⟨x,le_iSup U i x.2,rfl⟩
  have iso (i) (hi : ¬ U i ≤ N) : Function.Bijective (q i) := by
    have covers : S ≤ N ⊔ U i := by
      by_contra hm
      exact hi (le_sup_right.trans (hmax ⟨ρ.isInv_sup hN (hirr i).2.1,hm⟩ le_sup_left))
    constructor
    · intro x y h
      have hv : x.val - y.val ∈ U i ⊓ N :=
        ⟨(U i).sub_mem x.2 y.2,(Submodule.Quotient.eq N).mp (congrArg Subtype.val h)⟩
      rw [dis i hi,Submodule.mem_bot] at hv
      exact Subtype.ext (sub_eq_zero.mp hv)
    · rintro ⟨_,x,hx,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (covers hx)
      refine ⟨⟨v,hv⟩,Subtype.ext ?_⟩
      change N.mkQ v = N.mkQ (u + v)
      rw [map_add,show N.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hu,zero_add]
  obtain ⟨i,hi⟩ := not_forall.mp (mt iSup_le miss : ¬ ∀ i, U i ≤ N)
  have rest (j) (jne : j ≠ i) : U j ≤ N := by
    by_contra hj
    apply hnoniso j i jne
    let ei := LinearEquiv.ofBijective (q i) (iso i hi)
    let ej := LinearEquiv.ofBijective (q j) (iso j hj)
    let e := ej.trans ei.symm
    have rep (x : U j) : (e x).val - x.val ∈ N :=
      (Submodule.Quotient.eq N).mp (congrArg Subtype.val (ei.apply_symm_apply (ej x)))
    refine ⟨e, fun k hk x y hy => ?_⟩
    have hm := N.sub_mem (rep y) (hN k hk _ (rep x))
    rw [hy,map_sub,sub_sub_sub_cancel_right] at hm
    apply sub_eq_zero.mp
    have hv : (e y).val - ρ.act k (e x).val ∈ U i ⊓ N :=
      ⟨(U i).sub_mem (e y).2 ((hirr i).2.1 k hk _ (e x).2),hm⟩
    rwa [dis i hi,Submodule.mem_bot] at hv
  have ht := N.sub_mem (hMN hsum) (N.sum_mem (t := Finset.univ.erase i)
    fun j h => rest j (Finset.mem_erase.mp h).1 (hw_mem j))
  rw [← Finset.add_sum_erase _ w (Finset.mem_univ i),add_sub_cancel_right] at ht
  have hv : w i ∈ U i ⊓ N := ⟨hw_mem i,ht⟩
  rw [dis i hi,Submodule.mem_bot] at hv
  exact hw_ne i hv

def kSpan (K : Subgroup G) (X : Finset V) : Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v : V | ∃ k ∈ K, ∃ x ∈ X, v = ρ.act k x}

lemma isInv_kSpan (K : Subgroup G) (X : Finset V) : ρ.IsInv K (ρ.kSpan K X) := by
  intro k hk v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k', hk', x, hx, rfl⟩
    refine Submodule.subset_span ⟨k * k', K.mul_mem hk hk', x, hx, ?_⟩
    rw [ρ.act_mul_apply]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma mem_kSpan_of_mem (K : Subgroup G) {X : Finset V} {x : V} (hx : x ∈ X) :
    x ∈ ρ.kSpan K X := by
  refine Submodule.subset_span ⟨1, K.one_mem, x, hx, ?_⟩
  rw [ρ.act_one]; rfl

/-- Iterative kernel descent. -/
lemma iterative_kernel_descent {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {M_bound T : ℕ} (hT : 1 ≤ T)
    (hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) V, ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M_bound) :
    ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
      K_star ≤ K ∧ (∀ y ∈ Y, y ∈ K) ∧
      Y.card ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) / T) * Nat.log 2 M_bound ∧
      K_star ⊔ Subgroup.closure (Y : Set G) = K ∧
      X.card ≤ T ∧
      ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  suffices ∀ d : ℕ, ∀ K₀ ≤ K,
      Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) - Module.finrank (ZMod p) (ρ.fixedSubspace K₀) ≤ d →
      ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
        K_star ≤ K₀ ∧ (∀ y ∈ Y, y ∈ K₀) ∧
        Y.card ≤ (d / T) * Nat.log 2 M_bound ∧
        K_star ⊔ Subgroup.closure (Y : Set G) = K₀ ∧
        X.card ≤ T ∧
        ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ by
    exact this _ K le_rfl (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K₀ hK₀K hd
    have hcop₀ : Nat.Coprime p (Nat.card K₀) :=
      hcop.coprime_dvd_right (Subgroup.card_dvd_of_le hK₀K)
    obtain ⟨W_plus, -, hW_inv, hW_sup, hW_inf⟩ :=
      ρ.maschke hcop₀ (ρ.isInv_fixedSubspace K₀) (ρ.isInv_top K₀) le_top
    obtain ⟨m, U, hUirr, hUsup, hUind⟩ := ρ.exists_irred_decomp hcop₀ W_plus hW_inv
    by_cases hbig : ∃ i₀ : Fin m, T ≤ (Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)).card
    · obtain ⟨i₀, hi₀⟩ := hbig
      let C₀ : Finset (Fin m) := Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)
      have hTC₀ : T ≤ C₀.card := hi₀
      let K₁ : Subgroup G := ρ.actionKer K₀ (U i₀)
      have hK₁le : K₁ ≤ K₀ := ρ.actionKer_le K₀ (U i₀)
      have hfix_le : ρ.fixedSubspace K₀ ⊔ (⨆ i ∈ C₀, U i) ≤ ρ.fixedSubspace K₁ := by
        refine sup_le ?_ ?_
        · intro v hv k hk
          exact hv k (hK₁le hk)
        · refine iSup₂_le fun i hi v hv k hk => ?_
          have heq : ρ.IsEquiv K₀ (U i₀) (U i) := (Finset.mem_filter.mp hi).2
          have hker_eq := ρ.actionKer_eq_of_isEquiv (hUirr i₀).2.1 heq
          have hk' : k ∈ ρ.actionKer K₀ (U i) := hker_eq ▸ hk
          exact hk'.2 v hv
      have hdim_C₀ : C₀.card ≤ Module.finrank (ZMod p) (⨆ i ∈ C₀, U i : Submodule (ZMod p) V) := by
        have hstep : ∀ S : Finset (Fin m),
            S.card ≤ Module.finrank (ZMod p) (⨆ i ∈ S, U i : Submodule (ZMod p) V) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.card_insert_of_notMem ha]
            have hsup_eq : (⨆ i ∈ insert a S, U i) = U a ⊔ (⨆ i ∈ S, U i) := by
              apply le_antisymm
              · refine iSup₂_le fun i hi => ?_
                rcases Finset.mem_insert.mp hi with rfl | hiS
                · exact le_sup_left
                · exact (le_iSup₂ (f := fun j (_ : j ∈ S) => U j) i hiS).trans le_sup_right
              · exact sup_le (le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) a (Finset.mem_insert_self a S))
                  (iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) i (Finset.mem_insert_of_mem hi))
            rw [hsup_eq]
            have hdisj_a : Disjoint (U a) (⨆ i ∈ S, U i) := by
              have h1 := iSupIndep_def.mp hUind a
              refine h1.mono_right (iSup₂_le fun j hj => ?_)
              exact le_iSup_of_le j (le_iSup_of_le (fun heq => ha (heq ▸ hj)) le_rfl)
            have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ S, U i)
            rw [disjoint_iff.mp hdisj_a, finrank_bot, add_zero] at hdim_add
            have hpos_a : 1 ≤ Module.finrank (ZMod p) (U a) := by
              by_contra h0
              have h0' : Module.finrank (ZMod p) (U a) = 0 := by omega
              exact (hUirr a).1 (Submodule.finrank_eq_zero.mp h0')
            omega
        exact hstep C₀
      have hdisj_fix : Disjoint (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i) := by
        have hleW : (⨆ i ∈ C₀, U i) ≤ W_plus := by
          rw [← hUsup]; exact iSup₂_le fun i _ => le_iSup U i
        rw [disjoint_iff]
        exact le_bot_iff.mp ((inf_le_inf_left _ hleW).trans hW_inf.le)
      have hdim_fix1 : Module.finrank (ZMod p) (ρ.fixedSubspace K₀) + T ≤
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i)
        rw [disjoint_iff.mp hdisj_fix, finrank_bot, add_zero] at h1
        have h2 := Submodule.finrank_mono hfix_le
        omega
      obtain ⟨Y₀, hY₀card, hY₀eq⟩ := exists_finset_sup_closure_eq_top (K₁.subgroupOf K₀)
      have hidx_le : (K₁.subgroupOf K₀).index ≤ M_bound := hker_bound K₀ hK₀K (U i₀) (hUirr i₀)
      have hY₀log : Y₀.card ≤ Nat.log 2 M_bound := hY₀card.trans (Nat.log_mono_right hidx_le)
      let Y_step : Finset G := Y₀.image Subtype.val
      have hY_step_card : Y_step.card ≤ Nat.log 2 M_bound := Finset.card_image_le.trans hY₀log
      have hY_step_mem : ∀ y ∈ Y_step, y ∈ K₀ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        exact z.2
      have hK₁_sup : K₁ ⊔ Subgroup.closure (Y_step : Set G) = K₀ := by
        apply le_antisymm
        · exact sup_le hK₁le ((Subgroup.closure_le K₀).mpr fun y hy => hY_step_mem y hy)
        · intro g hg
          have hmem : (⟨g, hg⟩ : K₀) ∈ K₁.subgroupOf K₀ ⊔ Subgroup.closure (Y₀ : Set K₀) := by
            rw [hY₀eq]; trivial
          have hmap := Subgroup.mem_map_of_mem K₀.subtype hmem
          rw [Subgroup.map_sup, MonoidHom.map_closure] at hmap
          have hsub_map : (K₁.subgroupOf K₀).map K₀.subtype = K₁ := by
            ext x
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hK₁le hx⟩, hx, rfl⟩⟩
          rw [hsub_map] at hmap
          simpa [Y_step, Finset.coe_image] using hmap
      have hd_pos : T ≤ d := by
        have hle_top := Submodule.finrank_mono (le_top : ρ.fixedSubspace K₁ ≤ ⊤)
        omega
      have hlt_d : d - T < d := by omega
      have hd₁ : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) -
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) ≤ d - T := by omega
      obtain ⟨K_star, Y_rest, X, hKs_le, hYr_mem, hYr_card, hYr_eq, hXcard, hXspan⟩ :=
        ih (d - T) hlt_d K₁ (hK₁le.trans hK₀K) hd₁
      refine ⟨K_star, Y_rest ∪ Y_step, X, hKs_le.trans hK₁le, ?_, ?_, ?_, hXcard, hXspan⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with h1 | h2
        · exact hK₁le (hYr_mem y h1)
        · exact hY_step_mem y h2
      · have hdiv_eq : (d - T) / T + 1 = d / T := by
          have := Nat.div_eq_sub_div (by omega : 0 < T) hd_pos
          omega
        calc (Y_rest ∪ Y_step).card ≤ Y_rest.card + Y_step.card := Finset.card_union_le _ _
          _ ≤ ((d - T) / T) * Nat.log 2 M_bound + Nat.log 2 M_bound := add_le_add hYr_card hY_step_card
          _ = ((d - T) / T + 1) * Nat.log 2 M_bound := by ring
          _ = (d / T) * Nat.log 2 M_bound := by rw [hdiv_eq]
      · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc, hYr_eq, hK₁_sup]
    · push Not at hbig
      let cls (i : Fin m) : Finset (Fin m) :=
        Finset.univ.filter fun j => ρ.IsEquiv K₀ (U i) (U j)
      have hcls_lt : ∀ i : Fin m, (cls i).card < T := hbig
      choose w hw_mem hw_ne using fun i => (U i).ne_bot_iff.mp (hUirr i).1
      -- Use one embedding per equivalence class, common to all its members.
      have embeds (C : Finset (Fin m)) (hc : C.card < T) : Nonempty (C ↪ Fin T) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hc.le)
      let emb (C : Finset (Fin m)) (hc : C.card < T) := (embeds C hc).some
      have unique {C D : Finset (Fin m)} {hc : C.card < T} {hd : D.card < T}
          {a : C} {b : D} (e : C = D) (h : emb C hc a = emb D hd b) : a.val = b.val := by
        subst D
        exact congrArg Subtype.val ((emb C hc).injective h)
      let pos (i : Fin m) : Fin T := emb (cls i) (hcls_lt i)
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ρ.isEquiv_refl⟩⟩
      have hpos_inj : ∀ i j : Fin m, i ≠ j → ρ.IsEquiv K₀ (U i) (U j) → pos i ≠ pos j := by
        intro i j hij heq
        have hcls_eq : cls i = cls j := by
          ext k
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ρ.isEquiv_trans (hUirr i).2.1 (ρ.isEquiv_symm (hUirr i).2.1 heq) h,
            fun h => ρ.isEquiv_trans (hUirr j).2.1 heq h⟩
        exact fun h => hij (unique (hc:=hcls_lt i) (hd:=hcls_lt j) hcls_eq h)
      let layer (t : Fin T) : Finset (Fin m) := Finset.univ.filter (fun i => pos i = t)
      let xvec (t : Fin T) : V := ∑ i ∈ layer t, w i
      let X : Finset V := Finset.univ.image xvec
      refine ⟨K₀, ∅, X, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, Nat.zero_le _,
        by simp, ?_, ?_⟩
      · calc X.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
          _ = T := by simp
      · rw [eq_top_iff, ← hW_sup]
        refine sup_le le_sup_left ?_
        rw [← hUsup]
        refine iSup_le fun i => ?_
        let t := pos i
        have hi_mem : i ∈ layer t := by simp [layer, t]
        have hsum : (∑ j : layer t, w j.val) ∈ ρ.kSpan K₀ X := by
          rw [Finset.sum_coe_sort]
          exact ρ.mem_kSpan_of_mem K₀ (Finset.mem_image_of_mem xvec (Finset.mem_univ t))
        have span := ρ.cyclic_gen_distinct_irred
          (fun j : layer t => U j.val) (fun j => hUirr j.val)
          (fun j k hjk e => hpos_inj _ _ (fun eq => hjk (Subtype.ext eq)) e
            ((Finset.mem_filter.mp j.property).2.trans (Finset.mem_filter.mp k.property).2.symm))
          (fun j => w j.val) (fun _ => hw_mem _) (fun _ => hw_ne _)
          _ (ρ.isInv_kSpan K₀ X) hsum
        exact (le_iSup (fun j : layer t => U j.val) ⟨i,hi_mem⟩).trans (span.trans le_sup_right)

end LinAction

end RepTheory

/- Section 4: Atomic Lemma (Elementary Abelian `p`-Kernel + Nilpotent Quotient) -/

lemma atomic_elem_abelian_step {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Vi : ∀ i, Subgroup (G i)) [∀ i, (Vi i).Normal]
    (hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a)
    (hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1)
    (H : Subgroup (∀ i, G i))
    (V : Subgroup H)
    (hVdef : ∀ h : H, h ∈ V ↔ ∀ i, h.1 i ∈ Vi i)
    [hVn : V.Normal]
    [Group.IsNilpotent (H ⧸ V)] :
    ∃ (A : Subgroup H) (X : Finset H),
      Group.IsNilpotent A ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  classical
  have : Finite H := Subtype.finite
  have hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := fun a ha b hb => by
    ext i; exact hVicomm i (a.1 i) ((hVdef a).mp ha i) (b.1 i) ((hVdef b).mp hb i)
  have hVexp : ∀ a ∈ V, a ^ p = 1 := fun a ha => by
    ext i
    have h1 : ((a ^ p : H).1 i) = (a.1 i) ^ p := by simp
    rw [h1, hViexp i (a.1 i) ((hVdef a).mp ha i)]
    rfl
  let Qbar : Sylow p (H ⧸ V) := Classical.arbitrary (Sylow p (H ⧸ V))
  haveI : Qbar.toSubgroup.Normal := inferInstance
  let π : H →* H ⧸ V := QuotientGroup.mk' V
  let P : Subgroup H := Qbar.toSubgroup.comap π
  haveI : P.Normal := Subgroup.Normal.comap (inferInstance : Qbar.toSubgroup.Normal) π
  have hVP : V ≤ P := fun v hv => by
    change π v ∈ Qbar.toSubgroup
    have h1 : π v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    rw [h1]
    exact Qbar.toSubgroup.one_mem
  have hV_pgroup : IsPGroup p V := by
    intro v
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact Subtype.ext (hVexp v.1 v.2)
  have hP_pgroup : IsPGroup p P := by
    rw [IsPGroup.iff_card]
    obtain ⟨kV, hkV⟩ := IsPGroup.iff_card.mp hV_pgroup
    obtain ⟨kQ, hkQ⟩ := IsPGroup.iff_card.mp Qbar.isPGroup'
    have hVsub : V.subgroupOf P ≃* V := Subgroup.subgroupOfEquivOfLe hVP
    have hquot_equiv : (P ⧸ V.subgroupOf P) ≃* Qbar.toSubgroup := by
      let f : P →* Qbar.toSubgroup :=
        { toFun := fun x => ⟨π x.1, x.2⟩
          map_one' := by ext; simp
          map_mul' := fun a b => by ext; simp }
      have hf_surj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective V q
        exact ⟨⟨h, hq⟩, rfl⟩
      have hf_ker : f.ker = V.subgroupOf P := by
        ext x
        simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
      exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hcardP : Nat.card P = Nat.card Qbar.toSubgroup * Nat.card V := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (V.subgroupOf P)
      rw [h1, Nat.card_congr hquot_equiv.toEquiv, Nat.card_congr hVsub.toEquiv]
    refine ⟨kQ + kV, ?_⟩
    rw [hcardP, hkQ, hkV, pow_add]
  have hP_idx_cop : Nat.Coprime (Nat.card P) P.index := by
    obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp hP_pgroup
    rw [hkP]
    refine Nat.Coprime.pow_left kP ?_
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  obtain ⟨K, hPK⟩ := Subgroup.exists_right_complement'_of_coprime hP_idx_cop
  have hKcard : Nat.card K = P.index := by
    have hbij : Function.Bijective (fun x : P × K => x.1.1 * x.2.1) := hPK
    have hprod : Nat.card P * Nat.card K = Nat.card H := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ hbij)
    have hidx := P.index_mul_card
    have hposP : 0 < Nat.card P := Nat.card_pos
    nlinarith
  have hKcop : Nat.Coprime p (Nat.card K) := by
    rw [hKcard]
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  have hK_nilp : Group.IsNilpotent K := by
    let fK : K →* (H ⧸ P) := (QuotientGroup.mk' P).comp K.subtype
    have hfK_inj : Function.Injective fK := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      have hkP : k.1 ∈ P := (QuotientGroup.eq_one_iff k.1).mp hk
      have hdisj : P ⊓ K = ⊥ := hPK.disjoint.eq_bot
      have hmem : k.1 ∈ P ⊓ K := ⟨hkP, k.2⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      exact Subtype.ext hmem
    have hfK_surj : Function.Surjective fK := by
      intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
      obtain ⟨⟨p0, k0⟩, hpk⟩ := hPK.2 h
      dsimp only at hpk
      refine ⟨k0, ?_⟩
      change QuotientGroup.mk' P k0.1 = QuotientGroup.mk' P h
      have hp1 : QuotientGroup.mk' P p0.1 = 1 := (QuotientGroup.eq_one_iff p0.1).mpr p0.2
      rw [← hpk, map_mul, hp1, one_mul]
    have heK : K ≃* (H ⧸ P) := MulEquiv.ofBijective fK ⟨hfK_inj, hfK_surj⟩
    have hHP_nilp : Group.IsNilpotent (H ⧸ P) := by
      let g : (H ⧸ V) →* (H ⧸ P) := QuotientGroup.map V P (MonoidHom.id H) hVP
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
        exact ⟨QuotientGroup.mk' V h, rfl⟩
      exact Group.nilpotent_of_surjective g hg_surj
    exact Group.nilpotent_of_mulEquiv heK.symm
  have hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V := by
    intro k hk x hx
    rw [← QuotientGroup.eq_one_iff (N := V)]
    change π (x⁻¹ * (k * x * k⁻¹)) = 1
    obtain ⟨kx, hkx⟩ := orderOf_eq_prime_pow_of_isPGroup hp.out Qbar.isPGroup' ⟨π x, hx⟩
    have hord_x : orderOf (π x) = p ^ kx := by
      rw [← hkx]
      exact Subgroup.orderOf_coe (⟨π x, hx⟩ : Qbar.toSubgroup)
    have hord_k_dvd : orderOf (π k) ∣ Nat.card K := by
      have h1 : orderOf (π k) ∣ orderOf (⟨k, hk⟩ : K) :=
        orderOf_map_dvd (π.comp K.subtype) ⟨k, hk⟩
      exact h1.trans (orderOf_dvd_natCard (x := (⟨k, hk⟩ : K)))
    have hcop_xk : Nat.Coprime (orderOf (π x)) (orderOf (π k)) := by
      rw [hord_x]
      exact (hKcop.coprime_dvd_right hord_k_dvd).pow_left kx
    have hcomm := commute_of_coprime_order_nilpotent hcop_xk
    simp only [map_mul, map_inv]
    calc (π x)⁻¹ * (π k * π x * (π k)⁻¹)
        = (π x)⁻¹ * (π x * π k * (π k)⁻¹) := by rw [← hcomm]
      _ = 1 := by group
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := moduleExp hexpAdd
  have hsmul (a : ZMod p) (v : Additive V) : a • v = a.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p), ZMod.natCast_zmod_val]
  have hAddFin : Finite (Additive V) := Subtype.finite
  letI : Fintype (Additive V) := Fintype.ofFinite (Additive V)
  let ρ : LinAction p H (Additive V) :=
    { act := fun g =>
        AddMonoidHom.toZModLinearMap p (MulAut.conjNormal (H := V) g).toMonoidHom.toAdditive
      act_one := by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1
        simp
      act_mul := fun g₁ g₂ => by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
          g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹
        group }
  have hρ_apply : ∀ (g : H) (v : Additive V),
      (Additive.toMul (ρ.act g v)).1 = g * (Additive.toMul v).1 * g⁻¹ := fun _ _ => rfl
  have hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) (Additive V), ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M := by
    intro K' _ W hWirr
    obtain ⟨v0,hv0W,hv0ne⟩ := W.ne_bot_iff.mp hWirr.1
    have hex_coord : ∃ i : Fin n, (Additive.toMul v0).1.1 i ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hv0ne
      change v0 = Additive.ofMul 1
      have h1 : Additive.toMul v0 = 1 := Subtype.ext (Subtype.ext (funext hall))
      simpa using congrArg Additive.ofMul h1
    obtain ⟨i0, hi0⟩ := hex_coord
    let ker_i0 : Submodule (ZMod p) (Additive V) :=
      { carrier := {v : Additive V | (Additive.toMul v).1.1 i0 = 1}
        add_mem' := fun {a b} ha hb => by
          change (Additive.toMul a).1.1 i0 * (Additive.toMul b).1.1 i0 = 1
          rw [ha, hb, mul_one]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha => by
          rw [Set.mem_setOf_eq, hsmul]
          have hpow : (Additive.toMul (c.val • a)).1.1 i0 = ((Additive.toMul a).1.1 i0) ^ c.val := by
            have h1 : Additive.toMul (c.val • a) = (Additive.toMul a) ^ c.val := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow, ha, one_pow] }
    have hker_inv : ρ.IsInv K' ker_i0 := by
      intro k _ v hv
      change (Additive.toMul (ρ.act k v)).1.1 i0 = 1
      rw [hρ_apply]
      have hhv : (Additive.toMul v).1.1 i0 = 1 := hv
      simp [hhv]
    have hinf_bot : W ⊓ ker_i0 = ⊥ := by
      rcases hWirr.2.2 (W ⊓ ker_i0) inf_le_left (ρ.isInv_inf hWirr.2.1 hker_inv) with h0 | h1
      · exact h0
      · exfalso
        have hv0ker : v0 ∈ W ⊓ ker_i0 := h1.symm ▸ hv0W
        exact hi0 hv0ker.2
    let proj_i0 : K' →* G i0 := (Pi.evalMonoidHom G i0).comp (H.subtype.comp K'.subtype)
    have hker_le : proj_i0.ker ≤ (ρ.actionKer K' W).subgroupOf K' := by
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      refine ⟨k.2, fun w hw => ?_⟩
      have hdiff_in_W : ρ.act k.1 w - w ∈ W := W.sub_mem (hWirr.2.1 k.1 k.2 w hw) hw
      have hdiff_in_ker : ρ.act k.1 w - w ∈ ker_i0 := by
        change (Additive.toMul (ρ.act k.1 w - w)).1.1 i0 = 1
        have hsub : Additive.toMul (ρ.act k.1 w - w) = Additive.toMul (ρ.act k.1 w) / Additive.toMul w :=
          toMul_sub _ _
        rw [hsub, div_eq_mul_inv]
        have hki : k.1.1 i0 = 1 := hk
        simp [hρ_apply, hki]
      have h0 : ρ.act k.1 w - w = 0 :=
        (Submodule.mem_bot (ZMod p)).mp (hinf_bot ▸ ⟨hdiff_in_W, hdiff_in_ker⟩)
      exact sub_eq_zero.mp h0
    have hidx_le_ker : ((ρ.actionKer K' W).subgroupOf K').index ≤ proj_i0.ker.index :=
      Subgroup.index_antitone hker_le
    have hker_idx_eq : proj_i0.ker.index = Nat.card proj_i0.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange proj_i0).toEquiv
    calc ((ρ.actionKer K' W).subgroupOf K').index
        ≤ proj_i0.ker.index := hidx_le_ker
      _ = Nat.card proj_i0.range := hker_idx_eq
      _ ≤ Nat.card (G i0) := Subgroup.card_le_card_group _
      _ ≤ M := hGcard i0
  have : Module.Finite (ZMod p) (Additive V) := Module.Finite.of_finite
  have hfinrank_V : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) ≤
      n * (Nat.log 2 M + 1) := by
    have hcard_eq : Nat.card (Additive V) = p ^ Module.finrank (ZMod p) (Additive V) := by
      rw [Nat.card_eq_fintype_card]
      simpa [ZMod.card p] using Module.card_eq_pow_finrank (K := ZMod p) (V := Additive V)
    have hcard_V_le : Nat.card (Additive V) ≤ M ^ n := by
      have h1 : Nat.card (Additive V) = Nat.card V := rfl
      rw [h1]
      have h2 : Nat.card V ≤ Nat.card H := Subgroup.card_le_card_group V
      have h3 : Nat.card H ≤ Nat.card (∀ i : Fin n, G i) := Subgroup.card_le_card_group H
      have h4 : Nat.card (∀ i : Fin n, G i) ≤ M ^ n := by
        rw [Nat.card_pi]
        calc ∏ i : Fin n, Nat.card (G i) ≤ ∏ _i : Fin n, M :=
              Finset.prod_le_prod' (fun i _ => hGcard i)
          _ = M ^ n := by simp
      exact h2.trans (h3.trans h4)
    have hM_le : M ≤ 2 ^ (Nat.log 2 M + 1) := (Nat.lt_pow_succ_log_self (by norm_num) M).le
    have h2pow : 2 ^ Module.finrank (ZMod p) (Additive V) ≤ 2 ^ (n * (Nat.log 2 M + 1)) := by
      calc 2 ^ Module.finrank (ZMod p) (Additive V)
          ≤ p ^ Module.finrank (ZMod p) (Additive V) :=
            Nat.pow_le_pow_left hp.out.two_le _
        _ = Nat.card (Additive V) := hcard_eq.symm
        _ ≤ M ^ n := hcard_V_le
        _ ≤ (2 ^ (Nat.log 2 M + 1)) ^ n := Nat.pow_le_pow_left hM_le n
        _ = 2 ^ (n * (Nat.log 2 M + 1)) := by rw [← pow_mul, mul_comm]
    have hle_fr : Module.finrank (ZMod p) (Additive V) ≤ n * (Nat.log 2 M + 1) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
    simpa [finrank_top] using hle_fr
  let T : ℕ := Nat.sqrt n + 1
  obtain ⟨K_star, Y, X_add, hKs_le, hY_mem, hY_card, hY_eq, hX_card, hX_span⟩ :=
    ρ.iterative_kernel_descent hKcop (by omega : 1 ≤ T) hker_bound
  have hdiv_bound : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T ≤
      (Nat.log 2 M + 1) * (Nat.sqrt n + 1) := by
    have hn_le : n ≤ T * T := (Nat.lt_succ_sqrt n).le
    calc Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T
        ≤ (n * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right hfinrank_V
      _ ≤ (T * T * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right (Nat.mul_le_mul_right _ hn_le)
      _ = ((Nat.log 2 M + 1) * T * T) / T := by ring_nf
      _ = (Nat.log 2 M + 1) * T := Nat.mul_div_cancel _ (by omega)
  let CP : Subgroup H :=
    { carrier := {x : H | x ∈ P ∧ ∀ k ∈ K_star, k * x * k⁻¹ = x}
      mul_mem' := fun {a b} ha hb => ⟨P.mul_mem ha.1 hb.1, fun k hk => by
        calc k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
          _ = a * b := by rw [ha.2 k hk, hb.2 k hk]⟩
      one_mem' := ⟨P.one_mem, fun k _ => by group⟩
      inv_mem' := fun {a} ha => ⟨P.inv_mem ha.1, fun k hk => by
        calc k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [ha.2 k hk]⟩ }
  have hCP_le_P : CP ≤ P := fun _ h => h.1
  have hCP_pgroup : IsPGroup p CP := fun x => by
    obtain ⟨k, hk⟩ := hP_pgroup ⟨x.1, x.2.1⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  have : Group.IsNilpotent CP := hCP_pgroup.isNilpotent
  have : Group.IsNilpotent K_star := by
    have : Group.IsNilpotent (K_star.subgroupOf K) := inferInstance
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hKs_le)
  let A : Subgroup H := CP ⊔ K_star
  have hA_nilp : Group.IsNilpotent A :=
    isNilpotent_sup_of_commute CP K_star (fun a ha b hb => by
      have h1 := ha.2 b hb
      calc a * b = (b * a * b⁻¹) * b := by rw [h1]
        _ = b * a := by group)
  let X_V : Finset H := X_add.image (fun v => (Additive.toMul v).1)
  refine ⟨A, Y ∪ X_V, hA_nilp, ?_, ?_⟩
  · calc (Y ∪ X_V).card ≤ Y.card + X_V.card := Finset.card_union_le _ _
      _ ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T) * Nat.log 2 M +
          X_add.card := add_le_add hY_card Finset.card_image_le
      _ ≤ ((Nat.log 2 M + 1) * T) * Nat.log 2 M + T :=
          add_le_add (Nat.mul_le_mul_right _ hdiv_bound) hX_card
      _ = ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * T := by ring
  · let L : Subgroup H := A ⊔ Subgroup.closure ((Y ∪ X_V : Finset H) : Set H)
    have hCP_le_L : CP ≤ L := le_sup_left.trans le_sup_left
    have hKs_le_L : K_star ≤ L := le_sup_right.trans le_sup_left
    have hY_le_L : Subgroup.closure (Y : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)).trans le_sup_right
    have hXV_le_L : Subgroup.closure (X_V : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_right)).trans le_sup_right
    have hK_le_L : K ≤ L := hY_eq ▸ sup_le hKs_le_L hY_le_L
    have hV_le_L : V ≤ L := by
      intro v hv
      have hv_top : Additive.ofMul (⟨v, hv⟩ : V) ∈ ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X_add := by
        rw [hX_span]; trivial
      rw [Submodule.mem_sup] at hv_top
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := hv_top
      have hu₁_L : (Additive.toMul u₁).1 ∈ L := by
        refine hCP_le_L ⟨hVP (Additive.toMul u₁).2, fun k hk => ?_⟩
        have hfix := hu₁ k hk
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hfix
        rw [hρ_apply] at h1
        exact h1
      have hu₂_L : ∀ z ∈ ρ.kSpan K_star X_add, (Additive.toMul z).1 ∈ L := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨k, hk, x, hx, rfl⟩
          have hx_in : (Additive.toMul x).1 ∈ L :=
            hXV_le_L (subset_closure (Finset.mem_image_of_mem _ hx))
          have hk_in : k ∈ L := hKs_le_L hk
          rw [hρ_apply]
          exact L.mul_mem (L.mul_mem hk_in hx_in) (L.inv_mem hk_in)
        | zero => exact L.one_mem
        | add a b _ _ ha hb =>
          have hadd : (Additive.toMul (a + b)).1 = (Additive.toMul a).1 * (Additive.toMul b).1 := rfl
          rw [hadd]
          exact L.mul_mem ha hb
        | smul c a _ ha =>
          rw [hsmul]
          have hpow : (Additive.toMul (c.val • a)).1 = (Additive.toMul a).1 ^ c.val := by
            have h1 := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow]
          exact L.pow_mem ha c.val
      have hmul : (Additive.toMul u₁).1 * (Additive.toMul u₂).1 = v := by
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hu_sum
        simpa using h1
      rw [← hmul]
      exact L.mul_mem hu₁_L (hu₂_L u₂ hu₂)
    have hKs_cop : Nat.Coprime p (Nat.card K_star) :=
      hKcop.coprime_dvd_right (Subgroup.card_dvd_of_le hKs_le)
    have hP_le_L : P ≤ L := by
      intro x hx
      obtain ⟨w, hwV, hfix⟩ := coprime_lift_centralizer V P K_star hVcomm hVexp hKs_cop
        (fun k hk => hKP k (hKs_le hk)) x hx
      have hxw_CP : x * w ∈ CP := ⟨P.mul_mem hx (hVP hwV), hfix⟩
      have hxw_L : x * w ∈ L := hCP_le_L hxw_CP
      have hw_L : w ∈ L := hV_le_L hwV
      have heq : (x * w) * w⁻¹ = x := by group
      rw [← heq]
      exact L.mul_mem hxw_L (L.inv_mem hw_L)
    rw [eq_top_iff, ← Subgroup.IsComplement'.sup_eq_top hPK]
    exact sup_le hP_le_L hK_le_L

/- Section 5: Abelian Normal Subgroup Lemma (Prime-Power Peeling) -/

def powSubgroup {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : Subgroup G where
  carrier := {x : G | ∃ y ∈ N, y ^ p = x}
  mul_mem' := fun {a b} ⟨y₁, hy₁, hy₁eq⟩ ⟨y₂, hy₂, hy₂eq⟩ =>
    ⟨y₁ * y₂, N.mul_mem hy₁ hy₂, by
      rw [← hy₁eq, ← hy₂eq]
      exact Commute.mul_pow (hcomm y₁ hy₁ y₂ hy₂) p⟩
  one_mem' := ⟨1, N.one_mem, one_pow p⟩
  inv_mem' := fun {a} ⟨y, hy, hyeq⟩ => ⟨y⁻¹, N.inv_mem hy, by rw [inv_pow, hyeq]⟩

lemma powSubgroup_le {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : powSubgroup N p hcomm ≤ N := by
  rintro x ⟨y, hy, rfl⟩
  exact N.pow_mem hy p

lemma powSubgroup_normal {G : Type*} [Group G] (N : Subgroup G) [hNn : N.Normal] (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : (powSubgroup N p hcomm).Normal where
  conj_mem := fun a ⟨y, hy, hyeq⟩ g =>
    ⟨g * y * g⁻¹, hNn.conj_mem y hy g, by rw [conj_pow, hyeq]⟩

lemma card_powSubgroup_lt {G : Type*} [Group G] [Finite G] (N : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hdvd : p ∣ Nat.card N) :
    Nat.card (powSubgroup N p hcomm) < Nat.card N := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype N := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let f : N →* powSubgroup N p hcomm :=
    { toFun := fun a => ⟨a.1 ^ p, ⟨a.1, a.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        exact Commute.mul_pow (hcomm a.1 a.2 b.1 b.2) p }
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hcard_eq : Nat.card N = Nat.card (powSubgroup N p hcomm) * Nat.card f.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [h1, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv]
  have hy_ker : y ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change y.1 ^ p = 1
    have h1 : y ^ p = 1 := by rw [← hy_ord]; exact pow_orderOf_eq_one y
    exact congrArg Subtype.val h1
  have hy_ne1 : y ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hy_ord
    exact hp.ne_one hy_ord.symm
  have hker_ge2 : 2 ≤ Nat.card f.ker := by
    have h1_mem : (1 : N) ∈ f.ker := f.ker.one_mem
    let e : Fin 2 → f.ker := ![⟨1, h1_mem⟩, ⟨y, hy_ker⟩]
    have hinj : Function.Injective e := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [e, hy_ne1.symm]
    simpa using Nat.card_le_card_of_injective e hinj
  have hpos : 0 < Nat.card (powSubgroup N p hcomm) := Nat.card_pos
  nlinarith

lemma peel_one_prime {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Ni : ∀ i, Subgroup (G i)) [hNin : ∀ i, (Ni i).Normal]
    (hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a)
    (H : Subgroup (∀ i, G i))
    (N : Subgroup H)
    (hNdef : ∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i)
    [N.Normal]
    [Group.IsNilpotent (H ⧸ N)] :
    let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
    ∃ (H' : Subgroup (∀ i, G i)) (X : Finset H),
      H' ≤ H ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ ∧
      ∃ (K' : Subgroup H') (_ : K'.Normal),
        (∀ h : H', h ∈ K' ↔ ∀ i, h.1 i ∈ Ki i) ∧
        Group.IsNilpotent (H' ⧸ K') := by
  classical
  let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
  have hKin : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
  letI : ∀ i, (Ki i).Normal := hKin
  let Gbar : Fin n → Type _ := fun i => G i ⧸ Ki i
  let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ki i)
  let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
  let Hbar : Subgroup (∀ i, Gbar i) := H.map q
  let Vi : ∀ i, Subgroup (Gbar i) := fun i => (Ni i).map (q_i i)
  have hVin : ∀ i, (Vi i).Normal := fun i =>
    Subgroup.Normal.map (hNin i) (q_i i) (QuotientGroup.mk'_surjective (Ki i))
  letI : ∀ i, (Vi i).Normal := hVin
  have hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a := by
    intro i a ha b hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hNicomm i x hx y hy]
  have hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1 := by
    intro i a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (x ^ p)).mpr ⟨x, hx, rfl⟩
  have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
    intro i
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ki i)
    have hpos : 0 < Nat.card (Ki i) := Nat.card_pos
    have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
    exact hle.trans (hGcard i)
  let qH : H →* Hbar := q.subgroupMap H
  have hqH_surj : Function.Surjective qH := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let V : Subgroup Hbar :=
    { carrier := {h : Hbar | ∀ i, h.1 i ∈ Vi i}
      mul_mem' := fun {a b} ha hb i => (Vi i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Vi i).one_mem
      inv_mem' := fun {a} ha i => (Vi i).inv_mem (ha i) }
  haveI : V.Normal :=
    { conj_mem := fun a ha g i => (hVin i).conj_mem _ (ha i) (g.1 i) }
  have hN_eq_comap : N = V.comap qH := by
    ext h
    rw [hNdef h]
    change (∀ i, h.1 i ∈ Ni i) ↔ ∀ i, q_i i (h.1 i) ∈ (Ni i).map (q_i i)
    constructor
    · intro hi i; exact ⟨h.1 i, hi i, rfl⟩
    · intro hi i
      rcases hi i with ⟨y, hy, hyq⟩
      have hdiv : y⁻¹ * h.1 i ∈ Ki i := by
        rw [← QuotientGroup.eq_one_iff (N := Ki i)]
        change q_i i (y⁻¹ * h.1 i) = 1
        rw [map_mul, map_inv, hyq, inv_mul_cancel]
      have hmem : y * (y⁻¹ * h.1 i) ∈ Ni i :=
        (Ni i).mul_mem hy (powSubgroup_le (Ni i) p (hNicomm i) hdiv)
      simpa using hmem
  have hHV_nilp : Group.IsNilpotent (Hbar ⧸ V) := by
    let φ : (H ⧸ N) →* (Hbar ⧸ V) :=
      QuotientGroup.map N V qH (by rw [hN_eq_comap])
    have hφ_surj : Function.Surjective φ := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
      obtain ⟨h, rfl⟩ := hqH_surj y
      exact ⟨QuotientGroup.mk' N h, rfl⟩
    exact Group.nilpotent_of_surjective φ hφ_surj
  obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ :=
    atomic_elem_abelian_step hM Gbar hGbar_card Vi hVicomm hViexp Hbar V (fun _ => Iff.rfl)
  let A_H : Subgroup H := Abar.comap qH
  let H' : Subgroup (∀ i, G i) := A_H.map H.subtype
  have hH'le : H' ≤ H := by rintro x ⟨h, -, rfl⟩; exact h.2
  have hsub_eq : H'.subgroupOf H = A_H := by
    ext x
    simp only [Subgroup.mem_subgroupOf, H', Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hlift_ex : ∀ z : Hbar, ∃ h : H, qH h = z := hqH_surj
  choose lift hlift using hlift_ex
  let X : Finset H := Xbar.image lift
  have hXcard : X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
    Finset.card_image_le.trans hXbar_card
  have hXeq : H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ := by
    rw [hsub_eq, eq_top_iff]
    intro h _
    have hmem : qH h ∈ Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by rw [hXbar_eq]; trivial
    have hker_le : qH.ker ≤ A_H := fun x hx => by
      change qH x ∈ Abar
      rw [MonoidHom.mem_ker.mp hx]
      exact Abar.one_mem
    have hmap_eq : (A_H ⊔ Subgroup.closure (X : Set H)).map qH =
        Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqH_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
      · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
    rw [← hmap_eq] at hmem
    rcases hmem with ⟨h', hh', hqeq⟩
    have hdiff : h'⁻¹ * h ∈ qH.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
    have h1 : h' * (h'⁻¹ * h) ∈ A_H ⊔ Subgroup.closure (X : Set H) :=
      (A_H ⊔ Subgroup.closure (X : Set H)).mul_mem hh' (Subgroup.mem_sup_left (hker_le hdiff))
    simpa using h1
  let K' : Subgroup H' :=
    { carrier := {h : H' | ∀ i, h.1 i ∈ Ki i}
      mul_mem' := fun {a b} ha hb i => (Ki i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Ki i).one_mem
      inv_mem' := fun {a} ha i => (Ki i).inv_mem (ha i) }
  have hK'n : K'.Normal :=
    { conj_mem := fun a ha g i => (hKin i).conj_mem _ (ha i) (g.1 i) }
  letI : K'.Normal := hK'n
  let φ' : H' →* Abar :=
    { toFun := fun h => ⟨qH ⟨h.1, hH'le h.2⟩, by
        have hmem : (⟨h.1, hH'le h.2⟩ : H) ∈ A_H := by
          rw [← hsub_eq]; exact h.2
        exact hmem⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i 1 = 1
        exact map_one (q_i i)
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
        exact map_mul (q_i i) _ _ }
  have hφ'_ker : φ'.ker = K' := by
    ext h
    simp only [MonoidHom.mem_ker, K', Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hk i
      have h1 := congrArg (fun z : Abar => z.1.1 i) hk
      exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
    · intro hi
      apply Subtype.ext; apply Subtype.ext; funext i
      exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
  have hK'_nilp : Group.IsNilpotent (H' ⧸ K') := by
    let e : (H' ⧸ K') ≃* φ'.range :=
      (QuotientGroup.quotientMulEquivOfEq hφ'_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ')
    haveI : Group.IsNilpotent Abar := hAbar_nilp
    haveI : Group.IsNilpotent φ'.range := inferInstance
    exact Group.nilpotent_of_mulEquiv e.symm
  exact ⟨H', X, hH'le, hXcard, hXeq, K', hK'n, fun _ => Iff.rfl, hK'_nilp⟩

lemma abelian_normal_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ m : ℕ, 1 ≤ m →
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
    ∀ (Ni : ∀ i, Subgroup (G i)) [∀ i, (Ni i).Normal],
      (∀ i, Nat.card (Ni i) ≤ m) →
      (∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a) →
    ∀ (H : Subgroup (∀ i, G i)) (N : Subgroup H) [N.Normal],
      (∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i) →
      Group.IsNilpotent (H ⧸ N) →
      ∃ (A : Subgroup H) (X : Finset H),
        Group.IsNilpotent A ∧
        X.card ≤ (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) ∧
        A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G _ _ hGcard Ni _ hNicard hNicomm H N _ hNdef hHN_nilp
    classical
    by_cases hm1 : m = 1
    · have hNbot : N = ⊥ := by
        rw [eq_bot_iff]
        intro h hh
        rw [Subgroup.mem_bot]
        ext i
        have hi : h.1 i ∈ Ni i := (hNdef h).mp hh i
        have hcard1 : Nat.card (Ni i) = 1 := by
          have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
          have hle := hNicard i
          omega
        haveI : Subsingleton (Ni i) := (Nat.card_eq_one_iff_unique.mp hcard1).1
        have h1 : (⟨h.1 i, hi⟩ : Ni i) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val h1
      have : Group.IsNilpotent H :=
        Group.nilpotent_of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hNbot).trans
          QuotientGroup.quotientBot)
      exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
    · by_cases hlt : ∀ i, Nat.card (Ni i) ≤ m - 1
      · obtain ⟨A, X, hAnilp, hXcard, hXeq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ni hlt hNicomm H N hNdef hHN_nilp
        refine ⟨A, X, hAnilp, hXcard.trans ?_, hXeq⟩
        exact Nat.mul_le_mul_right _ (by omega)
      · push Not at hlt
        obtain ⟨i0, hi0⟩ := hlt
        have hp_ex : ∃ p, p.Prime ∧ p ∣ m := Nat.exists_prime_and_dvd (by omega)
        obtain ⟨p, hp, hpm⟩ := hp_ex
        haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨H', X₁, hH'le, hX₁card, hX₁eq, K', hK'norm, hK'def, hH'K'_nilp⟩ :=
          peel_one_prime (p := p) hM G hGcard Ni hNicomm H N hNdef
        let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
        haveI : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
        have hKicard : ∀ i, Nat.card (Ki i) ≤ m - 1 := by
          intro i
          by_cases heq : Nat.card (Ni i) = m
          · have hlt_i : Nat.card (Ki i) < Nat.card (Ni i) :=
              card_powSubgroup_lt (Ni i) hp (hNicomm i) (heq.symm ▸ hpm)
            omega
          · have hle_i : Nat.card (Ki i) ≤ Nat.card (Ni i) :=
              Subgroup.card_le_of_le (powSubgroup_le (Ni i) p (hNicomm i))
            have := hNicard i
            omega
        have hKicomm : ∀ i, ∀ a ∈ Ki i, ∀ b ∈ Ki i, a * b = b * a := fun i a ha b hb =>
          hNicomm i a (powSubgroup_le _ _ _ ha) b (powSubgroup_le _ _ _ hb)
        obtain ⟨A', X₂, hA'nilp, hX₂card, hX₂eq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ki hKicard hKicomm H' K' hK'def hH'K'_nilp
        let incl : H' →* H := Subgroup.inclusion hH'le
        let A : Subgroup H := A'.map incl
        have hAnilp : Group.IsNilpotent A := by
          have hsurj : Function.Surjective (incl.subgroupMap A') := by
            rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
          exact Group.nilpotent_of_surjective _ hsurj
        let X₂H : Finset H := X₂.image incl
        refine ⟨A, X₂H ∪ X₁, hAnilp, ?_, ?_⟩
        · have hm_eq : (m - 1 - 1) + 1 = m - 1 := by omega
          calc (X₂H ∪ X₁).card ≤ X₂H.card + X₁.card := Finset.card_union_le _ _
            _ ≤ X₂.card + X₁.card := add_le_add Finset.card_image_le le_rfl
            _ ≤ (m - 1 - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
                ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
                add_le_add hX₂card hX₁card
            _ = ((m - 1 - 1) + 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                ring
            _ = (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                rw [hm_eq]
        · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
          have hA_X2 : A ⊔ Subgroup.closure (X₂H : Set H) = H'.subgroupOf H := by
            have h1 : (A' ⊔ Subgroup.closure (X₂ : Set H')).map incl = (⊤ : Subgroup H').map incl := by
              rw [hX₂eq]
            rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
            have htop_map : (⊤ : Subgroup H').map incl = H'.subgroupOf H := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
              exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
            simpa [A, X₂H, Finset.coe_image, htop_map] using h1
          rw [hA_X2, hX₁eq]

/- Section 6: Derived-Length Induction and Permutation Orbit Embedding -/

lemma derived_length_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ d : ℕ,
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
      (∀ i, derivedSeries (G i) d = ⊥) →
    ∀ (S : Subgroup (∀ i, G i)),
      ∃ (A : Subgroup S) (X : Finset S),
        Group.IsNilpotent A ∧
        X.card ≤ d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) ∧
        A ⊔ Subgroup.closure (X : Set S) = ⊤ := by
  intro d
  induction d with
  | zero =>
    intro G _ _ _ hder S
    have hbot : ∀ i, ∀ g : G i, g = 1 := fun i g => by
      have h1 : g ∈ derivedSeries (G i) 0 := by rw [derivedSeries_zero]; trivial
      rw [hder i, Subgroup.mem_bot] at h1
      exact h1
    haveI : Subsingleton S := ⟨fun a b => Subtype.ext (funext fun i => (hbot i _).trans (hbot i _).symm)⟩
    have : Group.IsNilpotent S := inferInstance
    exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
  | succ d ih =>
    intro G _ _ hGcard hder S
    classical
    let Ni : ∀ i, Subgroup (G i) := fun i => derivedSeries (G i) d
    have hNin : ∀ i, (Ni i).Normal := fun i => derivedSeries_normal (G := G i) d
    letI : ∀ i, (Ni i).Normal := hNin
    have hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a := by
      intro i a ha b hb
      open scoped commutatorElement in
      have hcomm : ⁅a, b⁆ ∈ derivedSeries (G i) (d + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      open scoped commutatorElement in
      rw [hder i, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact hcomm
    have hNicard : ∀ i, Nat.card (Ni i) ≤ M :=
      fun i => (Subgroup.card_le_card_group (Ni i)).trans (hGcard i)
    let Gbar : Fin n → Type _ := fun i => G i ⧸ Ni i
    let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ni i)
    let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
    have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
      intro i
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ni i)
      have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
      have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
      exact hle.trans (hGcard i)
    have hGbar_der : ∀ i, derivedSeries (Gbar i) d = ⊥ := by
      intro i
      have hmap := map_derivedSeries_eq (f := q_i i) (QuotientGroup.mk'_surjective (Ni i)) d
      rw [← hmap, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff x).mpr hx
    let Sbar : Subgroup (∀ i, Gbar i) := S.map q
    obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ := ih Gbar hGbar_card hGbar_der Sbar
    let qS : S →* Sbar := q.subgroupMap S
    have hqS_surj : Function.Surjective qS := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let A_S : Subgroup S := Abar.comap qS
    let H : Subgroup (∀ i, G i) := A_S.map S.subtype
    have hHle : H ≤ S := by rintro x ⟨s, -, rfl⟩; exact s.2
    have hsub_eq : H.subgroupOf S = A_S := by
      ext x
      simp only [Subgroup.mem_subgroupOf, H, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hqS_surj' : ∀ z : Sbar, ∃ s : S, qS s = z := hqS_surj
    choose lift hlift using hqS_surj'
    let X₁ : Finset S := Xbar.image lift
    have hX₁eq : H.subgroupOf S ⊔ Subgroup.closure (X₁ : Set S) = ⊤ := by
      rw [hsub_eq, eq_top_iff]
      intro s _
      have hmem : qS s ∈ Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by rw [hXbar_eq]; trivial
      have hker_le : qS.ker ≤ A_S := fun x hx => by
        change qS x ∈ Abar
        rw [MonoidHom.mem_ker.mp hx]
        exact Abar.one_mem
      have hmap_eq : (A_S ⊔ Subgroup.closure (X₁ : Set S)).map qS =
          Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by
        rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqS_surj,
          MonoidHom.map_closure]
        congr 2
        ext z
        simp only [Set.mem_image, Finset.mem_coe, X₁, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
        · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
      rw [← hmap_eq] at hmem
      rcases hmem with ⟨s', hs', hqeq⟩
      have hdiff : s'⁻¹ * s ∈ qS.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
      have h1 : s' * (s'⁻¹ * s) ∈ A_S ⊔ Subgroup.closure (X₁ : Set S) :=
        (A_S ⊔ Subgroup.closure (X₁ : Set S)).mul_mem hs' (Subgroup.mem_sup_left (hker_le hdiff))
      simpa using h1
    let N : Subgroup H :=
      { carrier := {h : H | ∀ i, h.1 i ∈ Ni i}
        mul_mem' := fun {a b} ha hb i => (Ni i).mul_mem (ha i) (hb i)
        one_mem' := fun i => (Ni i).one_mem
        inv_mem' := fun {a} ha i => (Ni i).inv_mem (ha i) }
    haveI : N.Normal :=
      { conj_mem := fun a ha g i => (hNin i).conj_mem _ (ha i) (g.1 i) }
    let φ : H →* Abar :=
      { toFun := fun h => ⟨qS ⟨h.1, hHle h.2⟩, by
          have hmem : (⟨h.1, hHle h.2⟩ : S) ∈ A_S := by rw [← hsub_eq]; exact h.2
          exact hmem⟩
        map_one' := by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i 1 = 1
          exact map_one (q_i i)
        map_mul' := fun a b => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
          exact map_mul (q_i i) _ _ }
    have hφ_ker : φ.ker = N := by
      ext h
      simp only [MonoidHom.mem_ker, N, Subgroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · intro hk i
        have h1 := congrArg (fun z : Abar => z.1.1 i) hk
        exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
      · intro hi
        apply Subtype.ext; apply Subtype.ext; funext i
        exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
    have hHN_nilp : Group.IsNilpotent (H ⧸ N) := by
      let e : (H ⧸ N) ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
      haveI : Group.IsNilpotent Abar := hAbar_nilp
      haveI : Group.IsNilpotent φ.range := inferInstance
      exact Group.nilpotent_of_mulEquiv e.symm
    obtain ⟨A_H, X₂, hAH_nilp, hX₂card, hX₂eq⟩ :=
      abelian_normal_step hM M hM G hGcard Ni hNicard hNicomm H N (fun _ => Iff.rfl) hHN_nilp
    let incl : H →* S := Subgroup.inclusion hHle
    let A : Subgroup S := A_H.map incl
    have hAnilp : Group.IsNilpotent A := by
      have hsurj : Function.Surjective (incl.subgroupMap A_H) := by
        rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X₂S : Finset S := X₂.image incl
    refine ⟨A, X₂S ∪ X₁, hAnilp, ?_, ?_⟩
    · calc (X₂S ∪ X₁).card ≤ X₂S.card + X₁.card := Finset.card_union_le _ _
        _ ≤ X₂.card + Xbar.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
            d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) :=
            add_le_add hX₂card hXbar_card
        _ = (d + 1) * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) := by
            ring
    · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
      have hA_X2 : A ⊔ Subgroup.closure (X₂S : Set S) = H.subgroupOf S := by
        have h1 : (A_H ⊔ Subgroup.closure (X₂ : Set H)).map incl = (⊤ : Subgroup H).map incl := by
          rw [hX₂eq]
        rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
        have htop_map : (⊤ : Subgroup H).map incl = H.subgroupOf S := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
          exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
        simpa [A, X₂S, Finset.coe_image, htop_map] using h1
      rw [hA_X2, hX₁eq]

end Erdos1162H1Proof

theorem OMA.Lane.seedBound : OMA.Lane.SeedBound := by
  intro C
  classical
  let M : ℕ := max 1 (Nat.factorial C)
  have hM : 1 ≤ M := le_max_left 1 _
  let B_nat : ℕ := 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))
  refine ⟨(B_nat : ℝ), Nat.cast_nonneg B_nat, ?_⟩
  intro n D hDsolv horb
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by simp, fun S => ?_⟩
    haveI : Subsingleton D := by
      refine ⟨fun a b => Subtype.ext (Equiv.ext fun i => i.elim0)⟩
    haveI : Subsingleton S := inferInstance
    have : Group.IsNilpotent S := inferInstance
    exact ⟨S, Fin.elim0, inferInstance, by simp⟩
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let k : ℕ := M * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)))
    have hk_le : (k : ℝ) ≤ (B_nat : ℝ) * Real.sqrt n := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn_pos
      have hnsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      have h1 : (Nat.sqrt n + 1 : ℝ) ≤ 2 * Real.sqrt n := by linarith
      have hk_eq : (k : ℝ) = (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) *
          (Nat.sqrt n + 1 : ℝ) := by
        dsimp [k]; push_cast; ring
      have hB_eq : (B_nat : ℝ) = 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) := by
        dsimp [B_nat]; push_cast; ring
      rw [hk_eq, hB_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))]
    refine ⟨k, hk_le, fun S => ?_⟩
    let actOrb (i : Fin n) : D →* Equiv.Perm (MulAction.orbit D i) :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g * d, by change (g * d) • i = g.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            invFun := fun x => ⟨g⁻¹.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g⁻¹ * d, by change (g⁻¹ * d) • i = g⁻¹.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp }
    let G : Fin n → Type := fun i => (actOrb i).range
    have hGcard : ∀ i, Nat.card (G i) ≤ M := fun i => by
      have h1 : Nat.card (G i) ≤ Nat.card (Equiv.Perm (MulAction.orbit D i)) :=
        Subgroup.card_le_card_group (actOrb i).range
      have h2 : Nat.card (Equiv.Perm (MulAction.orbit D i)) =
          Nat.factorial (Nat.card (MulAction.orbit D i)) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]
      have h3 : Nat.factorial (Nat.card (MulAction.orbit D i)) ≤ Nat.factorial C :=
        Nat.factorial_le (horb i).le
      exact h1.trans (h2 ▸ h3.trans (le_max_right 1 _))
    have hGsolv : ∀ i, Group.IsSolvable (G i) := fun i => by
      have hsurj : Function.Surjective (actOrb i).rangeRestrict := (actOrb i).rangeRestrict_surjective
      exact Group.isSolvable_of_surjective hsurj
    have hGder : ∀ i, derivedSeries (G i) M = ⊥ := fun i => by
      haveI := hGsolv i
      exact Erdos1162H1Proof.derivedSeries_eq_bot_of_card_le (hGcard i)
    let emb : D →* (∀ i : Fin n, G i) :=
      Pi.monoidHom fun i => (actOrb i).rangeRestrict
    have hemb_inj : Function.Injective emb := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have hi := congrArg (fun f : ∀ j : Fin n, G j => (f i).1 ⟨i, MulAction.mem_orbit_self i⟩) hg
      exact congrArg Subtype.val hi
    let S' : Subgroup (∀ i, G i) := S.map emb
    obtain ⟨A', X', hA'nilp, hX'card, hX'eq⟩ :=
      Erdos1162H1Proof.derived_length_step hM M G hGcard hGder S'
    let eS : S ≃* S' := MulEquiv.ofBijective (emb.subgroupMap S)
      ⟨fun a b hab => Subtype.ext (hemb_inj (congrArg Subtype.val hab)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    let A_S : Subgroup S := A'.comap eS.toMonoidHom
    let A : Subgroup D := A_S.map S.subtype
    have hAnilp : Group.IsNilpotent A := by
      haveI : Group.IsNilpotent A_S :=
        Group.nilpotent_of_mulEquiv ((eS.subgroupMap A_S).trans
          (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective eS.surjective A'))).symm
      have hsurj : Function.Surjective (S.subtype.subgroupMap A_S) := by
        rintro ⟨x, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X_S : Finset S := X'.image eS.symm
    have hXS_card : X_S.card ≤ k := Finset.card_image_le.trans hX'card
    let eX : Fin X_S.card ≃ X_S := (Fintype.equivFinOfCardEq (Fintype.card_coe X_S)).symm
    let x : Fin k → D := fun j =>
      if hj : j.val < X_S.card then (eX ⟨j.val, hj⟩).1.1 else 1
    refine ⟨A, x, hAnilp, ?_⟩
    have hAx_le : A ⊔ Subgroup.closure (Set.range x) ≤ S := by
      refine sup_le (by rintro d ⟨s, -, rfl⟩; exact s.2) ?_
      rw [Subgroup.closure_le]
      rintro d ⟨j, rfl⟩
      dsimp only [x]
      split_ifs with hj
      · exact (eX ⟨j.val, hj⟩).1.2
      · exact S.one_mem
    refine le_antisymm hAx_le ?_
    intro d hd
    have hmem' : eS ⟨d, hd⟩ ∈ A' ⊔ Subgroup.closure (X' : Set S') := by rw [hX'eq]; trivial
    have hmap : (A_S ⊔ Subgroup.closure (X_S : Set S)).map eS.toMonoidHom =
        A' ⊔ Subgroup.closure (X' : Set S') := by
      have heS_surj : Function.Surjective eS.toMonoidHom := eS.surjective
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective heS_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X_S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hz; exact ⟨eS.symm z, ⟨z, hz, rfl⟩, by simp⟩
    rw [← hmap] at hmem'
    rcases hmem' with ⟨s, hs, hse⟩
    have hsd : s = ⟨d, hd⟩ := eS.injective hse
    rw [hsd] at hs
    have hsub : (A_S ⊔ Subgroup.closure (X_S : Set S)).map S.subtype ≤
        A ⊔ Subgroup.closure (Set.range x) := by
      rw [Subgroup.map_sup, MonoidHom.map_closure]
      refine sup_le le_sup_left ?_
      refine (Subgroup.closure_mono ?_).trans le_sup_right
      rintro u ⟨t, ht, rfl⟩
      let idx := eX.symm ⟨t, ht⟩
      refine ⟨⟨idx.val, idx.isLt.trans_le hXS_card⟩, ?_⟩
      simp [x, idx]
    exact hsub ⟨⟨d, hd⟩, hs, rfl⟩

/- Applying the seed lemma to arbitrary groups with bounded orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
variable {n C : ℕ}

def short (C : ℕ) (H : Subgroup (Sym n)) : Prop :=
  ∀ x : Fin n, len H x < C

theorem short_detect {H : Subgroup (Sym n)} (hh : short C H) : detected H (Sym C) := by
  intro g hg
  have hx : ∃ x : Fin n, (g : Sym n) x ≠ x := by
    by_contra! h
    exact hg (Subtype.ext (Equiv.ext h))
  obtain ⟨x,hx⟩ := hx
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := orbit H x) (β := Fin C)
    (by simpa only [Fintype.card_fin,Nat.card_eq_fintype_card,len] using (hh x).le)
  let f := MulAction.toPermHom H (orbit H x)
  refine ⟨(Equiv.Perm.viaEmbeddingHom e).comp f, fun he => ?_⟩
  have he' : f g = 1 :=
    Equiv.Perm.viaEmbeddingHom_injective e (he.trans (map_one _).symm)
  exact hx (congrArg (fun p : Equiv.Perm (orbit H x) => (p ⟨x,mem_orbit_self _⟩).val) he')

theorem short_solvable {H : Subgroup (Sym n)} (hh : short C H) :
    ∃ (D : Subgroup (Sym n)) (v : Sym C → Sym n),
      Group.IsSolvable D ∧ D ≤ H ∧ (∀ i, v i ∈ H) ∧
        H ≤ D ⊔ Subgroup.closure (Set.range v) := by
  obtain ⟨S,z,hS,hs⟩ := local_reduced (Sym C) _ H rfl (short_detect hh)
  let D := S.map H.subtype
  let v : Sym C → Sym n := fun i => z i
  let L := D ⊔ Subgroup.closure (Set.range v)
  have hD : Group.IsSolvable D := by
    let e := S.equivMapOfInjective H.subtype H.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨D,v,hD,Subgroup.map_subtype_le _,fun i => (z i).2,?_⟩
  have hSL : S ≤ L.subgroupOf H := fun y hy => Subgroup.mem_sup_left
    (show (y : Sym n) ∈ D from ⟨y,hy,rfl⟩)
  have hz (i : Sym C) : z i ∈ L.subgroupOf H := by
    change v i ∈ L
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i,rfl⟩)
  have ht := hs _ hSL hz
  intro y hy
  have h : (⟨y,hy⟩ : H) ∈ L.subgroupOf H := by rw [ht]; trivial
  exact h

def SeedAt (C : ℕ) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Subgroup (Sym n)), Group.IsSolvable D → short C D →
    ∃ k : ℕ, (k : ℝ) ≤ B * Real.sqrt n ∧
      ∀ S : Subgroup D, ∃ (A : Subgroup D) (x : Fin k → D),
        Group.IsNilpotent A ∧ A ⊔ Subgroup.closure (Set.range x) = S

theorem short_seed {B : ℝ} (hB : SeedAt C B) {H : Subgroup (Sym n)} (hh : short C H) :
    ∃ (N : Subgroup (Sym n)) (Y : Finset (Sym n)),
      Group.IsNilpotent N ∧ N ≤ H ∧ (Y : Set (Sym n)) ⊆ H ∧
      (Y.card : ℝ) ≤ B * Real.sqrt n + C.factorial ∧
      N ⊔ Subgroup.closure (Y : Set (Sym n)) = H := by
  obtain ⟨D,v,hD,hDH,hv,hle⟩ := short_solvable hh
  obtain ⟨k,hk,hs⟩ := hB n D hD (fun x => (len_mono hDH x).trans_lt (hh x))
  obtain ⟨A,w,hA,eq⟩ := hs ⊤
  let N := A.map D.subtype
  let u : Fin k → Sym n := fun i => w i
  let Y := univ.image u ∪ univ.image v
  have hny : N ≤ H := (Subgroup.map_subtype_le _).trans hDH
  have hy : (Y : Set (Sym n)) ⊆ H := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hDH (w i).2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hv i
  have hn : Group.IsNilpotent N :=
    (Group.isNilpotent_congr (A.equivMapOfInjective D.subtype D.subtype_injective)).mp hA
  refine ⟨N,Y,hn,hny,hy,?_,le_antisymm (sup_le hny ((Subgroup.closure_le _).mpr hy)) ?_⟩
  · have hsize : Y.card ≤ k + C.factorial := by
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
        (Finset.card_image_le) (Finset.card_image_le)).trans ?_)
      simp [Sym,Fintype.card_perm]
    exact (show (Y.card : ℝ) ≤ (k : ℝ) + C.factorial by exact_mod_cast hsize).trans
      (add_le_add hk le_rfl)
  · have hmap := congrArg (Subgroup.map D.subtype) eq
    rw [Subgroup.map_sup,MonoidHom.map_closure,← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at hmap
    refine hle.trans (sup_le ?_ ?_)
    · rw [← hmap]
      apply sup_le_sup le_rfl
      apply Subgroup.closure_mono
      rintro _ ⟨a,⟨i,rfl⟩,rfl⟩
      exact mem_union_left _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · refine le_trans (Subgroup.closure_mono ?_) le_sup_right
      rintro _ ⟨i,rfl⟩
      exact mem_union_right _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)

end OMA.Lane
end

/- Removing large prime divisors by fixing the points of a cycle -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem pay_log {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K) (x : X) :
    ∀ B : Subgroup G, cut K x ≤ B → B ≤ K →
      pays Y B K ((Nat.log 2 (len K x) : ℝ) - Nat.log 2 (len B x)) := by
  classical
  intro B
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    intro hC hB
    rcases hB.eq_or_lt with he | hlt
    · subst B
      exact pays_triv _ le_rfl (by simp)
    obtain ⟨g,hg,hgK,hgB⟩ := hY B hlt
    let J := B ⊔ Subgroup.closure {g}
    have hBJ : B < J := lt_of_le_of_ne le_sup_left (by
      intro he
      exact hgB (he.symm ▸ (Subgroup.mem_sup_right
        (Subgroup.subset_closure (Set.mem_singleton g)) : g ∈ J)))
    have hJK : J ≤ K := sup_le hB ((Subgroup.closure_le K).mpr (Set.singleton_subset_iff.mpr hgK))
    have hd : 2 * len B x ≤ len J x :=
      len_double hBJ (le_trans (inf_le_inf hJK le_rfl : cut J x ≤ cut K x) hC)
    have step := ih J hBJ (hC.trans hBJ.le) hJK
    have one : pays Y B J 1 :=
      ⟨{g}, by simpa using hg, by simp, by simp [J]⟩
    apply pays_mono (pays_step step one (show J ≤ B ⊔ J from le_sup_right)) (Set.Subset.refl _)
    have hs : Nat.log 2 (len B x) + 1 ≤ Nat.log 2 (len J x) := by
      have hlog := Nat.log_mono_right (b := 2) hd
      rw [mul_comm 2, Nat.log_mul_base (by decide) (len_pos B x).ne'] at hlog
      exact hlog
    have hlog' : (Nat.log 2 (len B x) : ℝ) + 1 ≤ Nat.log 2 (len J x) := by exact_mod_cast hs
    linarith

def walk (g : G) : ℕ → X → List X
  | 0, _ => []
  | i+1, x => x :: walk g i (g • x)

theorem walk_mem (g : G) (b : ℕ) (x y : X) :
    y ∈ walk g b x ↔ ∃ i < b, g^i • x = y := by
  induction b generalizing x with
  | zero => simp [walk]
  | succ b ih =>
    rw [walk,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0, by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [pow_succ,mul_smul]⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => exact Or.inl (by simp)
      | succ i => exact Or.inr ⟨i,by omega,by rw [pow_succ,mul_smul]⟩

theorem pay_walk_aux {g : G} {H : Subgroup G} (K : Subgroup G) (hk : K ≤ H)
    (x : X) (h : carries g⁻¹ (cut K x) K) (b : ℕ) :
    pays (H : Set G) (Subgroup.zpowers g ⊔ finish K (walk g b x)) K
      (Nat.log 2 (len K x) : ℝ) := by
  induction b generalizing x K with
  | zero => exact pays_triv _ le_sup_right (Nat.cast_nonneg _)
  | succ b ih =>
    have hnext : carries g⁻¹ (cut (cut K x) (g • x)) (cut K x) := by
      simpa only [inv_smul_smul] using carries_cut h (g • x)
    have hpay := ih (cut K x) (inf_le_left.trans hk) (g • x) hnext
    let A := Subgroup.zpowers g
    have hZ : g⁻¹ ∈ A := A.inv_mem (Subgroup.mem_zpowers g)
    have hcar : carries g⁻¹ (cut K x) (base A K x) := by
      have hle : cut K x ≤ cut K (g⁻¹ • g • x) := by rw [inv_smul_smul]
      simpa only [inv_smul_smul] using carries_base hZ h hle
    have hlen := carries_len hcar (g • x)
    rw [inv_smul_smul] at hlen
    have hl : (Nat.log 2 (len (cut K x) (g • x)) : ℝ) ≤ Nat.log 2 (len (base A K x) x) :=
      by exact_mod_cast Nat.log_mono_right hlen
    have hy : sourceSet (H : Set G) K := by
      intro B hb
      obtain ⟨t,ht,ht'⟩ := SetLike.exists_of_lt hb
      exact ⟨t,hk ht,ht,ht'⟩
    have hh := pay_log hy x _ (base_cut A K x) inf_le_left
    have hb : base A K x ≤ (A ⊔ finish (cut K x) (walk g b (g • x))) ⊔ cut K x :=
      inf_le_right.trans (sup_le_sup le_sup_left le_rfl)
    rw [walk,finish]
    exact pays_mono (pays_step hh hpay hb) (Set.Subset.refl _) (by linarith)

theorem pay_cycle {g : G} {H : Subgroup G} (hg : g ∈ H) (x : X) (b : ℕ) :
    pays (H : Set G) (finish H (walk g b x)) H
      ((Nat.log 2 (Fintype.card X) : ℝ) + 1) := by
  classical
  have hc : carries g⁻¹ (cut H x) H := by
    intro u hu
    exact H.mul_mem (H.mul_mem (H.inv_mem hg) hu.1) (H.inv_mem (H.inv_mem hg))
  have hp := pay_walk_aux H le_rfl x hc b
  let L := finish H (walk g b x)
  have hone : pays (H : Set G) L (Subgroup.zpowers g) 1 := by
    refine ⟨{g}, by simpa using hg,by simp,?_⟩
    simp only [Finset.coe_singleton,← Subgroup.zpowers_eq_closure]
    exact le_sup_right
  have hl : len H x ≤ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact pays_mono (pays_step hp hone (le_of_eq (sup_comm _ _)))
    (Set.Subset.refl _) (add_le_add (by exact_mod_cast Nat.log_mono_right hl) le_rfl)

open scoped Classical

def frozen {n : ℕ} (H : Subgroup (Sym n)) : Finset (Fin n) := (fixedPoints H (Fin n)).toFinset

theorem mem_frozen {n : ℕ} {H : Subgroup (Sym n)} {x : Fin n} :
    x ∈ frozen H ↔ ∀ g ∈ H, g x = x := by
  simp only [frozen,Set.mem_toFinset,mem_fixedPoints]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h _ g.2⟩

theorem frozen_mono {n : ℕ} {H J : Subgroup (Sym n)} (h : J ≤ H) :
    frozen H ⊆ frozen J :=
  fun _ hx => mem_frozen.mpr fun g hg => mem_frozen.mp hx g (h hg)

theorem remove_prime {n p : ℕ} {H : Subgroup (Sym n)} (hp : p.Prime) (hd : p ∣ Nat.card H) :
    ∃ J : Subgroup (Sym n), J ≤ H ∧ (frozen H).card + p ≤ (frozen J).card ∧
      pays (H : Set (Sym n)) J H ((Nat.log 2 n : ℝ)+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := H) p hd
  let g : Sym n := a
  have ho : orderOf g = p := by rw [← ha]; exact (Subgroup.orderOf_mk a.val a.2).symm
  have hmov : ∃ x : Fin n, g x ≠ x := by
    by_contra! h
    have : g = 1 := Equiv.ext h
    rw [this,orderOf_one] at ho
    exact hp.ne_one ho.symm
  obtain ⟨x,hx⟩ := hmov
  let P := Subgroup.zpowers g
  let t := (orbit P x).toFinset
  let J := finish H (walk g p x)
  have hJ : J ≤ H := finish_le _ _
  have ht : t.card = p := by
    have hd' : len P x ∣ p := by
      have hc : Nat.card P = p := (Nat.card_zpowers g).trans ho
      exact dvd_of_mul_right_eq _ ((card_cut P x).trans hc)
    have hn : len P x ≠ 1 := by
      intro h
      haveI := (Nat.card_eq_one_iff_unique.mp h).1
      exact hx (congrArg Subtype.val (Subsingleton.elim
        (⟨g x, ⟨⟨g,Subgroup.mem_zpowers _⟩,rfl⟩⟩ : orbit P x) ⟨x,mem_orbit_self _⟩))
    simpa [t,len,Nat.card_eq_fintype_card] using ((Nat.dvd_prime hp).mp hd').resolve_left hn
  have hdis : Disjoint (frozen H) t := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have : x ∈ orbit P y := mem_orbit_symm.mp (Set.mem_toFinset.mp hy')
    obtain ⟨b,hb⟩ := this
    have hpH : P ≤ H := Subgroup.zpowers_le.mpr a.2
    have hxy : y = x := (mem_frozen.mp hy b (hpH b.2)).symm.trans hb
    exact hx (hxy ▸ mem_frozen.mp hy g a.2)
  have htJ : t ⊆ frozen J := by
    intro y hy
    obtain ⟨b,hb⟩ := Set.mem_toFinset.mp hy
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (show b.val ∈ Subgroup.zpowers g from b.2))
    have hm : y ∈ walk g p x := (walk_mem _ _ _ _).mpr
      ⟨i,by rw [← ho]; exact Finset.mem_range.mp hi, by rw [he]; exact hb⟩
    exact mem_frozen.mpr fun u hu => (mem_finish.mp hu).2 _ hm
  refine ⟨J,hJ,?_,by simpa [J] using pay_cycle (g := g) (H := H) a.2 x p⟩
  rw [← ht,← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (Finset.union_subset (frozen_mono hJ) htJ)

theorem separate {n : ℕ} (H : Subgroup (Sym n)) (q : ℕ) :
    ∃ (J : Subgroup (Sym n)) (d : ℕ),
      J ≤ H ∧ smooth q J ∧ (frozen H).card + d*q ≤ (frozen J).card ∧
      pays (H : Set (Sym n)) J H (d * ((Nat.log 2 n : ℝ)+1)) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hs : smooth q H
    · exact ⟨H,0,le_rfl,hs,by simp,pays_triv _ le_rfl (by simp)⟩
    unfold smooth at hs
    push Not at hs
    obtain ⟨p,hp,hd,hq⟩ := hs
    obtain ⟨L,hL,hcard,hpay⟩ := remove_prime hp hd
    have hlt : L < H := lt_of_le_of_ne hL (fun he => by subst L; omega)
    obtain ⟨J,d,hJ,hsm,hfix,hp'⟩ := ih L hlt
    refine ⟨J,d+1,hJ.trans hL,hsm,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · have hl : (L : Set (Sym n)) ⊆ H := hL
      have hh := pays_step hpay (pays_mono hp' hl le_rfl) (le_sup_right : L ≤ J ⊔ L)
      exact pays_mono hh (Set.Subset.refl _) (by push_cast; exact le_of_eq (by ring))

end OMA.Lane
end

/- Fixing all points in large orbits of the remaining group -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n F C k q : ℕ}

def bigPart (F : ℕ) (J : Subgroup (Sym n)) : SubMulAction J (Fin n) where
  carrier := {x | F < len J x}
  smul_mem' g := by
    intro x hx
    change F < len J (g • x)
    rw [len_eq (mem_orbit x g)]
    exact hx

theorem big_orbit (J : Subgroup (Sym n)) (x : bigPart F J) :
    F < Nat.card (orbit J x) := by
  let r (y : orbit J x) : orbit J (x : Fin n) :=
    ⟨y.val.val,by obtain ⟨g,hg⟩ := y.2; exact ⟨g,congrArg Subtype.val hg⟩⟩
  have hr : Function.Surjective r := by
    rintro ⟨_,g,rfl⟩
    exact ⟨⟨g • x,mem_orbit x g⟩,rfl⟩
  exact lt_of_lt_of_le (show F < len J (x : Fin n) from x.2)
    (Nat.card_le_card_of_surjective r hr)

def kernelOn (F : ℕ) (J : Subgroup (Sym n)) : Subgroup (Sym n) :=
  (inert J (bigPart F J)).map J.subtype

theorem fixed_big (J : Subgroup (Sym n)) {x : Fin n} (hx : F < len J x) :
    x ∈ frozen (kernelOn F J) := by
  apply mem_frozen.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact congrArg Subtype.val ((inert_mem (X := bigPart F J) g).mp hg ⟨x,hx⟩)

theorem fixed_len {J : Subgroup (Sym n)} {x : Fin n} (hx : x ∈ frozen J) : len J x = 1 := by
  have h : orbit J x = {x} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact mem_frozen.mp hx g g.2
    · rintro rfl
      exact mem_orbit_self _
  rw [len,h]
  simp

theorem kernel_short (J : Subgroup (Sym n)) (hF : 1 ≤ F) : short (F+1) (kernelOn F J) := by
  intro x
  by_cases hx : F < len J x
  · rw [fixed_len (fixed_big J hx)]
    omega
  · exact (len_mono (show kernelOn F J ≤ J from Subgroup.map_subtype_le _) x).trans_lt (by omega)

theorem big_gain (J : Subgroup (Sym n)) (hF : 1 ≤ F) :
    (frozen J).card + Nat.card (bigPart F J) ≤ (frozen (kernelOn F J)).card := by
  let t := ((bigPart F J : Set (Fin n))).toFinset
  have ht : t.card = Nat.card (bigPart F J) := by
    change t.card = Nat.card ((bigPart F J : Set (Fin n)))
    simp [t,Nat.card_eq_fintype_card]
  have hmem (y : Fin n) (hy : y ∈ t) : F < len J y := by
    unfold t at hy
    rw [Set.mem_toFinset] at hy
    exact hy
  have hd : Disjoint (frozen J) t := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have h1 := hmem y hy'
    rw [fixed_len hy] at h1
    omega
  rw [← ht,← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset
    (frozen_mono (show kernelOn F J ≤ J from Subgroup.map_subtype_le _))
    (fun y hy => fixed_big J (hmem y hy)))

def permitted (q : ℕ) (P : ∀ p : ℕ, Sylow p (Sym n)) : Set (Sym n) :=
  {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ (P p : Subgroup (Sym n))}

theorem smooth_extract (h : cutoff C (1 / 65536)) (hC : 1 ≤ C)
    (hk : n^(C+1) < 2^k) (J : Subgroup (Sym n)) (hs : smooth q J) :
    ∃ (K : Subgroup (Sym n)) (W S : Finset (Sym n)) (Q : ∀ p, Sylow p (Sym n)),
      K ≤ J ∧ short ((2*C).factorial+1) K ∧ W.card ≤ (q+1)*k ∧
      (S : Set (Sym n)) ⊆ permitted q Q ∧
      (frozen J).card + 32 * S.card ≤ (frozen K).card ∧
      K ⊔ Subgroup.closure (W : Set (Sym n)) ⊔ Subgroup.closure (S : Set (Sym n)) = J := by
  classical
  let F := (2*C).factorial
  let X := ↥(bigPart F J)
  let _ : Fintype X := Fintype.ofFinite _
  have hx : Fintype.card X ≤ n := by
    exact (Fintype.card_le_of_injective (fun x : X => (x : Fin n)) Subtype.val_injective).trans
      (Fintype.card_fin n).le
  have hk' : (Fintype.card X)^(C+1) < 2^k := lt_of_le_of_lt (Nat.pow_le_pow_left hx _) hk
  obtain ⟨w,P,S,hS,hsize,hgen⟩ := plan_to_menu (G := J) (X := X) h hC hk' hs
    (fun x => big_orbit J x)
  choose Q hQ using fun p => ((P p).isPGroup'.map J.subtype).exists_le_sylow
  let W := univ.image fun i => (w i : Sym n)
  let Y := S.image J.subtype
  refine ⟨kernelOn F J,W,Y,Q,Subgroup.map_subtype_le _,kernel_short J (Nat.factorial_pos _),
    ?_,?_,?_,?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p,hp,hpq,hp'⟩ := hS hx
    exact ⟨p,hp,hpq,hQ p ⟨x,hp',rfl⟩⟩
  · have hgain := big_gain J (show 1 ≤ F from Nat.factorial_pos _)
    have hy : 32 * Y.card ≤ Nat.card X :=
      le_trans ((Nat.mul_le_mul_left _ Finset.card_image_le).trans hsize) (Nat.card_eq_fintype_card.symm.le)
    exact le_trans (Nat.add_le_add_left hy _) hgain
  · have hm := congrArg (Subgroup.map J.subtype) hgen
    rw [Subgroup.map_sup,Subgroup.map_sup, MonoidHom.map_closure, MonoidHom.map_closure,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype, sup_comm _ ((inert J X).map J.subtype)] at hm
    have he : (W : Set (Sym n)) = J.subtype '' Set.range w := by
      rw [← Set.range_comp]
      simp [W,Function.comp_def]
    rw [he,show (Y : Set (Sym n)) = J.subtype '' (S : Set J) from Finset.coe_image]
    exact hm

end OMA.Lane
end

/- Counting the permitted choices of permutations -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

abbrev Nil (n : ℕ) := {H : Subgroup (Sym n) // Group.IsNilpotent H}

theorem shrink_nil {N : Subgroup (Sym n)} (hN : Group.IsNilpotent N)
    (s : Finset (Fin n)) (hs : s ⊆ frozen N) (hm : s.card = m) :
    ∃ (e : Fin (n-m) ↪ Fin n) (A : Nil (n-m)), A.1.map (Equiv.Perm.viaEmbeddingHom e) = N := by
  let T := {x : Fin n // x ∉ s}
  have ht : Fintype.card T = n-m := by
    change Fintype.card {x : Fin n // x ∉ s} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hm]
  let d : Fin (n-m) ≃ T := (Fintype.equivFinOfCardEq ht).symm
  let e : Fin (n-m) ↪ Fin n := ⟨fun u => (d u).val, Subtype.val_injective.comp d.injective⟩
  let φ := Equiv.Perm.viaEmbeddingHom e
  have hr : N ≤ φ.range := by
    intro g hg
    have hf (x : Fin n) (hx : x ∈ s) := mem_frozen.mp (hs hx) g hg
    have hmem (x : Fin n) : g x ∉ s ↔ x ∉ s := by
      apply not_congr
      constructor
      · intro h
        have hh := g.injective (hf (g x) h)
        rwa [hh] at h
      · intro h
        rwa [hf _ h]
    let u : Sym (n-m) := d.trans ((g.subtypePerm hmem).trans d.symm)
    refine ⟨u,Equiv.ext fun x => ?_⟩
    change u.viaEmbedding e x = g x
    by_cases hx : x ∈ s
    · have hn : x ∉ Set.range e := by
        rintro ⟨j,rfl⟩
        exact (d j).2 hx
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hn,hf _ hx]
    · obtain ⟨j,hj⟩ := d.surjective ⟨x,hx⟩
      have he : e j = x := congrArg Subtype.val hj
      rw [← he, Equiv.Perm.viaEmbedding_apply]
      change (d (d.symm ((g.subtypePerm hmem) (d j)))).val = g (d j).val
      rw [d.apply_symm_apply]
      rfl
  have he : (N.comap φ).map φ = N := Subgroup.map_comap_eq_self hr
  have ha : Group.IsNilpotent (N.comap φ) := by
    apply (Group.isNilpotent_congr
      ((N.comap φ).equivMapOfInjective φ (Equiv.Perm.viaEmbeddingHom_injective e))).mpr
    rw [he]
    exact hN
  exact ⟨e,⟨N.comap φ,ha⟩,he⟩

abbrev Table (n C : ℕ) := Fin n → Fin C → Fin n

def inTable (a : Table n C) : Set (Sym n) :=
  {g | ∀ x, g x ∈ Set.range (a x)}

theorem prepare_table {K : Subgroup (Sym n)} (h : short C K) :
    ∃ a : Table n C, (K : Set (Sym n)) ⊆ inTable a := by
  have h' (x : Fin n) : ∃ f : Fin C → orbit K x, Function.Surjective f := by
    let _ : Nonempty (orbit K x) := ⟨⟨x,mem_orbit_self _⟩⟩
    exact enumerate (h x).le
  choose f hf using h'
  refine ⟨fun x j => (f x j : Fin n), ?_⟩
  intro g hg x
  obtain ⟨i,hi⟩ := hf x ⟨g x,⟨⟨g,hg⟩,rfl⟩⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem table_count (a : Table n C) : Nat.card (inTable a) ≤ C^n := by
  choose f hf using fun (g : inTable a) (x : Fin n) => g.2 x
  have hi : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [← hf g x, ← hf h x, hgh]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2^(p-1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : p = 0
    · subst p; decide
    · have e : (p+1)-1 = p-1+1 := by omega
      rw [e,pow_succ]
      specialize ih (by omega)
      omega

theorem sylow_size {p : ℕ} (hp : p.Prime) (P : Sylow p (Sym n)) :
    Nat.card P ≤ 2^n := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hv : (p-1) * n.factorial.factorization p ≤ n := by
    rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  rw [Sylow.card_eq_multiplicity, Nat.card_perm,Nat.card_fin]
  refine le_trans (Nat.pow_le_pow_left (two_pow_pred p hp.one_le) _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hv

def slot (z : Fin (q+1) → Sym n) (i : Fin (q+1)) : Subgroup (Sym n) :=
  if i.val.Prime then (z i • (default : Sylow i.val (Sym n)) : Sylow i.val (Sym n)).toSubgroup else ⊥

def allowed (z : Fin (q+1) → Sym n) : Set (Sym n) :=
  {g | ∃ i, g ∈ slot z i}

theorem one_allowed (z : Fin (q+1) → Sym n) : (1 : Sym n) ∈ allowed z :=
  ⟨0,(slot z 0).one_mem⟩

theorem choose_allowed (P : ∀ p : ℕ, Sylow p (Sym n)) (q : ℕ) :
    ∃ z : Fin (q+1) → Sym n, permitted q P ⊆ allowed z := by
  have h (i : Fin (q+1)) : ∃ a : Sym n, i.val.Prime → a • (default : Sylow i.val (Sym n)) = P i.val := by
    by_cases hi : i.val.Prime
    · have _ : Fact i.val.Prime := ⟨hi⟩
      obtain ⟨a,ha⟩ := MulAction.exists_smul_eq (Sym n) (default : Sylow i.val (Sym n)) (P i.val)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1,fun h' => (hi h').elim⟩
  choose z hz using h
  refine ⟨z, ?_⟩
  rintro g ⟨p,hp,hq,hg⟩
  let i : Fin (q+1) := ⟨p,by omega⟩
  refine ⟨i,?_⟩
  rw [slot,if_pos (show i.val.Prime from hp), hz i hp]
  exact hg

theorem allowed_count (z : Fin (q+1) → Sym n) : Nat.card (allowed z) ≤ (q+1) * 2^n := by
  let d (i : Fin (q+1)) (g : slot z i) : allowed z := ⟨g, i,g.2⟩
  have hh (g : allowed z) : ∃ i y, d i y = g := by
    obtain ⟨i,hi⟩ := g.2
    exact ⟨i,⟨g,hi⟩,Subtype.ext rfl⟩
  have hc (i : Fin (q+1)) : 1 * Nat.card (slot z i) ≤ 2^n := by
    rw [one_mul,slot]
    split
    · exact sylow_size (p := i.val) (by assumption) _
    · rw [Subgroup.card_bot]
      exact Nat.one_le_pow _ _ (by decide)
  simpa only [Nat.card_fin, one_mul] using code_count (fun i => ↥(slot z i)) d hh hc

end OMA.Lane
end

/- Encoding arbitrary subgroups and proving that decoding recovers them -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

def fromList {G : Type} [Group G] {s : Set G} {l : ℕ} (w : Fin l → s) : Subgroup G :=
  Subgroup.closure (Set.range (fun i => (w i).val))

theorem pad_list {G : Type} [Group G] {s : Set G} (h1 : (1:G) ∈ s)
    (S : Finset G) (hS : (S : Set G) ⊆ s) {l : ℕ} (hl : S.card ≤ l) :
    ∃ w : Fin l → s, fromList w = Subgroup.closure (S : Set G) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w (i : Fin l) : s :=
    if hi : i.val < S.card then ⟨_, hS (e ⟨i,hi⟩).2⟩ else ⟨1,h1⟩
  refine ⟨w,le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)⟩
  · rintro _ ⟨i,rfl⟩
    dsimp only [w]
    split
    · exact Subgroup.subset_closure (e _).2
    · exact Subgroup.one_mem _
  · intro g hg
    let i := e.symm ⟨g,hg⟩
    refine ⟨⟨i,i.isLt.trans_le hl⟩, ?_⟩
    simp [w,i]

def digit (n : ℕ) : ℕ := Nat.log 2 n + 1

def extra (n m q k : ℕ) : ℕ := (q+1)*k + (m/q)*digit n

abbrev Taped (n C b : ℕ) := Σ a : Table n C, Fin b → inTable a
abbrev Restricted (n q m : ℕ) := Σ z : Fin (q+1) → Sym n, Fin (m/32) → allowed z
abbrev FreeWords (n u : ℕ) := Fin u → (Set.univ : Set (Sym n))

abbrev Descr (n m C b q k : ℕ) :=
  (Fin (n-m) ↪ Fin n) × Nil (n-m) × Taped n C b × Restricted n q m ×
    FreeWords n (extra n m q k)

def decode {b : ℕ} (r : Descr n m C b q k) : Subgroup (Sym n) :=
  let (e,N,a,z,w) := r
  N.val.map (Equiv.Perm.viaEmbeddingHom e) ⊔ fromList a.2 ⊔ fromList z.2 ⊔ fromList w

theorem encode {B : ℝ} {b : ℕ} (h : cutoff C (1/65536)) (hC : 1 ≤ C) (hq : 0 < q)
    (hk : n^(C+1) < 2^k) (hB : SeedAt ((2*C).factorial+1) B)
    (hb : ∀ u : ℕ, (u:ℝ) ≤ B * Real.sqrt n + ((2*C).factorial+1).factorial → u ≤ b)
    (H : Subgroup (Sym n)) :
    ∃ m ≤ n, ∃ r : Descr n m ((2*C).factorial+1) b q k, decode r = H := by
  obtain ⟨J,d,hJ,hsm,hpaid,V,hV,hv,hgen⟩ := separate H q
  obtain ⟨K,W,S,P,hK,hshort,hW,hS,hfix,hall⟩ := smooth_extract h hC hk J hsm
  let m := (frozen K).card
  have hm : m ≤ n := by simpa using Finset.card_le_univ (frozen K)
  have hd : d ≤ m / q := (Nat.le_div_iff_mul_le hq).mpr (by unfold m; omega)
  obtain ⟨N,Y,hN,hNK,hY,hsize,hKY⟩ := short_seed hB hshort
  obtain ⟨e,N',he⟩ := shrink_nil hN (frozen K) (frozen_mono hNK) (rfl : (frozen K).card = m)
  obtain ⟨a,ha⟩ := prepare_table hshort
  obtain ⟨u,hu⟩ := pad_list (ha K.one_mem) Y (hY.trans ha) (hb _ hsize)
  obtain ⟨z,hz⟩ := choose_allowed P q
  have hsc : S.card ≤ m / 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    (by unfold m; omega)
  obtain ⟨v,hv'⟩ := pad_list (one_allowed z) S (hS.trans hz) hsc
  have hvc : V.card ≤ d * digit n := by unfold digit; exact_mod_cast hv
  have hfree : (W ∪ V).card ≤ extra n m q k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hW (hvc.trans (Nat.mul_le_mul_right _ hd)))
  obtain ⟨w,hw⟩ := pad_list (show (1 : Sym n) ∈ (Set.univ : Set (Sym n)) from Set.mem_univ _)
    (W ∪ V) (Set.subset_univ _) hfree
  refine ⟨m,hm,(e,N',⟨a,u⟩,⟨z,v⟩,w),?_⟩
  change N'.val.map (Equiv.Perm.viaEmbeddingHom e) ⊔ fromList u ⊔ fromList v ⊔ fromList w = H
  rw [he,hu,hv',hw,hKY,Finset.coe_union,Subgroup.closure_union,← sup_assoc,
    sup_right_comm K (Subgroup.closure (S : Set (Sym n))),hall]
  exact le_antisymm (sup_le hJ ((Subgroup.closure_le _).mpr hV)) hgen

end OMA.Lane
end

/- Cardinality of the space of descriptions -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

variable {D b : ℕ}

theorem sigma_bound {α : Type} [Finite α] (T : α → Type) [∀ a, Finite (T a)]
    {u : ℕ} (h : ∀ a, Nat.card (T a) ≤ u) :
    Nat.card (Σ a, T a) ≤ Nat.card α * u := by
  let := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := univ) (fun a _ => h a)

theorem le_two_pow (a : ℕ) : a + 1 ≤ 2^a := by
  simpa using two_pow_pred (a+1) (by omega)

theorem le_digit (a : ℕ) : a ≤ 2 ^ digit a :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le

theorem perm_cost (n : ℕ) : Nat.card (Sym n) ≤ 2^(digit n * n) := by
  rw [Nat.card_perm,Nat.card_fin,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (le_digit _) _)

theorem embed_cost : Nat.card (Fin (n-m) ↪ Fin n) ≤ 2^(digit n * n) := by
  let f (e : Fin (n-m) ↪ Fin n) : Fin (n-m) → Fin n := fun a => e a
  have hf : Function.Injective f := fun _ _ h => Function.Embedding.ext fun a => congrFun h a
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_mul]
  exact (Nat.pow_le_pow_left (le_digit _) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _))

theorem taped_cost : Nat.card (Taped n D b) ≤ 2^(digit n * D * n + D*n*b) := by
  rw [pow_add]
  refine (sigma_bound (fun a : Table n D => Fin b → inTable a) (u := 2^(D*n*b)) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro a
    rw [Nat.card_fun,Nat.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left ((table_count a).trans
      (Nat.pow_le_pow_left ((Nat.le_succ _).trans (le_two_pow _)) _)) _
  · rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_digit _) _) _

theorem restricted_cost : Nat.card (Restricted n q m) ≤
    2^((digit n * n) * (q+1) + (q+n) * (m/32)) := by
  rw [pow_add]
  refine (sigma_bound (fun z : Fin (q+1) → Sym n => Fin (m/32) → allowed z)
    (u := 2^((q+n)*(m/32))) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro z
    rw [Nat.card_fun,Nat.card_fin,pow_mul,pow_add]
    exact Nat.pow_le_pow_left ((allowed_count z).trans
      (Nat.mul_le_mul_right _ (le_two_pow _))) _
  · rw [Nat.card_fun,Nat.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (perm_cost n) _

theorem free_cost (u : ℕ) : Nat.card (FreeWords n u) ≤ 2^((digit n * n) * u) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_congr (Equiv.Set.univ (Sym n)),pow_mul]
  exact Nat.pow_le_pow_left (perm_cost n) _

def bits (n m D b q k : ℕ) : ℕ :=
  digit n * n + (digit n * D * n + D*n*b) +
    ((digit n * n) * (q+1) + (q+n) * (m/32)) + (digit n * n) * extra n m q k

theorem descr_cost :
    Nat.card (Descr n m D b q k) ≤ Nat.card (Nil (n-m)) * 2^bits n m D b q k := by
  unfold Descr
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod]
  refine (Nat.mul_le_mul embed_cost (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul taped_cost
    (Nat.mul_le_mul restricted_cost (free_cost _))))).trans ?_
  unfold bits
  rw [pow_add 2 (_ + _ + _) _,pow_add 2 (_ + _) _,pow_add 2 (digit n * n) _]
  exact le_of_eq (by ac_rfl)

theorem total_cost (h : ∀ H : Subgroup (Sym n), ∃ m ≤ n,
    ∃ r : Descr n m D b q k, decode r = H) :
    ∃ m ≤ n, Nat.card (Subgroup (Sym n)) ≤ Nat.card (Nil (n-m)) * 2^(n+bits n m D b q k) := by
  let T (i : Fin (n+1)) := Descr n i.val D b q k
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => Nat.card (T j)) univ_nonempty
  have hs (H : Subgroup (Sym n)) : ∃ j, ∃ t : T j, decode t = H := by
    obtain ⟨m,hm,t,ht⟩ := h H
    exact ⟨⟨m,Nat.lt_succ_of_le hm⟩,t,ht⟩
  have hc (j : Fin (n+1)) : 1 * Nat.card (T j) ≤ Nat.card (T i) := by
    rw [one_mul]
    exact hi j (mem_univ _)
  have ht := code_count T (fun _ r => decode r) hs hc
  rw [one_mul,Nat.card_fin] at ht
  refine ⟨i.val,Nat.le_of_lt_succ i.isLt,ht.trans ?_⟩
  refine (Nat.mul_le_mul (le_two_pow _) (descr_cost (m := i.val))).trans ?_
  rw [pow_add 2 n]
  exact le_of_eq (by ac_rfl)

end OMA.Lane
end

/- Choosing the prime cutoff and bounding the number of bits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

theorem eighth_bound (k : ℕ) : (k+1)^8 ≤ 16^8 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k+1+1 ≤ 16
    · exact (Nat.pow_le_pow_left h _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have hratio : (k+1+1)^8 ≤ 2*(k+1)^8 := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^8)
        calc
          _ = (16 * (k+1+1))^8 := (mul_pow _ _ _).symm
          _ ≤ (17 * (k+1))^8 := Nat.pow_le_pow_left (by omega) _
          _ = 17^8 * (k+1)^8 := mul_pow _ _ _
          _ ≤ 16^8 * 2 * (k+1)^8 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := mul_assoc _ _ _
      refine hratio.trans ((Nat.mul_le_mul_left 2 ih).trans ?_)
      rw [pow_succ 2 k]
      exact le_of_eq (by ac_rfl)

theorem digit_bound (hn : 0 < n) {i : ℕ} (hi : i ≤ 4) :
    (digit n : ℝ)^i ≤ 65536 * Real.sqrt n := by
  have h := (eighth_bound (Nat.log 2 n)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne'))
  have h' : (digit n : ℝ)^8 ≤ 16^8 * n := by unfold digit; exact_mod_cast h
  have hl : (1 : ℝ) ≤ digit n := by exact_mod_cast (show 1 ≤ digit n by unfold digit; omega)
  refine (pow_le_pow_right₀ hl hi).trans ?_
  have hz : 0 ≤ (digit n : ℝ)^4 := by positivity
  have hs : 0 ≤ 65536 * Real.sqrt n := by positivity
  have hsq : ((digit n : ℝ)^4)^2 ≤ (65536 * Real.sqrt n)^2 := by
    rw [← pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    norm_num at h'
    exact h'
  nlinarith only [hsq,hz,hs]

def limit (n : ℕ) : ℕ := 32 * digit n ^ 2

def lengthBound (n C : ℕ) : ℕ := digit n * (C+1)

theorem limit_pos (n : ℕ) : 0 < limit n := by unfold limit digit; positivity

theorem length_big (n C : ℕ) : n^(C+1) < 2^lengthBound n C := by
  rw [lengthBound,pow_mul]
  exact pow_lt_pow_left₀ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    (Nat.zero_le _) (Nat.succ_ne_zero C)

def overhead (L C D b : ℕ) : ℕ :=
  1 + (D+2)*L + D*b + 32*L^3 + 32*L^2 + (C+1)*(32*L^4 + L^2)

theorem budget {D b : ℕ} (hm : m ≤ n) :
    16 * (n+bits n m D b (limit n) (lengthBound n C)) ≤
      16*n*overhead (digit n) C D b + n*m := by
  have h₁ := Nat.mul_le_mul_left n (Nat.div_mul_le_self m 32)
  have h₂ := Nat.mul_le_mul_left n (Nat.div_mul_le_self m (limit n))
  have h₃ := Nat.mul_le_mul_left (limit n) ((Nat.div_le_self m 32).trans hm)
  unfold bits overhead extra lengthBound
  unfold limit at *
  linarith only [h₁,h₂,h₃]

def constantCost (C D : ℕ) (B : ℝ) : ℝ :=
  1 + (D+2:ℝ)*65536 + D*(B+D.factorial) + 32*65536 + 32*65536 +
    (C+1:ℝ)*(32*65536 + 65536)

theorem overhead_le {D b : ℕ} {B : ℝ} (hn : 0 < n) (_hB : 0 ≤ B)
    (hb : (b:ℝ) ≤ B * Real.sqrt n + D.factorial) :
    (overhead (digit n) C D b : ℝ) ≤ constantCost C D B * Real.sqrt n := by
  have hs : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hb' : (b:ℝ) ≤ (B+D.factorial) * Real.sqrt n := by
    rw [add_mul]
    exact hb.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs))
  have h1 : (digit n : ℝ) ≤ 65536 * Real.sqrt n := by
    simpa using digit_bound hn (i:=1) (by decide)
  have h2 := digit_bound hn (i:=2) (by decide)
  have h3 := digit_bound hn (i:=3) (by decide)
  have h4 := digit_bound hn (i:=4) (by decide)
  unfold overhead
  push_cast
  calc
    _ ≤ Real.sqrt n + (D+2:ℝ)*(65536 * Real.sqrt n) + D*((B+D.factorial) * Real.sqrt n) +
        32*(65536 * Real.sqrt n) + 32*(65536 * Real.sqrt n) +
        (C+1:ℝ)*(32*(65536 * Real.sqrt n) + 65536 * Real.sqrt n) := by gcongr
    _ = _ := by unfold constantCost; ring

end OMA.Lane
end

/- Combining the count with the assumed nilpotent bound -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

theorem nil_small (hm : m ≤ 1) : Nat.card (Nil m) ≤ 1 := by
  let _ : Subsingleton (Fin m) := Finite.card_le_one_iff_subsingleton.mp (by simpa using hm)
  let _ : Subsingleton (Sym m) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
  let _ : Subsingleton (Subgroup (Sym m)) := Subgroup.subsingleton_iff.mpr inferInstance
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

theorem nil_est_mono {g : ℕ → ℝ} (hg : Monotone g)
    (hnil : ∀ j : ℕ, (Nat.card (Nil j) : ℝ) ≤ (2:ℝ)^((j:ℝ)^2/16 + g j)) (hs : m ≤ n) :
    (Nat.card (Nil m) : ℝ) ≤ (2:ℝ)^((m:ℝ)^2/16 + g n) := by
  refine (hnil m).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact add_le_add le_rfl (hg hs)

theorem exponents_mono {D b : ℕ} {B : ℝ} {g : ℕ → ℝ} (hn : 1 < n) (hm : m ≤ n) (hB : 0 ≤ B)
    (hb : (b:ℝ) ≤ B * Real.sqrt n + D.factorial) :
    ((n-m:ℕ):ℝ)^2/16 + g n +
        (↑(n+bits n m D b (limit n) (lengthBound n C)) : ℝ) ≤
    (n:ℝ)^2/16 + g n + constantCost C D B * ((n:ℝ) * Real.sqrt n) := by
  have hn' : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hbu : (16:ℝ) * (↑(n+bits n m D b (limit n) (lengthBound n C)) : ℝ) ≤
      16*n*(overhead (digit n) C D b : ℝ) + n*m := by
    exact_mod_cast budget (C:=C) (D:=D) (b:=b) hm
  have ho := mul_le_mul_of_nonneg_left (overhead_le (C:=C) hn' hB hb) hn0.le
  rw [Nat.cast_sub hm]
  linarith only [hbu,ho,mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m)]

theorem finalBound_mono (seed : SeedBound) :
    ∃ κ : ℝ, ∀ g : ℕ → ℝ, Monotone g →
    (∀ n : ℕ, (Nat.card (Nil n) : ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + g n)) →
    ∀ n : ℕ, (Nat.card (Subgroup (Sym n)) : ℝ) ≤
      (2:ℝ)^((n:ℝ)^2/16 + g n + κ * ((n:ℝ) * Real.sqrt n)) := by
  obtain ⟨C,hC,h⟩ := uniform_grid (e:=1/65536) (by norm_num)
  let D := (2*C).factorial+1
  obtain ⟨B,hB,hs⟩ := seed D
  have hκ0 : 0 ≤ constantCost C D B := by unfold constantCost; positivity
  refine ⟨constantCost C D B, fun g hg hnil n => ?_⟩
  by_cases hn : 1 < n
  · let b := ⌊B * Real.sqrt n + D.factorial⌋₊
    have hfloor : ∀ u : ℕ, (u:ℝ) ≤ B * Real.sqrt n + D.factorial → u ≤ b :=
      fun _ hu => Nat.le_floor hu
    have henc := encode (C:=C) h (by omega) (limit_pos n) (length_big n C) hs hfloor
    obtain ⟨m,hm,hcount⟩ := total_cost henc
    let r := n + bits n m D b (limit n) (lengthBound n C)
    have hcount' : (Nat.card (Subgroup (Sym n)) : ℝ) ≤
        (Nat.card (Nil (n-m)) : ℝ) * (2:ℝ)^r := by exact_mod_cast hcount
    refine hcount'.trans ((mul_le_mul_of_nonneg_right
      (nil_est_mono hg hnil (Nat.sub_le n m)) (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_)
    rw [← Real.rpow_natCast (2:ℝ) r,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (exponents_mono (C:=C) (b:=b) hn hm hB (Nat.floor_le (by positivity)))
  · have hle : n ≤ 1 := Nat.le_of_not_lt hn
    have hsub : Subsingleton (Fin n) := Finite.card_le_one_iff_subsingleton.mp (by simpa using hle)
    have hsym : Subsingleton (Sym n) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
    have hcard_eq : Nat.card (Subgroup (Sym n)) ≤ Nat.card (Nil n) := by
      refine Nat.card_le_card_of_injective (fun H => ⟨H, ?_⟩) (fun _ _ h => congrArg Subtype.val h)
      have : Subsingleton H := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      infer_instance
    have h1 : (Nat.card (Subgroup (Sym n)) : ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + g n) :=
      (show (Nat.card (Subgroup (Sym n)) : ℝ) ≤ (Nat.card (Nil n) : ℝ) by exact_mod_cast hcard_eq).trans (hnil n)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hterm : 0 ≤ constantCost C D B * ((n : ℝ) * Real.sqrt n) := by positivity
    linarith

end OMA.Lane
end

theorem RoneyDougalTracey.case4 :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.H2 := by
  exact OMA.Lane.finalBound_mono OMA.Lane.seedBound
end

private theorem total_count : type_of% @Erdos1162.erdos_1162.variants.roney_dougal_tracey :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1.main RoneyDougalTracey.case2
    (OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.main RoneyDougalTracey.case3 RoneyDougalTracey.case4)


open Filter Asymptotics
open scoped Topology

-- The one-generator description is also used in the target reduction.
private theorem cyclic_iff_tuple (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    IsCyclic H ↔ ∃ t : Fin 1 → Equiv.Perm (Fin n), Subgroup.closure (Set.range t) = H := by
  rw [H.isCyclic_iff_exists_zpowers_eq_top]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun _ ↦ g, by rw [Set.range_const, ← Subgroup.zpowers_eq_closure, hg]⟩
  · rintro ⟨t, ht⟩
    have ht' : t = fun _ ↦ t 0 := funext fun i ↦ congrArg t (Subsingleton.elim i 0)
    rw [ht', Set.range_const, ← Subgroup.zpowers_eq_closure] at ht
    exact ⟨t 0, ht⟩


private theorem noncyclic_from_total
    (hTotal : type_of% @Erdos1162.erdos_1162.variants.roney_dougal_tracey) :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2.H2 := by
  classical
  let C : ℕ → ℕ := fun n ↦ Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsCyclic H}
  let D : ℕ → ℕ := fun n ↦ Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCyclic H}
  let q : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 / 16
  have hCcard (n : ℕ) : C n = Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
      ∃ t : Fin 1 → Equiv.Perm (Fin n), Subgroup.closure (Set.range t) = H} :=
    Nat.card_congr (Equiv.subtypeEquivRight (cyclic_iff_tuple n))
  have hsum (n : ℕ) : Erdos1162.f n = C n + D n := by
    letI : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective ((↑) : Subgroup (Equiv.Perm (Fin n)) → Set (Equiv.Perm (Fin n))) SetLike.coe_injective
    simpa only [Erdos1162.f, Nat.card_sum, C, D] using
      (Nat.card_congr (Equiv.sumCompl (fun H : Subgroup (Equiv.Perm (Fin n)) ↦ IsCyclic H))).symm
  have hc : (fun n ↦ Real.logb 2 (C n : ℝ)) =o[atTop] q :=
    (OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2.bounded_generation 1).congr_left (fun n ↦ by rw [hCcard n])
  change (fun n ↦ Real.logb 2 (Erdos1162.f n : ℝ) - q n) =o[atTop] q at hTotal
  have herr : (fun n ↦ Real.logb 2 (Erdos1162.f n : ℝ) - Real.logb 2 (D n : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    apply IsBigO.of_bound'
    filter_upwards [isLittleO_iff.mp hc (show (0 : ℝ) < 1 / 4 by norm_num),
      isLittleO_iff.mp hTotal (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop (8 : ℕ)] with n hc' hf' hn
    have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    have hq : 4 ≤ q n := by dsimp [q]; nlinarith [sq_nonneg ((n : ℝ)-8)]
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ q n)] at hc' hf'
    have hcl := (le_abs_self (Real.logb 2 (C n : ℝ))).trans hc'
    have hfl := (abs_le.mp hf').1
    have hpos : (0 : ℝ) < Erdos1162.f n := by
      by_contra! h
      have hz := le_antisymm h (Nat.cast_nonneg _)
      rw [hz, Real.logb_zero] at hfl
      linarith
    have heq : (Erdos1162.f n : ℝ) = (C n : ℝ) + (D n : ℝ) := by exact_mod_cast hsum n
    have hCD : (C n : ℝ) ≤ (D n : ℝ) := by
      by_contra! h
      have hcp : (0 : ℝ) < C n := (Nat.cast_nonneg (D n)).trans_lt h
      have hlt : (Erdos1162.f n : ℝ) < 2 * C n := by linarith
      have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hlt.le
      rw [Real.logb_mul (by norm_num) hcp.ne', Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hu
      linarith
    have hp : (0:ℝ) < D n := by linarith
    have hlo : (D n : ℝ) ≤ (Erdos1162.f n : ℝ) := by
      rw [heq]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hhi : (Erdos1162.f n : ℝ) ≤ 2 * (D n : ℝ) := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hlo
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hp.trans_le hlo) hhi
    rw [Real.logb_mul (by norm_num) hp.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hu
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hl), norm_one]
    linarith
  have hqtop : Tendsto q atTop atTop :=
    ((tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num)
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] q :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hqtop))
  change (fun n ↦ Real.logb 2 (D n : ℝ) - q n) =o[atTop] q
  exact (hTotal.sub (herr.trans_isLittleO hone)).congr_left (fun n ↦ by simp)

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2.H2 := noncyclic_from_total total_count
