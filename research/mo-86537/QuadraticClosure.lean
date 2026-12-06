import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Matrix

namespace MO86537
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Images of the generating matrices under a one-column evaluation map. -/
def evalSpan (G : J → Matrix I I K) (v : I → K) : Submodule K (I → K) :=
  Submodule.span K (Set.range fun j => G j *ᵥ v)

/-- Failure of membership has a rank-one separating certificate. -/
theorem separates_iff (G : J → Matrix I I K) (T : Matrix I I K) :
    (∃ v, T *ᵥ v ∉ evalSpan G v) ↔
      ∃ (u v : I → K), u ⬝ᵥ T *ᵥ v ≠ 0 ∧ ∀ j, u ⬝ᵥ G j *ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨f,hn,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    let u : I → K := fun i => f (Pi.single i 1)
    have hu (w : I → K) : u ⬝ᵥ w = f w := by
      conv_rhs => rw [← Finset.univ_sum_single w, map_sum]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      have h : Pi.single i (w i) = (w i) • Pi.single i (1 : K) := by
        ext j
        by_cases hij : i = j <;> simp [hij]
      rw [h, map_smul]
      exact mul_comm _ _
    refine ⟨u,v,by rwa [hu],fun j => ?_⟩
    rw [hu]
    have hj : G j *ᵥ v ∈ evalSpan G v := Submodule.subset_span ⟨j,rfl⟩
    have := Submodule.mem_map_of_mem (f := f) hj
    simpa [hf] using this
  · rintro ⟨u,v,hn,hg⟩
    refine ⟨v,fun hv => hn ?_⟩
    let f : (I → K) →ₗ[K] K := dotProductBilin K K u
    have hk : evalSpan G v ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hg j
    exact hk hv

/-- Adjoin constraints synchronizing the two factors, using homogeneous coordinate o. -/
def synchronize (o : I) (Q : J → Matrix I I K) : J ⊕ I → Matrix I I K
  | .inl j => Q j
  | .inr i => Matrix.single i o 1 - Matrix.single o i 1

/-- Computing the one-column closure decides feasibility of every finite quadratic system. -/
theorem quadratic_reduction (o : I) (Q : J → Matrix I I K) :
    (∃ v, (Matrix.single o o (1 : K)) *ᵥ v ∉ evalSpan (synchronize o Q) v) ↔
      ∃ x : I → K, x o = 1 ∧ ∀ j, x ⬝ᵥ Q j *ᵥ x = 0 := by
  rw [separates_iff]
  have entry (u v : I → K) (i j : I) :
      u ⬝ᵥ (Matrix.single i j (1 : K)) *ᵥ v = v j * u i := by
    rw [Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single_one, one_mul, smul_eq_mul]
  constructor
  · rintro ⟨u,v,hn,hg⟩
    rw [entry] at hn
    obtain ⟨hv,hu⟩ := mul_ne_zero_iff.mp hn
    have he (i : I) : v o * u i = v i * u o := by
      have hh := hg (Sum.inr i)
      simpa only [synchronize, sub_mulVec, dotProduct_sub, entry, sub_eq_zero] using hh
    let x := (v o)⁻¹ • v
    have hx : x o = 1 := by simp [x,hv]
    have hy : u = u o • x := by
      funext i
      change u i = u o * ((v o)⁻¹ * v i)
      field_simp
      linear_combination he i
    have hz : v = v o • x := by simp [x, smul_smul, hv]
    refine ⟨x,hx,fun j => ?_⟩
    have hh : u ⬝ᵥ Q j *ᵥ v = 0 := hg (.inl j)
    conv_lhs at hh => rw [hy, hz]
    simpa [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu, hv] using hh
  · rintro ⟨x,hx,hq⟩
    refine ⟨x,x,by simp [entry,hx],?_⟩
    rintro (j | i)
    · exact hq j
    · simp [synchronize, sub_mulVec, dotProduct_sub, entry,hx]


/-- Matrix-algebra homomorphisms from the left regular module to one column
are precisely the K-linear maps commuting with all left multiplications. -/
def closureContains (W : Submodule K (Matrix I I K)) (T : Matrix I I K) : Prop :=
  ∀ f : Matrix I I K →ₗ[K] (I → K),
    (∀ A B, f (A * B) = A *ᵥ f B) → f T ∈ W.map f

theorem closure_iff (G : J → Matrix I I K) (T : Matrix I I K) :
    closureContains (Submodule.span K (Set.range G)) T ↔
      ∀ v, T *ᵥ v ∈ evalSpan G v := by
  let ev (v : I → K) : Matrix I I K →ₗ[K] (I → K) := (Matrix.mulVecBilin K K).flip v
  have he (v : I → K) : (Submodule.span K (Set.range G)).map (ev v) = evalSpan G v := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  constructor
  · intro hc v
    rw [← he v]
    apply hc (ev v)
    intro A B
    exact (Matrix.mulVec_mulVec _ _ _).symm
  · intro h f hf
    have hv (A : Matrix I I K) : f A = ev (f 1) A := by simpa [ev] using hf A 1
    have heq : f = ev (f 1) := LinearMap.ext hv
    have hh := h (f 1)
    rw [← he (f 1)] at hh
    change ev (f 1) T ∈ _ at hh
    simpa only [← heq] using hh

theorem quadratic_closure (o : I) (Q : J → Matrix I I K) :
    ¬closureContains (Submodule.span K (Set.range (synchronize o Q))) (Matrix.single o o 1) ↔
      ∃ x : I → K, x o = 1 ∧ ∀ j, x ⬝ᵥ Q j *ᵥ x = 0 := by
  classical
  rw [closure_iff, not_forall, quadratic_reduction]

#print axioms quadratic_closure

end MO86537
