import OMAStatements.S_mo_26294

namespace OMA.S_mo_26294

private theorem binaryCover_iff_kernel (n r : ℕ) (B : Set (Set (Fin n))) : HasBinaryCover B r ↔
      ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
          ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0 := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    let T := Fintype.linearCombination (ZMod 2) v
    refine ⟨T.ker, ?_, ?_⟩
    · rw [T.quotKerEquivRange.finrank_eq]
      simpa using T.range.finrank_le
    · intro S hS x hx hxs
      have hsum : ∑ i : S, x i.val • v i.val = 0 := by
        have hpartition := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => x i • v i)
        have hout : ∑ i : {i // i ∉ S}, x i.val • v i.val = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hxs _ i.property, zero_smul]
        rw [hout, add_zero] at hpartition
        exact hpartition.trans (show T x = 0 from hx)
      have hs := Fintype.linearIndependent_iff.mp (hv S hS) (fun i => x i.val) hsum
      funext i
      by_cases hi : i ∈ S
      · exact hs ⟨i,hi⟩
      · exact hxs _ hi
  · rintro ⟨K,hK,hs⟩
    obtain ⟨f,hf⟩ : ∃ f : ((Fin n → ZMod 2) ⧸ K) →ₗ[ZMod 2] (Fin r → ZMod 2),
        Function.Injective f := finrank_le_iff_exists_linearMap.mp (by simpa using hK)
    refine ⟨fun i => f (K.mkQ (Pi.single i 1)), ?_⟩
    intro S hS
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let x : Fin n → ZMod 2 := ∑ j : S, c j • Pi.single j.val 1
    have hfx : f (K.mkQ x) = 0 := by simpa [x, map_sum] using hc
    have hx : x ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      apply hf
      simpa using hfx
    have hzero := hs S hS x hx (fun a ha => by
      simp only [x, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      exact Finset.sum_eq_zero fun j _ => by simp [show a ≠ j.val from fun he => ha (he ▸ j.property)])
    have hi := congrFun hzero i.val
    simpa [x, Finset.sum_apply, Pi.single_apply, ← Subtype.ext_iff] using hi


private theorem test_edges {n m : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n → Fin m → ZMod 2) :
    (∀ S ∈ singletonAndEdgeSets G, LinearIndependent (ZMod 2) (fun i : S => v i)) ↔
      (∀ i, v i ≠ 0) ∧ (∀ ⦃i j⦄, G.Adj i j → v i ≠ v j) := by
  constructor
  · intro h
    have nz (i) : v i ≠ 0 := (linearIndepOn_singleton_iff (ZMod 2)).mp
      (h {i} (Or.inl ⟨i,rfl⟩))
    refine ⟨nz, fun {i j} hij => ?_⟩
    have hh := (linearIndepOn_pair_iff (K := ZMod 2) v hij.ne (nz i)).mp
      (h {i,j} (Or.inr ⟨i,j,hij,rfl⟩)) 1
    simpa using hh
  · rintro ⟨hn,ha⟩ S (⟨i,rfl⟩ | ⟨i,j,hij,rfl⟩)
    · exact (linearIndepOn_singleton_iff (ZMod 2)).mpr (hn i)
    · apply (linearIndepOn_pair_iff (K := ZMod 2) v hij.ne (hn i)).mpr
      intro c
      have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hc c with rfl | rfl
      · simpa using (hn j).symm
      · simpa using ha hij

private theorem binaryColors (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasBinaryCover (singletonAndEdgeSets G) r ↔ G.Colorable (2^r-1) := by
  classical
  let C := {v : Fin r → ZMod 2 // v ≠ 0}
  have hc : Fintype.card C = 2^r-1 := by
    change Fintype.card {v : Fin r → ZMod 2 // ¬ v = 0} = _
    rw [Fintype.card_subtype_compl]
    simp
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨hn,he⟩ := (test_edges G v).mp hv
    let color := SimpleGraph.Coloring.mk (fun i => (⟨v i,hn i⟩ : C))
      (fun {_ _} h e => he h (congrArg Subtype.val e))
    rw [← hc]
    exact color.colorable
  · intro hg
    let c := hg.toColoring (α := C) hc.ge
    refine ⟨fun i => (c i).val, (test_edges G (fun i => (c i).val)).mpr ⟨fun i => (c i).property, ?_⟩⟩
    exact fun {_ _} h e => c.valid h (Subtype.ext e)

private def ends {m : ℕ} (a b : Fin m) (j : Fin m) : ZMod 2 :=
  (if a = j then 1 else 0) + (if b = j then 1 else 0)

private theorem ends_loop {m : ℕ} (a : Fin m) : ends a a = 0 := by
  ext j
  by_cases h : a = j
  · simp [ends,h]; decide
  · simp [ends,h]

private theorem ends_indicator {m : ℕ} {a b : Fin m} (h : a ≠ b) (j : Fin m) :
    ends a b j = if j ∈ ({a,b} : Finset (Fin m)) then 1 else 0 := by
  by_cases ha : j = a <;> by_cases hb : j = b <;> simp_all [ends,eq_comm]

private theorem ends_ne_zero {m : ℕ} {a b : Fin m} (h : a ≠ b) : ends a b ≠ 0 := by
  intro e
  have hh := congrFun e a
  simp [ends,h.symm] at hh

private theorem ends_eq_iff {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d) :
    ends a b = ends c d ↔ ({a,b} : Finset _) = {c,d} := by
  constructor
  · intro h
    ext j
    have e := congrFun h j
    rw [ends_indicator hab, ends_indicator hcd] at e
    by_cases hj : j ∈ ({a,b} : Finset _) <;> by_cases hk : j ∈ ({c,d} : Finset _) <;>
      simp_all only [if_true,if_false, one_ne_zero, zero_ne_one]
  · intro h
    funext j
    simp only [ends_indicator hab, ends_indicator hcd, h]

private theorem graphicColors (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasGraphicCover (singletonAndEdgeSets G) r ↔ G.Colorable ((r+1).choose 2) := by
  classical
  let C := {s : Finset (Fin (r+1)) // s.card = 2}
  have hc : Fintype.card C = (r+1).choose 2 := by
    simp [C]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨hn,he⟩ := (test_edges G (fun i => ends (a i) (b i))).mp h
    have hab (i) : a i ≠ b i := fun e => hn i (by rw [e,ends_loop])
    let col : Fin n → C := fun i => ⟨{a i,b i}, by simp [hab i]⟩
    have valid {i j} (hij : G.Adj i j) : col i ≠ col j := fun e =>
      he hij ((ends_eq_iff (hab i) (hab j)).mpr (congrArg Subtype.val e))
    rw [← hc]
    exact (SimpleGraph.Coloring.mk col valid).colorable
  · intro h
    let c := h.toColoring (α := C) hc.ge
    have hpair (i : Fin n) := Finset.card_eq_two.mp (c i).property
    choose a b hab he using hpair
    refine ⟨a,b,(test_edges G (fun i => ends (a i) (b i))).mpr ⟨fun i => ends_ne_zero (hab i),?_⟩⟩
    intro i j hij eq
    apply c.valid hij
    apply Subtype.ext
    rw [he i, he j]
    exact (ends_eq_iff (hab i) (hab j)).mp eq


end OMA.S_mo_26294

open OMA.S_mo_26294 in
theorem OMA.solution : type_of% @OMA.S_mo_26294.main := by
  exact ⟨binaryCover_iff_kernel, fun n r G => ⟨binaryColors n r G, graphicColors n r G⟩⟩
