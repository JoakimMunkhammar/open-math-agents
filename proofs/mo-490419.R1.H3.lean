import OMAReductions.R_mo_490419_R1
import Mathlib

-- Credit: @JoakimMunkhammar
/-!
Global existence, continuous differentiability and uniqueness of the flow
of a bounded C¹ vector field on Euclidean three-space. This proves the third
hypothesis in @para1lel's annular plug construction (OMA pull 253096).

The local smooth flow theorem and its supporting lemmas below are adapted from
@glaroton's lc-analysis, LocallyConvexAnalysis/ODE/Flow.lean (revision 0188d8946eee2bedbc1cea4ee194e0c5f454fb50).
Changes for the target toolchain include naming the compact time interval,
using Mathlib as the import and setting a per-declaration heartbeat limit.
https://github.com/glaroton/lc-analysis/blob/0188d8946eee2bedbc1cea4ee194e0c5f454fb50/LocallyConvexAnalysis/ODE/Flow.lean

Retained NOTICE of lc-analysis:
lc-analysis
Copyright 2026 glaroton (https://github.com/glaroton)

This product is a formalization, in Lean 4 and Mathlib, of mathematics due to the authors cited
in its source files and documentation. The Apache License 2.0 applies to the Lean code and the
documentation of this repository; it does not claim, and cannot confer, any authorship of the
mathematical results, which belong to their original authors.

The Lean proofs were written by the AI assistant Claude (Anthropic) under the direction of
@glaroton, who chose the program, the framework and the references and reviewed the
results. Every proof is checked by Lean's kernel.

The Apache 2.0 license applying to that portion follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace LocallyConvex.Analysis

/-! ### Uniform continuity near a compact set -/

/-- A map continuous on an open neighbourhood `U` of a compact set `K` is uniformly continuous
near `K`: for every `ε > 0` there is `δ > 0` such that every point at distance `< δ` from a point
`x ∈ K` lies in `U` and its image is at distance `< ε` from the image of `x`. -/
theorem exists_forall_dist_lt_of_isCompact {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : X → Y} (hg : ContinuousOn g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → y ∈ U ∧ dist (g y) (g x) < ε := by
  set c : X → Set X := fun p ↦ U ∩ g ⁻¹' ball (g p) (ε / 2)
  have hc : ∀ p, IsOpen (c p) := fun p ↦ hg.isOpen_inter_preimage hU isOpen_ball
  have hcov : K ⊆ ⋃ p, c p := fun x hx ↦
    mem_iUnion.2 ⟨x, hKU hx, mem_ball_self (half_pos hε)⟩
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric hK hc hcov
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  obtain ⟨p, hp⟩ := H x hx
  have hy' := hp (mem_ball.2 hy)
  have hx' := hp (mem_ball_self hδ)
  refine ⟨hy'.1, ?_⟩
  calc dist (g y) (g x) ≤ dist (g y) (g p) + dist (g x) (g p) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy'.2 hx'.2
    _ = ε := add_halves ε

/-! ### Superposition operators on `C(K, E)` with the sup norm -/

section Superposition

variable {𝕜 : Type*} [RCLike 𝕜]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

variable (K) in
/-- The continuous maps `K → E` with values in `U`. -/
def mapsInto (U : Set E) : Set C(K, E) :=
  {γ | ∀ s, γ s ∈ U}

open scoped Classical in
/-- The **superposition operator** `γ ↦ f ∘ γ` on `C(K, E)` (with the junk value `0` when `f ∘ γ`
is not continuous; this never happens on `mapsInto K U` if `f` is continuous on `U`). -/
def superpose (f : E → F) (γ : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

omit [CompactSpace K] in
/-- On curves with values in `U`, the superposition operator of a map continuous on `U` is
`γ ↦ f ∘ γ`. -/
theorem superpose_apply {f : E → F} {U : Set E} (hf : ContinuousOn f U) {γ : C(K, E)}
    (hγ : γ ∈ mapsInto K U) (s : K) : superpose f γ s = f (γ s) := by
  have h : Continuous (f ∘ γ) := hf.comp_continuous γ.continuous hγ
  simp [superpose, h]

/-- Uniform continuity of `g` near the image of `γ ∈ mapsInto K U`. -/
theorem exists_forall_dist_lt_of_mem_mapsInto {G : Type*} [PseudoMetricSpace G] {U : Set E}
    (hU : IsOpen U) {g : E → G} (hg : ContinuousOn g U) {γ : C(K, E)} (hγ : γ ∈ mapsInto K U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s, ∀ y, dist y (γ s) < δ → y ∈ U ∧ dist (g y) (g (γ s)) < ε := by
  obtain ⟨δ, hδ, H⟩ := exists_forall_dist_lt_of_isCompact (isCompact_range γ.continuous) hU
    (range_subset_iff.2 hγ) hg hε
  exact ⟨δ, hδ, fun s y hy ↦ H _ (mem_range_self s) y hy⟩

/-- `mapsInto K U` is open in the sup norm if `U` is open. -/
theorem isOpen_mapsInto {U : Set E} (hU : IsOpen U) : IsOpen (mapsInto K U) := by
  refine Metric.isOpen_iff.2 fun γ hγ ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_forall_dist_lt_of_mem_mapsInto hU continuousOn_id hγ one_pos
  exact ⟨δ, hδ, fun γ' hγ' s ↦
    (H s _ ((ContinuousMap.dist_apply_le_dist (f := γ') (g := γ) s).trans_lt (mem_ball.1 hγ'))).1⟩

/-- Superposition with a map continuous on `U` is continuous on `mapsInto K U`. -/
theorem continuousOn_superpose {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContinuousOn g U) :
    ContinuousOn (superpose g) (mapsInto K U) := by
  refine Metric.continuousOn_iff.2 fun γ hγ ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_forall_dist_lt_of_mem_mapsInto hU hg hγ (half_pos hε)
  refine ⟨δ, hδ, fun γ' hγ' hd ↦ ?_⟩
  refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun s ↦ ?_).trans_lt (half_lt_self hε)
  rw [superpose_apply hg hγ', superpose_apply hg hγ]
  exact (H s _ ((ContinuousMap.dist_apply_le_dist (f := γ') (g := γ) s).trans_lt hd)).2.le

variable (𝕜 K E F) in
/-- Pointwise application `(A, γ) ↦ (s ↦ A s (γ s))`, as a continuous bilinear map
`C(K, L(E, F)) × C(K, E) → C(K, F)`. -/
def pointwiseApply : C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (A : C(K, E →L[𝕜] F)) (γ : C(K, E)) ↦
      (⟨fun s ↦ A s (γ s), A.continuous.clm_apply γ.continuous⟩ : C(K, F)))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp))
    1 fun A γ ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
      exact ((A s).le_opNorm (γ s)).trans
        (mul_le_mul (A.norm_coe_le_norm s) (γ.norm_coe_le_norm s) (norm_nonneg _)
          (norm_nonneg A))

/-- `pointwiseApply` evaluates pointwise. -/
@[simp]
theorem pointwiseApply_apply (A : C(K, E →L[𝕜] F)) (γ : C(K, E)) (s : K) :
    pointwiseApply 𝕜 K E F A γ s = A s (γ s) :=
  rfl

/-- **The derivative of a superposition operator.** If `f` is `C¹` on the open set `U`, then
`γ ↦ f ∘ γ` is Fréchet differentiable at every `γ ∈ mapsInto K U`, with derivative
`η ↦ (s ↦ f'(γ s) (η s))`. -/
theorem hasFDerivAt_superpose {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    {γ : C(K, E)} (hγ : γ ∈ mapsInto K U) :
    HasFDerivAt (superpose f) (pointwiseApply 𝕜 K E F (superpose (fderiv 𝕜 f) γ)) γ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hfc : ContinuousOn f U := hf.continuousOn
  have hDc : ContinuousOn (fderiv 𝕜 f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDf : ∀ y ∈ U, HasFDerivAt f (fderiv 𝕜 f y) y := fun y hy ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, H⟩ := exists_forall_dist_lt_of_mem_mapsInto hU hDc hγ hc
  filter_upwards [ball_mem_nhds (0 : C(K, E)) hδ] with η hη
  have hη' : ∀ s, ‖η s‖ < δ := fun s ↦
    (η.norm_coe_le_norm s).trans_lt (mem_ball_zero_iff.1 hη)
  have hγη : γ + η ∈ mapsInto K U := fun s ↦
    (H s _ (by simpa [dist_eq_norm] using hη' s)).1
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  simp only [ContinuousMap.sub_apply, pointwiseApply_apply, superpose_apply hfc hγη,
    superpose_apply hfc hγ, superpose_apply hDc hγ, ContinuousMap.add_apply]
  have hB : ball (γ s) δ ⊆ U := fun y hy ↦ (H s y hy).1
  have hmv := (convex_ball (γ s) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv 𝕜 f) (φ := fderiv 𝕜 f (γ s)) (C := c) (y := γ s + η s)
    (fun y hy ↦ (hDf y (hB hy)).hasFDerivWithinAt)
    (fun y hy ↦ by simpa [dist_eq_norm] using (H s y hy).2.le)
    (mem_ball_self hδ) (by simpa [mem_ball, dist_eq_norm] using hη' s)
  simp only [add_sub_cancel_left] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (η.norm_coe_le_norm s) hc.le)

/-- **Superposition operators are `C^n`.** If `f` is `C^n` on the open set `U`, then
`γ ↦ f ∘ γ` is Fréchet `C^n` on `mapsInto K U ⊆ C(K, E)`. -/
theorem contDiffOn_superpose_nat {U : Set E} (hU : IsOpen U) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F},
      ContDiffOn 𝕜 n f U → ContDiffOn 𝕜 n (superpose (K := K) f) (mapsInto K U) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero] at hf ⊢
    exact continuousOn_superpose hU hf
  | succ n ih =>
    intro F _ _ f hf
    have hf1 : ContDiffOn 𝕜 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hD : ContDiffOn 𝕜 n (fderiv 𝕜 f) U := hf.fderiv_of_isOpen hU (by simp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_mapsInto hU)]
    refine ⟨fun γ hγ ↦ (hasFDerivAt_superpose hU hf1 hγ).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ((pointwiseApply 𝕜 K E F).contDiff.comp_contDiffOn (ih hD)).congr fun γ hγ ↦ ?_
    exact (hasFDerivAt_superpose hU hf1 hγ).fderiv

/-- **Superposition operators are `C^n`**, for `n ∈ ℕ ∪ {∞}`. -/
theorem contDiffOn_superpose {U : Set E} (hU : IsOpen U) {n : ℕ∞} {f : E → F}
    (hf : ContDiffOn 𝕜 n f U) : ContDiffOn 𝕜 n (superpose (K := K) f) (mapsInto K U) := by
  cases n with
  | top =>
    rw [contDiffOn_infty] at hf ⊢
    exact fun m ↦ contDiffOn_superpose_nat hU m (hf m)
  | coe m => exact contDiffOn_superpose_nat hU m hf

end Superposition

/-! ### The primitive operator on `C([-1, 1], E)` -/

/-- The interval `[-1, 1]`, on which the curves of the fixed point problem are parametrized. -/
abbrev FlowTimeInterval := Icc (-1 : ℝ) 1

section Primitive

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

/-- `[-1, 1]` is closed under multiplication. -/
theorem mul_mem_Icc_neg_one_one {a b : ℝ} (ha : a ∈ FlowTimeInterval) (hb : b ∈ FlowTimeInterval) : a * b ∈ FlowTimeInterval := by
  have ha' : |a| ≤ 1 := abs_le.2 ha
  have hb' : |b| ≤ 1 := abs_le.2 hb
  refine abs_le.1 ?_
  rw [abs_mul]
  simpa using mul_le_mul ha' hb' (abs_nonneg _) zero_le_one

/-- The reparametrization `s ↦ σ s` of `[-1, 1]`, for `σ ∈ [-1, 1]`. -/
def scaleI (σ : FlowTimeInterval) : C(FlowTimeInterval, FlowTimeInterval) :=
  ⟨fun s ↦ ⟨σ * s, mul_mem_Icc_neg_one_one σ.2 s.2⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

/-- `scaleI σ` is multiplication by `σ`. -/
@[simp]
theorem scaleI_apply (σ s : FlowTimeInterval) : (scaleI σ s : ℝ) = σ * s :=
  rfl

/-- A curve on `[-1, 1]`, extended to `ℝ` by constants. -/
def extendI (γ : C(FlowTimeInterval, E)) : ℝ → E :=
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) γ

omit [NormedSpace ℝ E] in
/-- The extension of a continuous curve is continuous. -/
theorem continuous_extendI (γ : C(FlowTimeInterval, E)) : Continuous (extendI γ) :=
  γ.continuous.Icc_extend'

omit [NormedSpace ℝ E] in
/-- On `[-1, 1]`, the extension of a curve is the curve. -/
theorem extendI_of_mem (γ : C(FlowTimeInterval, E)) {s : ℝ} (hs : s ∈ FlowTimeInterval) : extendI γ s = γ ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

omit [NormedSpace ℝ E] in
/-- The extension of a curve is bounded by its sup norm. -/
theorem norm_extendI_le (γ : C(FlowTimeInterval, E)) (s : ℝ) : ‖extendI γ s‖ ≤ ‖γ‖ :=
  γ.norm_coe_le_norm _

variable (𝕜) in
/-- The **primitive operator** `γ ↦ (s ↦ ∫₀ˢ γ)` on `C([-1, 1], E)`, a continuous `𝕜`-linear map
of norm at most `1`. -/
def primitiveCLM : C(FlowTimeInterval, E) →L[𝕜] C(FlowTimeInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ⟨fun s ↦ ∫ τ in (0 : ℝ)..s, extendI γ τ,
        (intervalIntegral.continuous_primitive
          (fun a b ↦ (continuous_extendI γ).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun γ₁ γ₂ ↦ by
        ext s
        exact intervalIntegral.integral_add ((continuous_extendI γ₁).intervalIntegrable _ _)
          ((continuous_extendI γ₂).intervalIntegrable _ _)
      map_smul' := fun c γ ↦ by
        ext s
        exact intervalIntegral.integral_smul c _ }
    1 fun γ ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
      have hs : |(s : ℝ) - 0| ≤ 1 := by simpa using abs_le.2 s.2
      calc ‖∫ τ in (0 : ℝ)..s, extendI γ τ‖ ≤ ‖γ‖ * |(s : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ norm_extendI_le γ τ
        _ ≤ ‖γ‖ * 1 := by gcongr
        _ = ‖γ‖ := mul_one _

/-- `primitiveCLM γ s = ∫₀ˢ γ`. -/
@[simp]
theorem primitiveCLM_apply (γ : C(FlowTimeInterval, E)) (s : FlowTimeInterval) :
    primitiveCLM 𝕜 γ s = ∫ τ in (0 : ℝ)..s, extendI γ τ :=
  rfl

/-- The fundamental theorem of calculus for the primitive operator. -/
theorem hasDerivAt_primitive [CompleteSpace E] (γ : C(FlowTimeInterval, E)) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, extendI γ τ) (extendI γ t) t :=
  ((continuous_extendI γ).integral_hasStrictDerivAt 0 t).hasDerivAt

end Primitive

/-! ### The fixed point problem and its derivative -/

section FlowMap

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
variable (𝕜) in
/-- The constant curves, `x ↦ (s ↦ x)`, as a continuous linear map `E → C([-1, 1], E)`. -/
def constI : E →L[𝕜] C(FlowTimeInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ContinuousMap.const FlowTimeInterval x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ le_rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- `constI x` is the constant curve `x`. -/
@[simp]
theorem constI_apply (x : E) (s : FlowTimeInterval) : constI 𝕜 x s = x :=
  rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
variable (𝕜) in
/-- Evaluation at `s ∈ [-1, 1]`, as a continuous linear map `C([-1, 1], E) → E`. -/
def evalI (s : FlowTimeInterval) : C(FlowTimeInterval, E) →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ γ s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun γ ↦ by
      rw [one_mul]
      exact γ.norm_coe_le_norm s

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- `evalI s` evaluates at `s`. -/
@[simp]
theorem evalI_apply (s : FlowTimeInterval) (γ : C(FlowTimeInterval, E)) : evalI 𝕜 s γ = γ s :=
  rfl

variable (𝕜) in
/-- The map `Ψ(λ, x, γ) = (λ, x, γ - x - λ ∫₀ f ∘ γ)` on `𝕜 × E × C([-1, 1], E)`. Its zeros in
the last component are the curves `γ` with `γ(s) = x + λ ∫₀ˢ f(γ(τ)) dτ`, i.e. the solutions of
`γ' = λ f ∘ γ` with `γ(0) = x`. -/
def flowEqMap (f : E → E) (p : 𝕜 × E × C(FlowTimeInterval, E)) : 𝕜 × E × C(FlowTimeInterval, E) :=
  (p.1, p.2.1, p.2.2 - constI 𝕜 p.2.1 - p.1 • primitiveCLM 𝕜 (superpose f p.2.2))

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
variable (𝕜) in
/-- The shear `(a, b, c) ↦ (a, b, c + σ (b + a w))` of `𝕜 × E × C([-1, 1], E)`. -/
def shearCLM (σ : 𝕜) (w : C(FlowTimeInterval, E)) : (𝕜 × E × C(FlowTimeInterval, E)) →L[𝕜] (𝕜 × E × C(FlowTimeInterval, E)) :=
  (ContinuousLinearMap.fst 𝕜 𝕜 (E × C(FlowTimeInterval, E))).prod
    (((ContinuousLinearMap.fst 𝕜 E C(FlowTimeInterval, E)).comp (ContinuousLinearMap.snd 𝕜 𝕜 (E × C(FlowTimeInterval, E)))).prod
      ((ContinuousLinearMap.snd 𝕜 E C(FlowTimeInterval, E)).comp (ContinuousLinearMap.snd 𝕜 𝕜 (E × C(FlowTimeInterval, E))) +
        σ • ((constI 𝕜).comp ((ContinuousLinearMap.fst 𝕜 E C(FlowTimeInterval, E)).comp
          (ContinuousLinearMap.snd 𝕜 𝕜 (E × C(FlowTimeInterval, E)))) +
          (ContinuousLinearMap.fst 𝕜 𝕜 (E × C(FlowTimeInterval, E))).smulRight w)))

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The formula for the shear. -/
@[simp]
theorem shearCLM_apply (σ : 𝕜) (w : C(FlowTimeInterval, E)) (p : 𝕜 × E × C(FlowTimeInterval, E)) :
    shearCLM 𝕜 σ w p = (p.1, p.2.1, p.2.2 + σ • (constI 𝕜 p.2.1 + p.1 • w)) :=
  rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
variable (𝕜) in
/-- The shear `(a, b, c) ↦ (a, b, c - b - a w)` as a linear homeomorphism. -/
def shearEquiv (w : C(FlowTimeInterval, E)) : (𝕜 × E × C(FlowTimeInterval, E)) ≃L[𝕜] (𝕜 × E × C(FlowTimeInterval, E)) :=
  ContinuousLinearEquiv.equivOfInverse (shearCLM 𝕜 (-1) w) (shearCLM 𝕜 1 w)
    (fun p ↦ Prod.ext rfl (Prod.ext rfl (by simp; abel)))
    (fun p ↦ Prod.ext rfl (Prod.ext rfl (by simp; abel)))

/-- `Ψ` is `C^n` where `γ` takes values in `U`. -/
theorem contDiffOn_flowEqMap {f : E → E} {U : Set E} (hU : IsOpen U) {n : ℕ∞}
    (hf : ContDiffOn 𝕜 n f U) :
    ContDiffOn 𝕜 n (flowEqMap 𝕜 f) {p : 𝕜 × E × C(FlowTimeInterval, E) | p.2.2 ∈ mapsInto FlowTimeInterval U} := by
  have hN : ContDiffOn 𝕜 n (fun p : 𝕜 × E × C(FlowTimeInterval, E) ↦ superpose f p.2.2)
      {p : 𝕜 × E × C(FlowTimeInterval, E) | p.2.2 ∈ mapsInto FlowTimeInterval U} :=
    (contDiffOn_superpose hU hf).comp (contDiff_snd.comp contDiff_snd).contDiffOn
      fun p hp ↦ hp
  refine contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ?_)
  refine ((contDiff_snd.comp contDiff_snd).contDiffOn.sub
    ((constI 𝕜 (E := E)).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn).sub ?_
  exact contDiffOn_fst.smul ((primitiveCLM 𝕜 (E := E)).contDiff.comp_contDiffOn hN)

set_option maxHeartbeats 1600000 in
/-- At a point `(0, x, γ)`, the derivative of `Ψ` is the shear `(a, b, c) ↦ (a, b, c - b - a w)`
with `w = ∫₀ f ∘ γ`; in particular it is invertible. -/
theorem hasFDerivAt_flowEqMap {f : E → E} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    {x : E} {γ : C(FlowTimeInterval, E)} (hγ : γ ∈ mapsInto FlowTimeInterval U) :
    HasFDerivAt (flowEqMap 𝕜 f)
      ((shearEquiv 𝕜 (primitiveCLM 𝕜 (superpose f γ)) : (𝕜 × E × C(FlowTimeInterval, E)) →L[𝕜] _))
      (0, x, γ) := by
  set p : 𝕜 × E × C(FlowTimeInterval, E) := (0, x, γ)
  have h2 : HasFDerivAt (fun q : 𝕜 × E × C(FlowTimeInterval, E) ↦ q.2.2) _ p :=
    (hasFDerivAt_snd (𝕜 := 𝕜) (p := p)).snd
  have hN := (hasFDerivAt_superpose hU hf hγ).comp p h2
  have hJ := (primitiveCLM 𝕜).hasFDerivAt.comp p hN
  have hsm := (hasFDerivAt_fst (𝕜 := 𝕜) (p := p)).smul hJ
  have hc := (constI 𝕜).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := 𝕜) (p := p)).fst
  have H := (hasFDerivAt_fst (𝕜 := 𝕜) (p := p)).prodMk
    ((hasFDerivAt_snd (𝕜 := 𝕜) (p := p)).fst.prodMk ((h2.sub hc).sub hsm))
  refine H.congr_fderiv ?_
  ext v
  all_goals simp [p, shearEquiv, sub_eq_add_neg, add_comm]

end FlowMap

/-! ### Local flows with smooth dependence on the initial condition -/

section Flow

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- **Local flows with `C^n` dependence on time and initial condition, over `𝕜 = ℝ` or `ℂ`.**
Let `f` be `C^n` over `𝕜` (`1 ≤ n ≤ ∞`) on an open set `U` of a Banach space `E` over `𝕜`, and
`x₀ ∈ U`. There are `ε > 0`, an open neighbourhood `V` of `x₀` and a map `Fl : 𝕜 × E → E`,
jointly `C^n` over `𝕜` on `B_𝕜(0, ε) × V`, with values in `U` there and `Fl(0, x) = x`, such
that for every `x ∈ V` the curve of real time `t ↦ Fl(t, x)`, `|t| < ε`, is a solution of
`c' = f ∘ c`.

For `𝕜 = ℂ` the flow is holomorphic in complex time and initial value (for `t ∈ ℂ` the curve
`s ↦ Fl(s t, x)`, `s ∈ [-1, 1]`, solves `c' = t f ∘ c`). -/
theorem exists_contDiffOn_flow_rclike {f : E → E} {U : Set E} (hU : IsOpen U) {n : ℕ∞}
    (hn : 1 ≤ n) (hf : ContDiffOn 𝕜 n f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ ∃ Fl : 𝕜 × E → E,
      ContDiffOn 𝕜 n Fl (ball (0 : 𝕜) ε ×ˢ V) ∧ ∀ x ∈ V, Fl (0, x) = x ∧
        (∀ t ∈ ball (0 : 𝕜) ε, Fl (t, x) ∈ U) ∧
        ∀ t : ℝ, |t| < ε → HasDerivAt (fun s : ℝ ↦ Fl ((s : 𝕜), x)) (f (Fl ((t : 𝕜), x))) t := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn1).ne'
  have hf1 : ContDiffOn 𝕜 1 f U := hf.of_le hn1
  have hfc : ContinuousOn f U := hf.continuousOn
  set D : Set (𝕜 × E × C(FlowTimeInterval, E)) := {p | p.2.2 ∈ mapsInto FlowTimeInterval U}
  have hD : IsOpen D := (isOpen_mapsInto hU).preimage (continuous_snd.comp continuous_snd)
  set γ₀ : C(FlowTimeInterval, E) := constI 𝕜 x₀
  set p₀ : 𝕜 × E × C(FlowTimeInterval, E) := (0, x₀, γ₀)
  have hp₀ : p₀ ∈ D := fun _ ↦ hx₀
  have hΨ : ContDiffOn 𝕜 n (flowEqMap 𝕜 f) D := contDiffOn_flowEqMap hU hf
  have hder := hasFDerivAt_flowEqMap (x := x₀) hU hf1 hp₀
  -- the inverse function theorem at `p₀`
  set H := (hΨ.contDiffAt (hD.mem_nhds hp₀)).toOpenPartialHomeomorph (flowEqMap 𝕜 f) hder hn0
  have hH : ∀ p, H p = flowEqMap 𝕜 f p := fun _ ↦ rfl
  -- the open set where the derivative of `Ψ` is invertible
  set S := D ∩ fderiv 𝕜 (flowEqMap 𝕜 f) ⁻¹'
    range ((↑) : ((𝕜 × E × C(FlowTimeInterval, E)) ≃L[𝕜] (𝕜 × E × C(FlowTimeInterval, E))) → _ →L[𝕜] _)
  have hS : IsOpen S := (hΨ.continuousOn_fderiv_of_isOpen hD hn1).isOpen_inter_preimage hD
    ContinuousLinearEquiv.isOpen
  have hp₀S : p₀ ∈ S := ⟨hp₀, _, hder.fderiv.symm⟩
  set V₀ := H.target ∩ H.symm ⁻¹' S
  have hV₀ : IsOpen V₀ := H.continuousOn_symm.isOpen_inter_preimage H.open_target hS
  have hsymm : ContDiffOn 𝕜 n H.symm V₀ := by
    intro q hq
    obtain ⟨hqD, e, he⟩ := hq.2
    have hd : HasFDerivAt H (e : _ →L[𝕜] _) (H.symm q) := by
      rw [he]
      exact (((hΨ.differentiableOn hn0) _ hqD).differentiableAt (hD.mem_nhds hqD)).hasFDerivAt
    exact (H.contDiffAt_symm hq.1 hd (hΨ.contDiffAt (hD.mem_nhds hqD))).contDiffWithinAt
  have hq₀ : flowEqMap 𝕜 f p₀ = (0, x₀, 0) := by
    simp [flowEqMap, p₀, γ₀]
  have hp₀src : p₀ ∈ H.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hder hn0
  have hq₀tgt : ((0 : 𝕜), x₀, (0 : C(FlowTimeInterval, E))) ∈ H.target := by
    rw [← hq₀]; exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ hder hn0
  have hsymm₀ : H.symm (0, x₀, 0) = p₀ := by rw [← hq₀, ← hH]; exact H.left_inv hp₀src
  obtain ⟨a, ha, has⟩ := Metric.mem_nhds_iff.1
    (inter_mem (H.open_source.mem_nhds hp₀src) (hD.mem_nhds hp₀))
  have hW : V₀ ∩ H.symm ⁻¹' ball p₀ a ∈ 𝓝 ((0 : 𝕜), x₀, (0 : C(FlowTimeInterval, E))) := by
    refine inter_mem (hV₀.mem_nhds ⟨hq₀tgt, ?_⟩)
      ((H.continuousAt_symm hq₀tgt).preimage_mem_nhds ?_)
    · rw [mem_preimage, hsymm₀]; exact hp₀S
    · rw [hsymm₀]; exact ball_mem_nhds _ ha
  obtain ⟨b, hb, hbW⟩ := Metric.mem_nhds_iff.1 hW
  have hqb : ∀ (t : 𝕜) x, ‖t‖ < b → x ∈ ball x₀ b →
      ((t, x, 0) : 𝕜 × E × C(FlowTimeInterval, E)) ∈ ball ((0 : 𝕜), x₀, (0 : C(FlowTimeInterval, E))) b := by
    intro t x ht hx
    rw [mem_ball] at hx ⊢
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt ht (max_lt hx hb)
  -- the solutions `Γ(t, x)` of the fixed point problem
  set Γ : 𝕜 × E → C(FlowTimeInterval, E) := fun q ↦ (H.symm (q.1, q.2, 0)).2.2 with hΓ_def
  have key : ∀ (t : 𝕜) x, ‖t‖ < b → x ∈ ball x₀ b →
      H.symm (t, x, 0) = (t, x, Γ (t, x)) ∧ (t, x, Γ (t, x)) ∈ ball p₀ a ∧
      Γ (t, x) ∈ mapsInto FlowTimeInterval U ∧
      Γ (t, x) = constI 𝕜 x + t • primitiveCLM 𝕜 (superpose f (Γ (t, x))) := by
    intro t x ht hx
    obtain ⟨⟨hqV, -⟩, hqa⟩ := hbW (hqb t x ht hx)
    have hHp : flowEqMap 𝕜 f (H.symm (t, x, 0)) = (t, x, 0) := by
      rw [← hH]; exact H.right_inv hqV
    have h1 : (H.symm (t, x, 0)).1 = t := congrArg Prod.fst hHp
    have h2 : (H.symm (t, x, 0)).2.1 = x := congrArg (fun q ↦ q.2.1) hHp
    have h3 := congrArg (fun q ↦ q.2.2) hHp
    simp only [flowEqMap, h1, h2] at h3
    have hp : H.symm (t, x, 0) = (t, x, Γ (t, x)) := Prod.ext h1 (Prod.ext h2 rfl)
    refine ⟨hp, by rw [← hp]; exact hqa, (has hqa).2, ?_⟩
    rw [sub_sub] at h3
    exact sub_eq_zero.1 h3
  set one : FlowTimeInterval := ⟨1, by norm_num⟩
  set Fl : 𝕜 × E → E := fun q ↦ Γ q one with hFl_def
  -- **rescaling**: `Fl(σ l, x) = Γ(l, x)(σ)` for real `σ`, by uniqueness in the inverse function
  -- theorem
  have hscale : ∀ (l : 𝕜) x, ‖l‖ < b → x ∈ ball x₀ b → ∀ σ : FlowTimeInterval,
      Fl (((σ : ℝ) : 𝕜) * l, x) = Γ (l, x) σ := by
    intro l x hl hx σ
    have hσ : |(σ : ℝ)| ≤ 1 := abs_le.2 σ.2
    have hσl' : ‖((σ : ℝ) : 𝕜) * l‖ ≤ ‖l‖ := by
      rw [norm_mul, RCLike.norm_ofReal]; exact mul_le_of_le_one_left (norm_nonneg l) hσ
    have hσl : ‖((σ : ℝ) : 𝕜) * l‖ < b := hσl'.trans_lt hl
    obtain ⟨-, hball, hmaps, heq⟩ := key l x hl hx
    set δ := (Γ (l, x)).comp (scaleI σ)
    have hδmaps : δ ∈ mapsInto FlowTimeInterval U := fun s ↦ hmaps _
    have hδball : ((((σ : ℝ) : 𝕜) * l), x, δ) ∈ ball p₀ a := by
      simp only [mem_ball, Prod.dist_eq] at hball ⊢
      refine max_lt ?_ (max_lt ?_ ?_)
      · calc dist (((σ : ℝ) : 𝕜) * l) 0 ≤ dist l 0 := by simpa [dist_zero_right] using hσl'
          _ < a := (le_max_left _ _).trans_lt hball
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hball
      · refine lt_of_le_of_lt ?_ (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hball)
        refine (ContinuousMap.dist_le dist_nonneg).2 fun s ↦ ?_
        exact ContinuousMap.dist_apply_le_dist (f := Γ (l, x)) (g := γ₀) (scaleI σ s)
    have hδeq : flowEqMap 𝕜 f ((((σ : ℝ) : 𝕜) * l), x, δ) = ((((σ : ℝ) : 𝕜) * l), x, 0) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext s
      have hsI : (s : ℝ) ∈ FlowTimeInterval := s.2
      have h1 : δ s = x + l • ∫ τ in (0 : ℝ)..(σ * s), extendI (superpose f (Γ (l, x))) τ := by
        change Γ (l, x) (scaleI σ s) = _
        conv_lhs => rw [heq]
        simp
      have h2 : ∫ τ in (0 : ℝ)..s, extendI (superpose f δ) τ =
          ∫ τ in (0 : ℝ)..s, extendI (superpose f (Γ (l, x))) (σ * τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        have hτI : τ ∈ FlowTimeInterval := uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hsI hτ
        rw [extendI_of_mem _ hτI, extendI_of_mem _ (mul_mem_Icc_neg_one_one σ.2 hτI),
          superpose_apply hfc hδmaps, superpose_apply hfc hmaps]
        rfl
      simp only [flowEqMap, ContinuousMap.sub_apply, ContinuousMap.smul_apply, constI_apply,
        primitiveCLM_apply, ContinuousMap.zero_apply]
      rw [h2, h1, mul_comm _ l, mul_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        intervalIntegral.smul_integral_comp_mul_left, mul_zero]
      abel
    have hsrc₁ : ((((σ : ℝ) : 𝕜) * l), x, δ) ∈ H.source := (has hδball).1
    have htgt : ((((σ : ℝ) : 𝕜) * l), x, (0 : C(FlowTimeInterval, E))) ∈ H.target :=
      (hbW (hqb _ x hσl hx)).1.1
    have hinj : ((((σ : ℝ) : 𝕜) * l), x, δ) = H.symm ((((σ : ℝ) : 𝕜) * l), x, 0) :=
      H.injOn hsrc₁ (H.map_target htgt) (by rw [H.right_inv htgt]; exact hδeq)
    have hδ1 : δ one = Γ (l, x) σ := congrArg (Γ (l, x)) (Subtype.ext (mul_one _))
    change (H.symm ((((σ : ℝ) : 𝕜) * l), x, 0)).2.2 one = _
    rw [← hinj]
    exact hδ1
  refine ⟨b, hb, ball x₀ b, isOpen_ball, mem_ball_self hb, Fl, ?_,
    fun x hx ↦ ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · -- smoothness
    have hι : ContDiff 𝕜 n (fun q : 𝕜 × E ↦ ((q.1, q.2, 0) : 𝕜 × E × C(FlowTimeInterval, E))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hmaps : MapsTo (fun q : 𝕜 × E ↦ ((q.1, q.2, 0) : 𝕜 × E × C(FlowTimeInterval, E)))
        (ball (0 : 𝕜) b ×ˢ ball x₀ b) V₀ := fun q hq ↦
      (hbW (hqb _ _ (mem_ball_zero_iff.1 hq.1) hq.2)).1
    exact ((evalI 𝕜 (E := E) one).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).comp_contDiffOn (hsymm.comp hι.contDiffOn hmaps)
  · obtain ⟨-, -, -, heq⟩ := key 0 x (by simpa using hb) hx
    change Γ (0, x) one = x
    rw [heq]
    simp
  · exact (key t x (mem_ball_zero_iff.1 ht) hx).2.2.1 one
  · -- the derivative in real time, from the rescaling identity
    set l : ℝ := (|t| + b) / 2
    have hl0 : 0 < l := by positivity
    have htl : |t| < l := by simp only [l]; linarith
    have hl : ‖(l : 𝕜)‖ < b := by
      rw [RCLike.norm_ofReal, abs_of_pos hl0]; simp only [l]; linarith
    obtain ⟨-, -, hmaps, heq⟩ := key l x hl hx
    set g := extendI (superpose f (Γ ((l : 𝕜), x))) with hg
    have hmemI : ∀ s, |s| < l → s / l ∈ FlowTimeInterval := fun s hs ↦ by
      have := abs_lt.1 hs
      exact ⟨by rw [le_div_iff₀ hl0]; linarith, by rw [div_le_iff₀ hl0]; linarith⟩
    have hFl : ∀ s (hs : |s| < l), Fl ((s : 𝕜), x) = Γ ((l : 𝕜), x) ⟨s / l, hmemI s hs⟩ :=
      fun s hs ↦ by
        have h' : (((s / l : ℝ) : 𝕜) * (l : 𝕜)) = (s : 𝕜) := by
          rw [← RCLike.ofReal_mul, div_mul_cancel₀ s hl0.ne']
        have := hscale (l : 𝕜) x hl hx ⟨s / l, hmemI s hs⟩
        change Fl ((((s / l : ℝ)) : 𝕜) * (l : 𝕜), x) = _ at this
        rwa [h'] at this
    have hev : (fun s : ℝ ↦ x + (l : 𝕜) • ∫ τ in (0 : ℝ)..(s / l), g τ) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Fl ((s : 𝕜), x) := by
      have htl' := abs_lt.1 htl
      filter_upwards [Ioo_mem_nhds htl'.1 htl'.2] with s hs
      rw [hFl s (abs_lt.2 hs), heq]
      simp [g]
    have hd : HasDerivAt (fun s : ℝ ↦ x + (l : 𝕜) • ∫ τ in (0 : ℝ)..(s / l), g τ)
        (g (t / l)) t := by
      have h1 := (hasDerivAt_primitive (superpose f (Γ ((l : 𝕜), x))) (t / l)).scomp t
        ((hasDerivAt_id t).div_const l)
      refine ((h1.const_smul (l : 𝕜)).const_add x).congr_deriv ?_
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← RCLike.ofReal_mul,
        mul_one_div_cancel hl0.ne', RCLike.ofReal_one, one_smul, hg]
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [hg, extendI_of_mem _ (hmemI t htl), superpose_apply hfc hmaps, hFl t htl]

/-- **Local flows of `C^n` vector fields on Banach spaces, with `C^n` dependence on the initial
condition.** Let `f` be `C^n` (`1 ≤ n ≤ ∞`) on an open set `U` of a Banach space `E`, and
`x₀ ∈ U`. There are `ε > 0`, an open neighbourhood `V` of `x₀` and a map `Fl : ℝ × E → E`,
jointly `C^n` on `(-ε, ε) × V`, such that for every `x ∈ V` the curve `t ↦ Fl(t, x)` is a
solution of `c' = f ∘ c` on `(-ε, ε)` with values in `U` and `c(0) = x`. This is the case
`𝕜 = ℝ` of `exists_contDiffOn_flow_rclike`. -/
theorem exists_contDiffOn_flow {f : E → E} {U : Set E} (hU : IsOpen U) {n : ℕ∞} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ ∃ Fl : ℝ × E → E,
      ContDiffOn ℝ n Fl (Ioo (-ε) ε ×ˢ V) ∧ ∀ x ∈ V, Fl (0, x) = x ∧
        ∀ t ∈ Ioo (-ε) ε, Fl (t, x) ∈ U ∧ HasDerivAt (fun s ↦ Fl (s, x)) (f (Fl (t, x))) t := by
  obtain ⟨ε, hε, V, hV, hx₀V, Fl, hFl, H⟩ :=
    exists_contDiffOn_flow_rclike (𝕜 := ℝ) hU hn hf hx₀
  have hball : ball (0 : ℝ) ε = Ioo (-ε) ε := by rw [Real.ball_eq_Ioo]; simp
  refine ⟨ε, hε, V, hV, hx₀V, Fl, hball ▸ hFl, fun x hx ↦ ⟨(H x hx).1, fun t ht ↦
    ⟨(H x hx).2.1 t (hball ▸ ht), ?_⟩⟩⟩
  simpa using (H x hx).2.2 t (abs_lt.2 ht)

end Flow

end LocallyConvex.Analysis


end

open OMA.S_mo_490419 Set Metric Filter
open scoped NNReal Topology Manifold

namespace MO490419Global

theorem exists_integral_interval (W : Space → Space) (hW : ContDiff ℝ 1 W)
    (hB : ∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) (x : Space) (T : ℝ) (hT : 0 < T) :
    ∃ γ : ℝ → Space, γ 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt γ (W (γ t)) t := by
  obtain ⟨M, hM⟩ := hB
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  let L : ℝ≥0 := ⟨M, hM0⟩
  let R : ℝ≥0 := ⟨M*T, mul_nonneg hM0 hT.le⟩
  obtain ⟨K,hK⟩ := hW.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x (R : ℝ)) (isCompact_closedBall x (R : ℝ))
  let t₀ : Icc (-T) T := ⟨0, by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun _ => W) t₀ x R 0 L K :=
    IsPicardLindelof.of_time_independent (fun z _ => hM z) hK (by simp [t₀, R, L]; rfl)
  obtain ⟨γ,hγ,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ,hγ,fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem tangent_contMDiff {W : Space → Space} (hW : ContDiff ℝ 1 W) :
    ContMDiff 𝓘(ℝ, Space) (𝓘(ℝ, Space)).tangent 1
      (fun x => (⟨x,W x⟩ : TangentBundle 𝓘(ℝ, Space) Space)) := by
  exact contMDiff_vectorSpace_iff_contDiff.mpr hW

theorem exists_global_integral (W : Space → Space) (hW : ContDiff ℝ 1 W)
    (hB : ∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) (x : Space) :
    ∃ γ : ℝ → Space, γ 0 = x ∧ ∀ t, HasDerivAt γ (W (γ t)) t := by
  have hex : ∃ γ : ℝ → Space, γ 0 = x ∧ IsMIntegralCurve (I := 𝓘(ℝ, Space)) γ W := by
    refine (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo (tangent_contMDiff hW) x).2 ?_
    intro T
    by_cases hT : 0 < T
    · obtain ⟨γ,hx,hd⟩ := exists_integral_interval W hW hB x T hT
      refine ⟨γ,hx,fun t ht => ?_⟩
      exact (hd t ht).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    · refine ⟨fun _ => x,rfl,fun t ht => ?_⟩
      have ⟨h₁,h₂⟩ := ht
      linarith
  obtain ⟨γ,hx,hd⟩ := hex
  exact ⟨γ,hx,fun t => (hd t).hasFDerivAt⟩

theorem unique_on_Ioo {W : Space → Space} (hW : ContDiff ℝ 1 W) {f g : ℝ → Space}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (W (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (W (g t)) t) (hfg : f t₀ = g t₀) :
    EqOn f g (Ioo a b) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (tangent_contMDiff hW)
    (fun t ht => (hf t ht).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt)
    (fun t ht => (hg t ht).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt) hfg

theorem unique_global {W : Space → Space} (hW : ContDiff ℝ 1 W) {f g : ℝ → Space}
    (hf : ∀ t, HasDerivAt f (W (f t)) t) (hg : ∀ t, HasDerivAt g (W (g t)) t)
    (hfg : f 0 = g 0) : f = g :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (tangent_contMDiff hW)
    (fun t => (hf t).hasFDerivAt.hasMFDerivAt) (fun t => (hg t).hasFDerivAt.hasMFDerivAt) hfg

theorem unique_forward {W : Space → Space} (hW : ContDiff ℝ 1 W) {f g : ℝ → Space}
    (hf : ∀ t ≥ 0, HasDerivAt f (W (f t)) t) (hg : ∀ t ≥ 0, HasDerivAt g (W (g t)) t)
    (hfg : f 0 = g 0) {T : ℝ} (hT : 0 ≤ T) : f T = g T := by
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht.1).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht.1).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  let s := closedBall (0 : Space) (max B C)
  obtain ⟨K,hK⟩ := hW.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Space) (max B C)) (isCompact_closedBall _ _)
  have heq : EqOn f g (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => s)
      (fun _ _ => hK) hfc (fun t ht => (hf t ht.1).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr ((hB t ⟨ht.1,ht.2.le⟩).trans (le_max_left _ _)))
      hgc (fun t ht => (hg t ht.1).hasDerivWithinAt)
      (fun t ht => mem_closedBall_zero_iff.mpr ((hC t ⟨ht.1,ht.2.le⟩).trans (le_max_right _ _))) hfg
  exact heq ⟨hT,le_rfl⟩

theorem exists_complete_group (W : Space → Space) (hW : ContDiff ℝ 1 W)
    (hB : ∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) :
    ∃ φ : Flow, (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s+t) x = φ s (φ t x)) ∧
      (∀ x t, HasDerivAt (fun s => φ s x) (W (φ t x)) t) ∧
      (∀ γ : ℝ → Space, (∀ t ≥ 0, HasDerivAt γ (W (γ t)) t) →
        ∀ t ≥ 0, φ t (γ 0) = γ t) := by
  choose curve hzero hd using exists_global_integral W hW hB
  refine ⟨fun t x => curve x t, hzero, ?_, hd, ?_⟩
  · intro s t x
    have hshift (u : ℝ) : HasDerivAt (fun v => curve x (v+t)) (W (curve x (u+t))) u :=
      by simpa [Function.comp_def] using (hd x (u+t)).scomp u ((hasDerivAt_id u).add_const t)
    exact congrFun (unique_global hW hshift (hd (curve x t)) (by simp [hzero])) s
  · intro γ hγ t ht
    exact unique_forward hW (fun u _ => hd (γ 0) u) hγ (hzero (γ 0)) ht


end MO490419Global

open Filter Set
open scoped Topology

namespace MO490419Global

/-- Smoothness near time zero propagates to all times in an action of the real line. -/
theorem contDiff_flow_of_contDiffAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E → E) (hzero : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x))
    (htime : ∀ x, Continuous (fun t => φ t x))
    (hlocal : ∀ x, ContDiffAt ℝ 1 (fun z : ℝ × E => φ z.1 z.2) (0,x)) :
    ContDiff ℝ 1 (fun z : ℝ × E => φ z.1 z.2) := by
  let F : ℝ × E → E := fun z => φ z.1 z.2
  have slice {s : ℝ} {y : E} (h : ContDiffAt ℝ 1 F (s,y)) :
      ContDiffAt ℝ 1 (φ s) y := by
    exact h.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have spatial (x : E) (t : ℝ) : ContDiffAt ℝ 1 (φ t) x := by
    let S : Set ℝ := {s | ContDiffAt ℝ 1 (φ s) x}
    have transfer (a : ℝ) : ∀ᶠ b in 𝓝 a, b ∈ S ↔ a ∈ S := by
      have hN : ∀ᶠ z in 𝓝 ((0 : ℝ),φ a x), ContDiffAt ℝ 1 F z :=
        (hlocal (φ a x)).eventually (by simp)
      have h₁ : Tendsto (fun b : ℝ => (b-a,φ a x)) (𝓝 a) (𝓝 (0,φ a x)) := by
        simpa [ContinuousAt] using ((continuous_id.sub continuous_const).prodMk continuous_const :
          Continuous (fun b : ℝ => (b-a,φ a x))).continuousAt (x := a)
      have h₂ : Tendsto (fun b : ℝ => (a-b,φ b x)) (𝓝 a) (𝓝 (0,φ a x)) := by
        simpa [ContinuousAt] using ((continuous_const.sub continuous_id).prodMk (htime x) :
          Continuous (fun b : ℝ => (a-b,φ b x))).continuousAt (x := a)
      filter_upwards [h₁.eventually hN,h₂.eventually hN] with b hb₁ hb₂
      change ContDiffAt ℝ 1 (φ b) x ↔ ContDiffAt ℝ 1 (φ a) x
      constructor
      · intro hb
        have h := (slice hb₂).comp x hb
        simpa only [Function.comp_def, ← hadd, sub_add_cancel] using h
      · intro ha
        have h := (slice hb₁).comp x ha
        simpa only [Function.comp_def, ← hadd, sub_add_cancel] using h
    have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
      (transfer s).mono fun _ h => h.mpr hs
    have hc : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun s hs =>
      (transfer s).mono fun _ h hy => hs (h.mp hy)
    have hS : S = univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ
      ⟨0, show ContDiffAt ℝ 1 (φ 0) x by simpa only [show φ 0 = id from funext hzero] using
        (contDiffAt_id : ContDiffAt ℝ 1 id x)⟩
    exact show t ∈ S from hS ▸ mem_univ t
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  have hmap : ContDiffAt ℝ 1 (fun z : ℝ × E => (z.1-t,φ t z.2)) (t,x) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk ((spatial x t).comp _ contDiffAt_snd)
  have h₀ : ContDiffAt ℝ 1 F (t-t,φ t x) := by simpa using hlocal (φ t x)
  have h := h₀.comp (t,x) hmap
  simpa only [Function.comp_def, F, ← hadd, sub_add_cancel] using h


end MO490419Global

open OMA.S_mo_490419 Set Metric Filter
open scoped NNReal Topology

namespace MO490419Global

theorem bounded_c1_flow (W : Space → Space) (hW : ContDiff ℝ 1 W)
    (hB : ∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) :
    ∃ φ : Flow, IsC1Flow φ ∧
      (∀ x t, HasDerivAt (fun s => φ s x) (W (φ t x)) t) ∧
      (∀ γ : ℝ → Space, (∀ t ≥ 0, HasDerivAt γ (W (γ t)) t) →
        ∀ t ≥ 0, φ t (γ 0) = γ t) := by
  obtain ⟨φ,hzero,hadd,hd,hu⟩ := exists_complete_group W hW hB
  refine ⟨φ,⟨?_,hzero,hadd⟩,hd,hu⟩
  apply contDiff_flow_of_contDiffAt_zero φ hzero hadd
    (fun x => continuous_iff_continuousAt.mpr fun t => (hd x t).continuousAt)
  intro x
  obtain ⟨ε,hε,V,hV,hxV,F,hF,hsol⟩ :=
    LocallyConvex.Analysis.exists_contDiffOn_flow (E := Space) (n := 1)
      isOpen_univ le_rfl hW.contDiffOn (mem_univ x)
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hn := (isOpen_Ioo.prod hV).mem_nhds (x := (0,x)) ⟨hz,hxV⟩
  apply (hF.contDiffAt hn).congr_of_eventuallyEq
  filter_upwards [hn] with z hzV
  exact unique_on_Ioo hW hz (fun t _ => hd z.2 t)
    (fun t ht => ((hsol z.2 hzV.2).2 t ht).2)
    ((hzero z.2).trans (hsol z.2 hzV.2).1.symm) hzV.1


end MO490419Global
theorem OMA.solution : OMA.R_mo_490419_R1.H3 := MO490419Global.bounded_c1_flow
