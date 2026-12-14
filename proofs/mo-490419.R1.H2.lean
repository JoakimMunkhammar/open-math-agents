import OMAReductions.R_mo_490419_R1
import Mathlib

-- Credit: @JoakimMunkhammar
/-!
# Extension of the cubic shell field

A field on the fundamental annulus agrees with the inward radial field on
two collars. We extend its cubic rescalings to a bounded continuously
differentiable field on Euclidean three-space. This proves the second
hypothesis of the annular construction in @para1lel's reduction.
https://github.com/lefttosolve2/open-math-agents/pull/253096
-/

/-! Estimates for the cubic shell rescaling proposed in the reduction
https://github.com/lefttosolve2/open-math-agents/pull/253096 . -/
namespace MO490419Dynamics

open OMA.S_mo_490419

noncomputable def rescale (V : Space → Space) (r : ℝ) (x : Space) : Space :=
  r ^ 3 • V (r⁻¹ • x)

theorem fderiv_rescale (V : Space → Space) {r : ℝ} (hr : 0 < r) (x : Space)
    (hV : DifferentiableAt ℝ V (r⁻¹ • x)) :
    fderiv ℝ (rescale V r) x = r ^ 2 • fderiv ℝ V (r⁻¹ • x) := by
  have h := (hV.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r⁻¹)).const_smul (r ^ 3)
  change fderiv ℝ (fun y : Space => r ^ 3 • V (r⁻¹ • y)) x = _
  refine h.fderiv.trans ?_
  ext1 z
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]
  congr 1
  field_simp

theorem rescale_bounds (V : Space → Space) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : Space)
    (hx : r ≤ ‖x‖) (hV : DifferentiableAt ℝ V (r⁻¹ • x))
    {C D : ℝ} (hC : ‖V (r⁻¹ • x)‖ ≤ C) (hD : ‖fderiv ℝ V (r⁻¹ • x)‖ ≤ D) :
    ‖rescale V r x‖ ≤ C * ‖x‖ ^ 2 ∧
      ‖fderiv ℝ (rescale V r) x‖ ≤ D * ‖x‖ := by
  have h2 : r ^ 2 ≤ ‖x‖ := calc
    r ^ 2 = r * r := sq r
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr.le
    _ ≤ ‖x‖ := by simpa using hx
  have h3 : r ^ 3 ≤ ‖x‖ ^ 2 := calc
    r ^ 3 = r ^ 2 * r := pow_succ r 2
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul h2 hx hr.le (norm_nonneg x)
    _ = ‖x‖ ^ 2 := (sq _).symm
  constructor
  · rw [rescale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _), mul_comm C]
    exact mul_le_mul h3 hC (norm_nonneg _) (sq_nonneg _)
  · rw [fderiv_rescale V hr x hV, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r),
      mul_comm D]
    exact mul_le_mul h2 hD (norm_nonneg _) (norm_nonneg x)

/-- Where a rescaled template meets its radial collar it has the same value as
the unscaled cubic radial field, throughout the collar and on both seams. -/
theorem rescale_eq_radial_of_template (V : Space → Space) {r : ℝ} (hr : 0 < r)
    (x : Space)
    (hcollar : V (r⁻¹ • x) = (-‖r⁻¹ • x‖ ^ 2) • (r⁻¹ • x)) :
    rescale V r x = (-‖x‖ ^ 2) • x := by
  rw [rescale, hcollar, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le),
    smul_smul, smul_smul]
  congr 1
  field_simp

end MO490419Dynamics

/-! A bounded candidate field for H2 of the cubic-shell reduction
https://github.com/lefttosolve2/open-math-agents/pull/253096 .
It is well-defined on every closed shell, including shared boundary spheres. -/

namespace MO490419Dynamics

open OMA.S_mo_490419

noncomputable def dyad (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def ClosedShell (n : ℕ) (x : Space) : Prop := dyad n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * dyad n

def RadialCollar (V : Space → Space) : Prop :=
  ∃ ε > (0 : ℝ), ∀ x : Space, (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) →
    (‖x‖ < 1 + ε ∨ 2 - ε < ‖x‖) → V x = (-‖x‖ ^ 2) • x

theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

theorem dyad_le_one (n : ℕ) : dyad n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem two_mul_dyad_le {n m : ℕ} (hmn : m < n) : 2 * dyad n ≤ dyad m := by
  have h : dyad n ≤ dyad (m+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  calc
    2 * dyad n ≤ 2 * dyad (m+1) := by linarith
    _ = dyad m := by unfold dyad; rw [pow_succ]; ring

theorem rescale_on_edge (V : Space → Space) (hc : RadialCollar V) {r : ℝ} (hr : 0 < r)
    (x : Space) (hx : ‖x‖ = r ∨ ‖x‖ = 2*r) :
    rescale V r x = (-‖x‖ ^ 2) • x := by
  obtain ⟨ε, hε, hV⟩ := hc
  apply rescale_eq_radial_of_template V hr
  have hn : ‖r⁻¹ • x‖ = 1 ∨ ‖r⁻¹ • x‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    rcases hx with h | h
    · left; rw [h, inv_mul_cancel₀ hr.ne']
    · right; rw [h]; field_simp
  rcases hn with h | h
  · exact hV _ (by rw [h]; norm_num) (Or.inl (by rw [h]; linarith))
  · exact hV _ (by rw [h]; norm_num) (Or.inr (by rw [h]; linarith))

theorem shell_compatible (V : Space → Space) (hc : RadialCollar V) {n m : ℕ} {x : Space}
    (hn : ClosedShell n x) (hm : ClosedShell m x) :
    rescale V (dyad n) x = rescale V (dyad m) x := by
  have ordered {i j : ℕ} (hij : i < j) (hi : ClosedShell i x) (hj : ClosedShell j x) :
      rescale V (dyad i) x = rescale V (dyad j) x := by
    have h := two_mul_dyad_le hij
    have inner : ‖x‖ = dyad i := le_antisymm (hj.2.trans h) hi.1
    have outer : ‖x‖ = 2 * dyad j := le_antisymm hj.2 (h.trans hi.1)
    exact (rescale_on_edge V hc (dyad_pos i) x (Or.inl inner)).trans
      (rescale_on_edge V hc (dyad_pos j) x (Or.inr outer)).symm
  rcases lt_trichotomy n m with h | h | h
  · exact ordered h hn hm
  · rw [h]
  · exact (ordered h hm hn).symm

noncomputable def outerBump : ContDiffBump (0 : Space) := ⟨3, 4, by norm_num, by norm_num⟩

noncomputable def outerRadial (x : Space) : Space :=
  outerBump x • ((-‖x‖ ^ 2) • x)

theorem outerRadial_eq_radial {x : Space} (hx : ‖x‖ ≤ 3) :
    outerRadial x = (-‖x‖ ^ 2) • x := by
  have h : x ∈ Metric.closedBall (0 : Space) outerBump.rIn := by
    simpa [Metric.mem_closedBall, outerBump] using hx
  simp [outerRadial, outerBump.one_of_mem_closedBall h]

theorem outerRadial_bound (x : Space) : ‖outerRadial x‖ ≤ 64 := by
  by_cases hx : 4 ≤ ‖x‖
  · have h : outerBump.rOut ≤ dist x 0 := by simpa [outerBump] using hx
    simp [outerRadial, outerBump.zero_of_le_dist h]
  · have hnorm := norm_nonneg x
    have hpow : ‖x‖ ^ 3 ≤ (4 : ℝ) ^ 3 := by gcongr; exact (le_of_not_ge hx)
    have hfac : |outerBump x| ≤ 1 := by rw [abs_of_nonneg outerBump.nonneg]; exact outerBump.le_one
    calc
      ‖outerRadial x‖ = |outerBump x| * ‖x‖ ^ 3 := by
        simp [outerRadial, norm_smul, Real.norm_eq_abs, pow_succ]
      _ ≤ 1 * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_right hfac (pow_nonneg hnorm _)
      _ ≤ 64 := by norm_num at hpow ⊢; exact hpow

noncomputable def shellField (V : Space → Space) (x : Space) : Space := by
  classical
  exact if h : ∃ n, ClosedShell n x then rescale V (dyad h.choose) x else outerRadial x

theorem shellField_eq (V : Space → Space) (hc : RadialCollar V) {n : ℕ} {x : Space}
    (hn : ClosedShell n x) : shellField V x = rescale V (dyad n) x := by
  classical
  let h : ∃ m, ClosedShell m x := ⟨n, hn⟩
  rw [shellField, dif_pos h]
  exact shell_compatible V hc h.choose_spec hn

theorem shellField_zero (V : Space → Space) : shellField V 0 = 0 := by
  classical
  have h : ¬ ∃ n, ClosedShell n 0 := by
    rintro ⟨n, hn⟩
    exact (dyad_pos n).not_ge (by simpa using hn.1)
  simp [shellField, h, outerRadial]

theorem shellField_bound (V : Space → Space) (hV : Continuous V) :
    ∃ M : ℝ, ∀ x, ‖shellField V x‖ ≤ M := by
  classical
  obtain ⟨B,hB⟩ :=
    (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max B 64, fun x => ?_⟩
  by_cases h : ∃ n, ClosedShell n x
  · rw [shellField, dif_pos h]
    let r := dyad h.choose
    have hr : 0 < r := dyad_pos _
    have hr1 : r ≤ 1 := dyad_le_one _
    have hx : ‖x‖ ≤ 2 * r := h.choose_spec.2
    have hnx : r⁻¹ • x ∈ Metric.closedBall (0 : Space) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).2 hx
    change ‖r ^ 3 • V (r⁻¹ • x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
    calc
      r ^ 3 * ‖V (r⁻¹ • x)‖ ≤ 1 * ‖V (r⁻¹ • x)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr1) (norm_nonneg _)
      _ ≤ max B 64 := (one_mul _).le.trans ((hB _ hnx).trans (le_max_left _ _))
  · rw [shellField, dif_neg h]
    exact (outerRadial_bound x).trans (le_max_right _ _)

end MO490419Dynamics

namespace MO490419Dynamics

open OMA.S_mo_490419 Filter
open scoped Topology

private theorem shellField_radial_in_collar (V : Space → Space) (hc : RadialCollar V)
    {ε : ℝ} (hV : ∀ x : Space, (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) →
      (‖x‖ < 1 + ε ∨ 2 - ε < ‖x‖) → V x = (-‖x‖ ^ 2) • x)
    {n : ℕ} {y : Space} (hy : ClosedShell n y)
    (hnear : ‖y‖ < (1 + ε) * dyad n ∨ (2 - ε) * dyad n < ‖y‖) :
    shellField V y = (-‖y‖ ^ 2) • y := by
  have hr := dyad_pos n
  rw [shellField_eq V hc hy]
  apply rescale_eq_radial_of_template V hr
  apply hV
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact ⟨(one_le_div hr).2 hy.1, (div_le_iff₀ hr).2 hy.2⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact hnear.imp (div_lt_iff₀ hr).2 (lt_div_iff₀ hr).2

theorem shellField_near_seam (V : Space → Space) (hc : RadialCollar V) (n : ℕ)
    (x : Space) (hx : ‖x‖ = dyad n) :
    shellField V =ᶠ[𝓝 x] fun y => (-‖y‖ ^ 2) • y := by
  obtain ⟨ε, hε, hV⟩ := hc
  have hc' : RadialCollar V := ⟨ε, hε, hV⟩
  have hd : 2 * dyad (n + 1) = dyad n := by unfold dyad; rw [pow_succ]; ring
  have hr := dyad_pos n
  have hs := dyad_pos (n + 1)
  have lower (a : ℝ) (ha : a < ‖x‖) : ∀ᶠ y in 𝓝 x, a < ‖y‖ :=
    continuous_norm.continuousAt (Ioi_mem_nhds ha)
  have upper (a : ℝ) (ha : ‖x‖ < a) : ∀ᶠ y in 𝓝 x, ‖y‖ < a :=
    continuous_norm.continuousAt (Iio_mem_nhds ha)
  filter_upwards [lower (dyad (n+1)) (by rw [hx, ← hd]; linarith),
    upper (2 * dyad n) (by rw [hx]; linarith),
    lower ((2-ε) * dyad (n+1)) (by rw [hx, ← hd]; nlinarith only [mul_pos hε hs]),
    upper ((1+ε) * dyad n) (by rw [hx]; nlinarith only [mul_pos hε hr])] with y h1 h2 h3 h4
  by_cases hy : dyad n ≤ ‖y‖
  · exact shellField_radial_in_collar V hc' hV (n := n) ⟨hy, h2.le⟩ (Or.inl h4)
  · apply shellField_radial_in_collar V hc' hV (n := n+1) _ (Or.inr h3)
    exact ⟨h1.le, hd ▸ (le_of_not_ge hy)⟩

theorem shellField_near_outer_seam (V : Space → Space) (hc : RadialCollar V)
    (x : Space) (hx : ‖x‖ = 2) :
    shellField V =ᶠ[𝓝 x] fun y => (-‖y‖ ^ 2) • y := by
  classical
  obtain ⟨ε, hε, hV⟩ := hc
  have hc' : RadialCollar V := ⟨ε, hε, hV⟩
  have lower (a : ℝ) (ha : a < ‖x‖) : ∀ᶠ y in 𝓝 x, a < ‖y‖ :=
    continuous_norm.continuousAt (Ioi_mem_nhds ha)
  have upper (a : ℝ) (ha : ‖x‖ < a) : ∀ᶠ y in 𝓝 x, ‖y‖ < a :=
    continuous_norm.continuousAt (Iio_mem_nhds ha)
  filter_upwards [lower 1 (by rw [hx]; norm_num), lower (2-ε) (by rw [hx]; linarith),
    upper 3 (by rw [hx]; norm_num)] with y h1 h2 h3
  by_cases hy : ‖y‖ ≤ 2
  · apply shellField_radial_in_collar V hc' hV (n := 0)
    · simpa [ClosedShell,dyad] using And.intro h1.le hy
    · exact Or.inr (by simpa [dyad] using h2)
  · have hn : ¬ ∃ n, ClosedShell n y := by
      rintro ⟨n,hn⟩
      exact hy (hn.2.trans (by linarith [dyad_le_one n]))
    rw [shellField, dif_neg hn]
    exact outerRadial_eq_radial h3.le

end MO490419Dynamics

namespace MO490419Dynamics

open OMA.S_mo_490419

theorem cubicRadial_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Space => (-‖x‖^2) • x) :=
  (contDiff_norm_sq ℝ).neg.smul contDiff_id

theorem outerRadial_contDiff {n : ℕ∞} : ContDiff ℝ n outerRadial :=
  outerBump.contDiff.smul cubicRadial_contDiff

theorem cubicRadial_fderiv_bound (x : Space) :
    ‖fderiv ℝ (fun y : Space => (-‖y‖^2) • y) x‖ ≤ 3 * ‖x‖^2 := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.smul (hasFDerivAt_id x)).fderiv
  change ‖fderiv ℝ ((-fun y : Space => ‖y‖^2) • (id : Space → Space)) x‖ ≤ 3 * ‖x‖^2
  rw [hd]
  simp only [Pi.neg_apply, id_eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
    ContinuousLinearMap.norm_id, mul_one, ContinuousLinearMap.norm_smulRight_apply, norm_neg]
  have hsum : ‖2 • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
    rw [two_smul]
    exact (norm_add_le _ _).trans_eq (by rw [innerSL_apply_norm]; ring)
  nlinarith [mul_le_mul_of_nonneg_right hsum (norm_nonneg x)]

end MO490419Dynamics

/-! A removable singularity criterion for a vector field on shrinking shells.
The bounds are required only in the open unit ball. -/
namespace MO490419

open Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_one_at_shell_limit (V : E → F) (C : ℝ) (hC : 0 < C)
    (hzero : V 0 = 0)
    (hreg : ∀ x ≠ 0, ContDiffAt ℝ 1 V x)
    (hsize : ∀ x : E, ‖x‖ < 1 → ‖V x‖ ≤ C * ‖x‖ ^ 2)
    (hder : ∀ x : E, x ≠ 0 → ‖x‖ < 1 → ‖fderiv ℝ V x‖ ≤ C * ‖x‖) :
    ContDiff ℝ 1 V := by
  have hd0 : HasFDerivAt V (0 : E →L[ℝ] F) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [hzero, sub_zero, zero_apply]
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hε hC))]
      with x hx
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
    have hc : C * ‖x‖ ≤ ε := by
      simpa [mul_comm] using ((lt_div_iff₀ hC).mp hx.2).le
    calc
      ‖V x‖ ≤ C * ‖x‖ ^ 2 := hsize x hx.1
      _ = (C * ‖x‖) * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro x
    by_cases hx : x = 0
    · simpa [hx] using hd0.differentiableAt
    · exact (hreg x hx).differentiableAt (by simp)
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), ?_⟩
      intro y hy
      rw [dist_zero_right, lt_min_iff] at hy
      rw [hd0.fderiv, dist_zero_right]
      by_cases hy0 : y = 0
      · simpa [hy0, hd0.fderiv] using hε
      · apply lt_of_le_of_lt (hder y hy0 hy.1)
        simpa [mul_comm] using (lt_div_iff₀ hC).mp hy.2
    · exact ((hreg x hx).fderiv_right (m := 0) (by simp)).continuousAt


end MO490419

namespace MO490419Dynamics

open Filter OMA.S_mo_490419
open scoped Topology

theorem dyad_step (n : ℕ) : 2 * dyad (n + 1) = dyad n := by
  unfold dyad
  rw [pow_succ]
  ring

theorem exists_closedShell {x : Space} (hx : x ≠ 0) (hx2 : ‖x‖ ≤ 2) :
    ∃ n, ClosedShell n x := by
  have ht : Tendsto dyad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ex : ∃ n, dyad n ≤ ‖x‖ :=
    ((ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))).exists).imp (fun _ h => h.le)
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases hidx : Nat.find ex with
  | zero => simpa [dyad] using hx2
  | succ n =>
    rw [dyad_step]
    have hn : ¬ dyad n ≤ ‖x‖ := Nat.find_min ex (by omega)
    exact (lt_of_not_ge hn).le

theorem shellField_eq_outer_of_large (V : Space → Space) {x : Space} (hx : 2 < ‖x‖) :
    shellField V x = outerRadial x := by
  have h : ¬∃ n, ClosedShell n x := by
    rintro ⟨n, hn⟩
    have := hn.2
    have := dyad_le_one n
    linarith
  simp [shellField, h]

theorem local_model_of_shell (V : Space → Space) (hc : RadialCollar V)
    (hseam : ∀ n x, ‖x‖ = 2 * dyad n →
      shellField V =ᶠ[𝓝 x] fun y => (-‖y‖ ^ 2) • y)
    {x : Space} {n : ℕ} (hn : ClosedShell n x) :
    (shellField V =ᶠ[𝓝 x] fun y => (-‖y‖ ^ 2) • y) ∨
    (shellField V =ᶠ[𝓝 x] rescale V (dyad n)) := by
  rcases hn.1.eq_or_lt with he | h₁
  · exact Or.inl (hseam (n+1) x (by rw [dyad_step]; exact he.symm))
  rcases hn.2.eq_or_lt with he | h₂
  · exact Or.inl (hseam n x he)
  right
  have ha : ∀ᶠ y in 𝓝 x, dyad n < ‖y‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds h₁)
  have hb : ∀ᶠ y in 𝓝 x, ‖y‖ < 2 * dyad n :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds h₂)
  filter_upwards [ha, hb] with y hy hy'
  exact shellField_eq V hc ⟨hy.le, hy'.le⟩

theorem shellField_contDiff_from_local_models (V : Space → Space) (hV : ContDiff ℝ 1 V)
    (hc : RadialCollar V)
    (hseam : ∀ n x, ‖x‖ = 2 * dyad n →
      shellField V =ᶠ[𝓝 x] fun y => (-‖y‖ ^ 2) • y)
    (hrad : ContDiff ℝ 1 (fun y : Space => (-‖y‖ ^ 2) • y))
    (hout : ContDiff ℝ 1 outerRadial)
    (hderRad : ∀ x : Space, ‖fderiv ℝ (fun y : Space => (-‖y‖ ^ 2) • y) x‖ ≤ 3 * ‖x‖ ^ 2) :
    ContDiff ℝ 1 (shellField V) := by
  have hdV : Continuous (fderiv ℝ V) := (contDiff_one_iff_fderiv.mp hV).2
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    hdV.continuousOn
  let C := max 3 (max B D)
  have h3 : 3 ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have shellBounds {x : Space} {n : ℕ} (hs : ClosedShell n x) :
      ‖rescale V (dyad n) x‖ ≤ C * ‖x‖^2 ∧
        ‖fderiv ℝ (rescale V (dyad n)) x‖ ≤ C * ‖x‖ := by
    have hr := dyad_pos n
    have hy : (dyad n)⁻¹ • x ∈ Metric.closedBall (0 : Space) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).2 hs.2
    exact rescale_bounds V hr (dyad_le_one n) x hs.1
      (hV.differentiable (by norm_num)).differentiableAt ((hB _ hy).trans hBC)
      ((hD _ hy).trans hDC)
  apply MO490419.contDiff_one_at_shell_limit (shellField V) C (by linarith)
    (shellField_zero V)
  · intro x hx
    by_cases hlarge : 2 < ‖x‖
    · apply hout.contDiffAt.congr_of_eventuallyEq
      have hnear : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
        continuous_norm.continuousAt.eventually (lt_mem_nhds hlarge)
      exact hnear.mono (fun _ hy => shellField_eq_outer_of_large V hy)
    obtain ⟨n,hs⟩ := exists_closedShell hx (le_of_not_gt hlarge)
    rcases local_model_of_shell V hc hseam hs with h | h
    · exact hrad.contDiffAt.congr_of_eventuallyEq h
    · apply ContDiffAt.congr_of_eventuallyEq _ h
      have hres : ContDiff ℝ 1 (rescale V (dyad n)) := by
        unfold rescale
        have hpre : ContDiff ℝ 1 (fun y : Space => (dyad n)⁻¹ • y) := by fun_prop
        have hscalar : ContDiff ℝ 1 (fun _ : Space => dyad n ^ 3) := contDiff_const
        exact hscalar.smul (hV.comp hpre)
      exact hres.contDiffAt
  · intro x hx1
    by_cases hx : x = 0
    · simp [hx, shellField_zero]
    obtain ⟨n, hs⟩ := exists_closedShell hx (by linarith)
    rw [shellField_eq V hc hs]
    exact (shellBounds hs).1
  · intro x hx hx1
    obtain ⟨n, hs⟩ := exists_closedShell hx (by linarith)
    rcases local_model_of_shell V hc hseam hs with h | h
    · rw [h.fderiv_eq]
      calc
        _ ≤ 3 * ‖x‖ ^ 2 := hderRad _
        _ ≤ C * ‖x‖ := mul_le_mul h3 (by nlinarith [norm_nonneg x]) (sq_nonneg _)
          (by linarith)
    · rw [h.fderiv_eq]
      exact (shellBounds hs).2

end MO490419Dynamics

open MO490419Dynamics OMA.S_mo_490419

theorem OMA.solution : OMA.R_mo_490419_R1.H2 := by
  intro V hV hc
  change RadialCollar V at hc
  refine ⟨shellField V, ?_, shellField_bound V hV.continuous, shellField_zero V, ?_⟩
  · apply shellField_contDiff_from_local_models V hV hc _ cubicRadial_contDiff
      outerRadial_contDiff cubicRadial_fderiv_bound
    intro n x hx
    cases n with
    | zero =>
      exact shellField_near_outer_seam V hc x (by simpa [dyad] using hx)
    | succ n =>
      exact shellField_near_seam V hc n x (by simpa only [dyad_step] using hx)
  · intro n x
    dsimp only
    intro hx
    exact shellField_eq V hc (n := n) (x := x) hx
