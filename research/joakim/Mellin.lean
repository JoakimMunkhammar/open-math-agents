import Mathlib

namespace SmallLevel

open MeasureTheory Set
noncomputable section

def term (d : ℕ) (b t : ℝ) : ℝ := Real.log t ^ d * Real.exp (-b*t)
def moment (d : ℕ) (b : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), term d b t

theorem term_pos (d : ℕ) (b : ℝ) {t : ℝ} (ht : 1 < t) : 0 < term d b t :=
  mul_pos (pow_pos (Real.log_pos ht) _) (Real.exp_pos _)

theorem term_integrable (d : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (term d b) (Ioi 1) := by
  have bd : IntegrableOn (fun x : ℝ => x ^ d * Real.exp (-b*x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (d:ℝ)) (p := 1)
        (by have : 0 ≤ (d:ℝ) := Nat.cast_nonneg _; linarith) (by norm_num) hb)
  refine (bd.mono_set (Ioi_subset_Ioi zero_le_one)).mono' ?_ ?_
  · unfold term; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (term_pos d b hx)]
    change 1 < x at hx
    unfold term
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_pos hx).le (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]) _) (Real.exp_pos _).le

theorem moment_pos (d : ℕ) {b : ℝ} (hb : 0 < b) : 0 < moment d b := by
  unfold moment
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (term_integrable d hb)]
  · have h : Function.support (term d b) ∩ Ioi 1 = Ioi 1 :=
      inter_eq_right.mpr (fun _ hx => (term_pos d b hx).ne')
    simp [h]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (term_pos d b ht).le

theorem moment_bound (d : ℕ) {b m : ℝ} (hb : 0 < b) (hm : 1 ≤ m) :
    moment d (b*m) ≤ (Real.exp (-b*(m-1))/m) * moment d b := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let f : ℝ → ℝ := fun x => 1+(x-1)/m
  have hfr {x : ℝ} (hx : 1 < x) : 1 < f x ∧ f x ≤ x := by
    unfold f
    constructor
    · linarith [div_pos (sub_pos.mpr hx) hm0]
    · linarith [div_le_self (sub_nonneg.mpr hx.le) hm]
  have hf : f '' Ioi 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hfr hy).1
    · intro hx
      refine ⟨1+(x-1)*m, ?_, ?_⟩
      · change 1 < x at hx
        change 1 < 1 + (x-1)*m
        linarith [mul_pos (sub_pos.mpr hx) hm0]
      · dsimp [f]; field_simp; ring
  have hfi : InjOn f (Ioi 1) := by
    intro x _ y _ h
    dsimp [f] at h
    field_simp at h
    linarith
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (1/m) (Ioi 1) x := by
    intro x _
    exact ((((hasDerivAt_id' x).sub_const 1).div_const m).const_add 1).hasDerivWithinAt
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hfi (term d (b*m))
  rw [hf] at he
  unfold moment
  rw [he, ← integral_const_mul]
  apply integral_mono_of_nonneg _ ((term_integrable d hb).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr hm0)]
    obtain ⟨hy,hxy⟩ := hfr hx
    have hp := pow_le_pow_left₀ (Real.log_pos hy).le
      (Real.log_le_log (zero_lt_one.trans hy) hxy) d
    have eq : -(b*m)*f x = -b*(m-1)+(-b*x) := by dsimp [f]; field_simp; ring
    unfold term
    rw [eq, Real.exp_add]
    calc _ ≤ 1/m * (Real.log x ^ d * (Real.exp (-b*(m-1))*Real.exp (-b*x))) := by gcongr
         _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (abs_nonneg _) (term_pos d _ (hfr hx).1).le

/-- If the weighted absolute tail costs less than the leading term, every
logarithmic moment of this exponential series is strictly positive. -/
theorem series_pos (d : ℕ) {b : ℝ} (hb : 0 < b)
    (m a B : ℕ → ℝ) (m0 : m 0 = 1) (a0 : a 0 = 1) (hm : ∀ n, 1 ≤ m n)
    {S : ℝ} (hs : HasSum B S) (hlt : S < 1)
    (hB : ∀ n, |a (n+1)| * (Real.exp (-b*(m (n+1)-1)) / m (n+1)) ≤ B n) :
    0 < ∫ t in Ioi (1:ℝ), Real.log t ^ d *
      ∑' n, a n * Real.exp (-(b*m n)*t) := by
  let F := fun n t => a n * term d (b*m n) t
  let J := fun n => ∫ t in Ioi (1:ℝ), F n t
  let K := fun n => ∫ t in Ioi (1:ℝ), ‖F n t‖
  have hi n : IntegrableOn (F n) (Ioi 1) :=
    (term_integrable d (mul_pos hb (zero_lt_one.trans_le (hm n)))).const_mul _
  have hJ n : ‖J n‖ ≤ K n := norm_integral_le_integral_norm _
  have hK n : K n = |a n| * moment d (b*m n) := by
    unfold K F moment
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (term_pos d _ ht)]
  have hK0 n : 0 ≤ K n := (norm_nonneg _).trans (hJ n)
  have hKB n : K (n+1) ≤ B n * moment d b := by
    rw [hK]
    calc _ ≤ |a (n+1)| * ((Real.exp (-b*(m (n+1)-1))/m (n+1))*moment d b) :=
             mul_le_mul_of_nonneg_left (moment_bound d hb (hm _)) (abs_nonneg _)
         _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hB n) (moment_pos d hb).le
  have sumB := hs.mul_right (moment d b)
  have sumK : Summable K := (summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun n => hK0 (n+1)) hKB sumB.summable)
  have sumJ : Summable J := sumK.of_norm_bounded hJ
  have tail := tsum_of_norm_bounded sumB (fun n => (hJ (n+1)).trans (hKB n))
  have j0 : J 0 = moment d b := by simp [J, F, a0, m0, moment]
  have pos : 0 < ∑' n, J n := by
    rw [sumJ.tsum_eq_zero_add, j0]
    rw [Real.norm_eq_abs] at tail
    linarith [neg_le_of_abs_le tail, mul_lt_mul_of_pos_right hlt (moment_pos d hb)]
  change 0 < ∑' n, ∫ t in Ioi (1:ℝ), F n t at pos
  rw [integral_tsum_of_summable_integral_norm hi sumK] at pos
  have eq (t : ℝ) : (∑' n, F n t) =
      Real.log t ^ d * ∑' n, a n * Real.exp (-(b*m n)*t) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [F, term]
    ring
  simpa only [eq] using pos

/-- Sparse or full series: the exponent of index n is at least 1 + D*n.
A possible saving in the first coefficient of the tail is measured by c. -/
theorem sparse_pos (d : ℕ) {b D q c : ℝ} (hb : 0 < b) (hD : 0 ≤ D)
    (hq : Real.exp (-b*D) = q) (hq' : q < 1) (hc : 0 ≤ c)
    (m a : ℕ → ℝ) (m0 : m 0 = 1) (a0 : a 0 = 1)
    (hm : ∀ n : ℕ, 1 + D*n ≤ m n) (ha : ∀ n, |a n| ≤ m n)
    (ha1 : |a 1| ≤ c*m 1) (hsmall : c*q + q^2/(1-q) < 1) :
    0 < ∫ t in Ioi (1:ℝ), Real.log t ^ d *
      ∑' n, a n * Real.exp (-(b*m n)*t) := by
  have hqp : 0 < q := hq ▸ Real.exp_pos _
  have hm' n : 1 ≤ m n := (le_add_of_nonneg_right (by positivity)).trans (hm n)
  have hpow (n : ℕ) : Real.exp (-b*(m n-1)) ≤ q^n := by
    rw [← hq, ← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hm n) hb.le]
  have H (n : ℕ) (v : ℝ) (hv : 0 ≤ v) (h : |a n| ≤ v * m n) :
      |a n| * (Real.exp (-b*(m n-1))/m n) ≤ v*q^n := by
    rw [show |a n| * (Real.exp (-b*(m n-1))/m n) =
      (|a n|/m n) * Real.exp (-b*(m n-1)) by ring]
    exact mul_le_mul ((div_le_iff₀ (zero_lt_one.trans_le (hm' n))).mpr h)
      (hpow n) (Real.exp_pos _).le hv
  let B : ℕ → ℝ := fun n => if n = 0 then c*q else q^(n+1)
  have Hs : HasSum (fun n => B (n+1)) (q^2/(1-q)) := by
    simpa [B, pow_add, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, pow_two] using
      (hasSum_geometric_of_lt_one hqp.le hq').mul_right (q*q)
  have Hs' : HasSum B (c*q + q^2/(1-q)) := by
    simpa [B, add_comm] using (hasSum_nat_add_iff 1).mp Hs
  apply series_pos d hb m a B m0 a0 hm' Hs' hsmall
  intro n
  by_cases hn : n = 0
  · subst n; simpa [B] using H 1 c hc ha1
  · simpa [B,hn] using H (n+1) 1 zero_le_one (by simpa using ha (n+1))

/-- An invariant for the sign-adjusted prime-power recurrence. The previous
term controls the size of the next one when the sign changes. -/
theorem recurrence_bound (u : ℕ → ℝ) {c w : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (h0 : u 0 = 1) (h1 : u 1 = c)
    (hr : ∀ n, u (n+2) = c*u (n+1)-w*u n) (n : ℕ) : |u n| ≤ 1 := by
  suffices ∀ n, |u n| ≤ 1 ∧ |u (n+1)| ≤ 1 ∧
      (0 ≤ u n → -w ≤ u (n+1)) ∧ (u n ≤ 0 → u (n+1) ≤ w) from (this n).1
  intro j
  induction j with
  | zero =>
    simp only [zero_add, h0, h1, abs_one, abs_of_nonneg hc]
    exact ⟨le_rfl, hc', fun _ => by linarith, fun h => by linarith⟩
  | succ j ih =>
    obtain ⟨hx, hy, hp, hn⟩ := ih
    refine ⟨hy, ?_⟩
    change |u (j+2)| ≤ 1 ∧ (0 ≤ u (j+1) → -w ≤ u (j+2)) ∧
      (u (j+1) ≤ 0 → u (j+2) ≤ w)
    rw [hr, abs_le]
    obtain ⟨xl,xu⟩ := abs_le.mp hx
    obtain ⟨yl,yu⟩ := abs_le.mp hy
    have hwl := mul_le_mul_of_nonneg_left xl hw
    have hwu := mul_le_mul_of_nonneg_left xu hw
    have hcl := mul_le_mul_of_nonneg_left yl hc
    have hcu := mul_le_mul_of_nonneg_left yu hc
    have hcw := mul_le_mul_of_nonneg_right hc' hw
    refine ⟨?_, fun h => by linarith [mul_nonneg hc h],
      fun h => by linarith [mul_nonpos_of_nonneg_of_nonpos hc h]⟩
    rcases le_total 0 (u j) with h | h
    · have := mul_le_mul_of_nonneg_left (hp h) hc
      have := mul_nonneg hw h
      constructor <;> linarith
    · have := mul_le_mul_of_nonneg_left (hn h) hc
      have := mul_nonpos_of_nonneg_of_nonpos hw h
      constructor <;> linarith

/-- The conclusion of H4 for a given pair and rank. -/
def Window (P : WeakFEPair ℂ) (r : ℕ) : Prop :=
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ r + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ r) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0

/-- A Fourier expansion on the open tail is enough, up to a null set.
No bounds or assumptions on the rank are needed. -/
theorem sparse_window (P : WeakFEPair ℂ) (r : ℕ) {b D q c : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D)
    (hq : Real.exp (-b*D) = q) (hq' : q < 1) (hc : 0 ≤ c)
    (m a : ℕ → ℝ) (m0 : m 0 = 1) (a0 : a 0 = 1)
    (hm : ∀ n : ℕ, 1 + D*n ≤ m n) (ha : ∀ n, |a n| ≤ m n)
    (ha1 : |a 1| ≤ c*m 1) (hsmall : c*q + q^2/(1-q) < 1)
    (hf : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))),
      (P.f t).re = ∑' n, a n * Real.exp (-(b*m n)*t)) :
    Window P r := by
  refine ⟨1, fun _ => r % 2, fun _ => 1, fun _ => by dsimp; omega,
      fun _ => (neg_one_pow_eq_pow_mod_two r).symm, ?_⟩
  have h := sparse_pos (r%2) hb hD hq hq' hc m a m0 a0 hm ha ha1 hsmall
  apply ne_of_gt
  refine lt_of_lt_of_eq h ?_
  apply integral_congr_ae
  filter_upwards [hf] with t ht
  simp only [Fin.sum_univ_one, one_mul, ht]

def scale (C : ℕ) : ℝ := 2*Real.pi / Real.sqrt C

theorem low_level (P : WeakFEPair ℂ) (r C : ℕ) (hC : 0 < C) (hu : C ≤ 82)
    (a : ℕ → ℝ) (a0 : a 0 = 1) (ha : ∀ n : ℕ, |a n| ≤ 1 + (n:ℝ))
    (hf : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))),
      (P.f t).re = ∑' n, a n * Real.exp (-(scale C*(1+(n:ℝ)))*t)) :
    Window P r := by
  have hr : (0:ℝ) < C := by exact_mod_cast hC
  have ht : (C:ℝ) ≤ 82 := by exact_mod_cast hu
  have hp := Real.sqrt_pos.mpr hr
  have hs : Real.sqrt (C:ℝ) < 9.056 := by nlinarith [Real.sq_sqrt hr.le]
  have hk : Real.log 2 < scale C := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith [Real.pi_gt_d4, mul_lt_mul_of_pos_right Real.log_two_lt_d9 hp]
  have hb : 0 < scale C := by unfold scale; positivity
  let q := Real.exp (-scale C)
  have hq : q < 1/2 := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hk)
    rwa [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ)<2), ← one_div] at h
  have hq1 : q < 1 := by linarith
  have hsmall : 1*q + q^2/(1-q) < 1 := by
    have h : q^2/(1-q) < 1-q := (div_lt_iff₀ (sub_pos.mpr hq1)).mpr (by nlinarith)
    linarith
  exact sparse_window P r hb zero_le_one (by simp [q]) hq1 zero_le_one
    (fun n => 1 + (n:ℝ)) a (by simp) a0 (by simp) ha (by simpa using ha 1) hsmall hf

#print axioms series_pos
#print axioms sparse_pos
#print axioms recurrence_bound
#print axioms sparse_window
#print axioms low_level
/-- Gap four, with a first tail coefficient of absolute value at most two. -/
theorem level_gap_four (P : WeakFEPair ℂ) (r C : ℕ) (hC : 0 < C) (hu : C ≤ 2041)
    (a : ℕ → ℝ) (a0 : a 0 = 1) (ha : ∀ n : ℕ, |a n| ≤ 1 + 4*(n:ℝ)) (ha1 : |a 1| ≤ 2)
    (hf : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))),
      (P.f t).re = ∑' n, a n * Real.exp (-(scale C*(1+4*(n:ℝ)))*t)) :
    Window P r := by
  have hr : (0:ℝ) < C := by exact_mod_cast hC
  have ht : (C:ℝ) ≤ 2041 := by exact_mod_cast hu
  have hp := Real.sqrt_pos.mpr hr
  have hs : Real.sqrt (C:ℝ) < 45.178 := by nlinarith [Real.sq_sqrt hr.le]
  have hk : 0.5563 < scale C * 4 := by
    have h : 0.139075 < scale C := (lt_div_iff₀ hp).mpr (by linarith [Real.pi_gt_d6])
    linarith
  have hb : 0 < scale C := by linarith
  let q := Real.exp (-(scale C * 4))
  have hq0 : 0 < q := Real.exp_pos _
  have hq : q < 0.57336 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5563) 7
    norm_num [Finset.sum_range_succ] at h
    dsimp [q]
    rw [Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_lt_exp.mpr hk]
  have hq1 : q < 1 := by linarith
  have hsmall : 2/5*q + q^2/(1-q) < 1 := by
    have h : q^2/(1-q) < 1-2/5*q := (div_lt_iff₀ (sub_pos.mpr hq1)).mpr (by nlinarith)
    linarith
  exact sparse_window P r hb (by norm_num : (0:ℝ) ≤ 4) (by simp [q]) hq1
    (by norm_num : (0:ℝ) ≤ 2/5) (fun n => 1 + 4*(n:ℝ)) a (by simp) a0
    (fun _ => le_rfl) ha (by norm_num; exact ha1) hsmall hf

#print axioms level_gap_four

end
end SmallLevel
