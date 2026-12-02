import Mathlib

namespace BSD153

private noncomputable def y : ℝ := 301/500

private lemma base (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ y) :
    0 < 1-x-x^2+x^3/2-x^4+x^5-x^6-x^8/(1-x) := by
  have hy : 0 ≤ y := by norm_num [y]
  have hy' : 0 < 1 - y := by norm_num [y]
  have hp (n : ℕ) : x^n ≤ y^n := by gcongr
  have hs : 0 ≤ 1 + x + y - (x^2+x*y+y^2)/2 -
      (x^4+x^3*y+x^2*y^2+x*y^3+y^4) := by
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    unfold y at *
    ring_nf at h2 h3 h4 ⊢
    linarith
  have hm : 1-y-y^2+y^3/2+y^5 ≤ 1-x-x^2+x^3/2+x^5 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hs]
  have ht : x^8/(1-x) ≤ y^8/(1-y) := by gcongr
  have hv : 0 < 1-y-y^2+y^3/2-y^4+y^5-y^6-y^8/(1-y) := by norm_num [y]
  linarith [hp 4, hp 6]

/- Lower bound for a power series after using the first prime-power identities.
Only the lower bounds for the two prime coefficients and the upper bound for δ are needed. -/
set_option maxHeartbeats 1000000 in
theorem series_lower_pos (x A B δ : ℝ) (hx : 0 ≤ x) (hu : x ≤ 301/500)
    (hA : -1 ≤ A) (hB : -1 ≤ B) (hd : δ ≤ 1) :
    0 < 1+A*x+B*x^2+(A^2-δ/2)*x^3-x^4+A*B*x^5-x^6+(A^3-δ*A)*x^7-x^8/(1-x) := by
  have hp (n : ℕ) : x^n ≤ (301/500 : ℝ)^n := by gcongr
  have ha : 0 ≤ A+1 := by linarith
  have hb : 0 ≤ B+1 := by linarith
  have hc : 0 ≤ A^2-A+1 := by nlinarith [sq_nonneg (A-1/2)]
  have u : 0 ≤ 1 + (A-1)*x^2 - x^4 + (A^2-A)*x^6 := by
    nlinarith only [hp 2,hp 4,hp 6,mul_nonneg ha (pow_nonneg hx 2),
      mul_nonneg hc (pow_nonneg hx 6)]
  have v : 0 ≤ 1 + A*x^3 := by
    nlinarith only [hp 3,mul_nonneg ha (pow_nonneg hx 3)]
  have w : 0 ≤ 1/2 + A*x^4 := by
    nlinarith only [hp 4,mul_nonneg ha (pow_nonneg hx 4)]
  have h₁ := mul_nonneg (mul_nonneg ha hx) u
  have h₂ := mul_nonneg (mul_nonneg hb (pow_nonneg hx 2)) v
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) (pow_nonneg hx 3)) w
  nlinarith only [base x hx hu,h₁,h₂,h₃]

theorem decay_bound (C : ℝ) (hC : 0 < C) (hc : C ≤ 153) :
    Real.exp (-2*Real.pi / Real.sqrt C) ≤ 301/500 := by
  have h : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hr : Real.sqrt C < 1237/100 := by nlinarith [Real.sq_sqrt hC.le]
  have he : 2539/5000 ≤ 2*Real.pi / Real.sqrt C := by
    apply (le_div_iff₀ h).2
    linarith [Real.pi_gt_d4]
  have hl : 500/301 ≤ Real.exp (2539/5000) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 2539/5000) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hq := hl.trans (Real.exp_le_exp.mpr he)
  rw [show -2*Real.pi / Real.sqrt C = -(2*Real.pi / Real.sqrt C) by ring, Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2
  norm_num
  exact hq
end BSD153
#print axioms BSD153.series_lower_pos
#print axioms BSD153.decay_bound
