import Mathlib

namespace BSD400

noncomputable def f (x : ℝ) : ℝ :=
  1-x-x^2+x^3/2-x^4+x^5-x^6-x^8/(1-x)

noncomputable def penalty (x : ℝ) : ℝ :=
  if x ≤ 7/10 then 0 else 11/100

set_option maxHeartbeats 1500000 in
theorem lower (x A B δ : ℝ) (hx : 0 ≤ x) (hu : x ≤ 731/1000)
    (hA : -1 ≤ A) (ha' : A ≤ 1) (hB : -1 ≤ B) (hd : δ ≤ 1) :
    f x - penalty x ≤
      1+A*x+B*x^2+(A^2-δ/2)*x^3-x^4+A*B*x^5-x^6+(A^3-δ*A)*x^7-x^8/(1-x) := by
  have hp (n : ℕ) : x^n ≤ (731/1000 : ℝ)^n := by gcongr
  have ha : 0 ≤ A+1 := by linarith
  have hb : 0 ≤ B+1 := by linarith
  have u : 0 ≤ 1 + (A-2)*x^4 := by
    nlinarith only [hp 4,mul_nonneg ha (pow_nonneg hx 4)]
  have v : 0 ≤ 1 + A*x^3 := by
    nlinarith only [hp 3,mul_nonneg ha (pow_nonneg hx 3)]
  have w : 0 ≤ 1/2 + A*x^4 := by
    nlinarith only [hp 4,mul_nonneg ha (pow_nonneg hx 4)]
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg (A+1)) (pow_nonneg hx 3)) u
  have h₂ := mul_nonneg (mul_nonneg hb (pow_nonneg hx 2)) v
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) (pow_nonneg hx 3)) w
  have p : 0 ≤ 1-x^4 := by nlinarith only [hp 4]
  let c := (A+1)*x*(1-x^4)
  have c₀ : 0 ≤ c := mul_nonneg (mul_nonneg ha hx) p
  have c₁ : c ≤ 3/2 := by
    have h : (A+1)*x ≤ 2*x := mul_le_mul_of_nonneg_right (by linarith) hx
    have h' : c ≤ (A+1)*x*1 := mul_le_mul_of_nonneg_left
      (by linarith [pow_nonneg hx 4]) (mul_nonneg ha hx)
    linarith
  have h₀ : -penalty x ≤ c*(1-2*x^2) := by
    by_cases he : x ≤ 7/10
    · rw [penalty, if_pos he, neg_zero]
      have h : x^2 ≤ (7/10 : ℝ)^2 := by gcongr
      exact mul_nonneg c₀ (by nlinarith only [h])
    · rw [penalty, if_neg he]
      have h : 0 ≤ 1 - 2*x^2 + 7/100 := by nlinarith only [hp 2]
      nlinarith only [mul_nonneg c₀ h,c₁]
  unfold c at h₀
  unfold f
  nlinarith only [h₀,h₁,h₂,h₃]

noncomputable def P (l u : ℝ) : ℝ := f u * (u^2-l^2)/(1-l^2)
noncomputable def M (l u : ℝ) : ℝ := (f u-penalty u)*(u-l)*(1+u)/(2*(1-u))

set_option maxHeartbeats 3000000 in
theorem certificate :
    1/50 < P 0 0.18 + P 0.18 0.25 + P 0.25 0.32 + P 0.32 0.4 +
      P 0.4 0.45 + P 0.45 0.5 + P 0.5 0.55 + P 0.55 0.6 +
      M 0.6 0.625 + M 0.625 0.65 + M 0.65 0.675 + M 0.675 0.7 +
      M 0.7 0.715 + M 0.715 0.731 := by
  norm_num [P,M,f,penalty]
theorem decreasing {x z : ℝ} (hx : 0 ≤ x) (h : x ≤ z) (hz : z ≤ 731/1000) :
    f z ≤ f x := by
  have hz0 : 0 ≤ z := hx.trans h
  have hd : 0 < 1-z := by linarith
  have h2 : x^2*(2-x) ≤ z^2*(2-z) := by
    have hp : 0 ≤ (x+z)*(2-z)-x^2 := by
      nlinarith only [mul_nonneg hx (show 0 ≤ 2-z-x by linarith),
        mul_nonneg hz0 (show 0 ≤ 2-z by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hp]
  have h4 : x^4*(1-x) ≤ z^4*(1-z) := by
    have hp : 4*x^3 ≤ x^3+x^2*z+x*z^2+z^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 3*x^2+2*x*z+z^2 by positivity)]
    have hr : 0 ≤ (x^3+x^2*z+x*z^2+z^3)*(1-z)-x^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hp hd.le,
        mul_nonneg (pow_nonneg hx 3) (show 0 ≤ 4*(1-z)-x by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hr]
  have h6 : x^6 ≤ z^6 := by gcongr
  have h8 : x^8/(1-x) ≤ z^8/(1-z) := by gcongr
  unfold f
  nlinarith only [h,h2,h4,h6,h8]

theorem decay_bound (C : ℝ) (hC : 0 < C) (hc : C ≤ 400) :
    Real.exp (-2*Real.pi / Real.sqrt C) ≤ 731/1000 := by
  have h : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hr : Real.sqrt C ≤ 20 := by nlinarith [Real.sq_sqrt hC.le]
  have he : 314/1000 ≤ 2*Real.pi / Real.sqrt C := by
    apply (le_div_iff₀ h).2
    linarith [Real.pi_gt_d4]
  have hl : 1000/731 ≤ Real.exp (314/1000) := by
    have ht := Real.sum_le_exp_of_nonneg (x := 314/1000) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hq := hl.trans (Real.exp_le_exp.mpr he)
  rw [show -2*Real.pi / Real.sqrt C = -(2*Real.pi / Real.sqrt C) by ring, Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2
  norm_num
  exact hq
theorem endpoint_signs : 0 < f 0.6 ∧ f 0.625 < 0 := by norm_num [f]

theorem log_bounds {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    2*x/(1-x^2) ≤ 1/(-Real.log x) ∧ 1/(-Real.log x) ≤ (1+x)/(2*(1-x)) := by
  have hl : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx hu)
  have h₂ : 0 < 1 - x^2 := by nlinarith
  constructor
  · apply (div_le_div_iff₀ h₂ hl).2
    have h := Real.self_le_sinh_iff.mpr hl.le
    rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hx] at h
    field_simp at h
    nlinarith only [h]
  · apply (div_le_div_iff₀ hl (show 0 < 2*(1-x) by linarith)).2
    have hi : 0 ≤ x⁻¹ - 1 := by rw [sub_nonneg, one_le_inv₀ hx]; exact hu.le
    have h := Real.le_log_one_add_of_nonneg hi
    rw [show 1 + (x⁻¹ - 1) = x⁻¹ by ring, Real.log_inv] at h
    have h' := (div_le_iff₀ (show 0 < x⁻¹ - 1 + 2 by linarith)).1 h
    field_simp at h'
    nlinarith only [h']

end BSD400
#print axioms BSD400.lower
#print axioms BSD400.certificate
#print axioms BSD400.decay_bound
#print axioms BSD400.decreasing
#print axioms BSD400.endpoint_signs
#print axioms BSD400.log_bounds
