import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BallAllocation

/-- The factor left in the density of a gamma variable of shape n+1 and rate
one after omitting the common exponential factor. -/
noncomputable def gammaFactor (n : ℕ) (u : ℝ) : ℝ := u^n / n.factorial

private theorem secant (k : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) :
    (k+1 : ℕ) * v^k * (u-v) ≤ u^(k+1)-v^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (hv.trans hu)
    have h₂ : 0 ≤ ((k+1 : ℕ) : ℝ)*v^k*(u-v)^2 := by positivity
    push_cast at *
    rw [pow_succ (n := k+1), pow_succ (n := k+1), pow_succ (n := k)]
    rw [pow_succ (n := k),pow_succ (n := k)] at h₁
    rw [pow_succ (n := k)]
    nlinarith only [h₁,h₂]

/-- Comparison for a partner with the same smallest load as the receiver.
The three times are ordered u ≥ v ≥ w ≥ 0, and the original smallest load
is b+1. The donor has b+k+2 balls before a removal. -/
theorem density_exchange (b k : ℕ) {u v w : ℝ}
    (hw : 0 ≤ w) (hvw : w ≤ v) (huv : v ≤ u) :
    gammaFactor (b+k) w *
      (gammaFactor (b+1) u * gammaFactor b v - gammaFactor (b+1) v * gammaFactor b u)
      ≤ gammaFactor b w *
      (gammaFactor (b+k+1) u * gammaFactor b v - gammaFactor (b+k+1) v * gammaFactor b u) := by
  have hv := hw.trans hvw
  have hu := hv.trans huv
  have sec := secant k hv huv
  have hdom : ((b+k+1 : ℕ) : ℝ) * w^k * (u-v) ≤
      ((b+1 : ℕ) : ℝ) * (u^(k+1) - v^(k+1)) := by
    calc
      _ ≤ ((b+k+1 : ℕ) : ℝ) * v^k * (u-v) := by gcongr
      _ ≤ ((b+1 : ℕ) : ℝ) * ((k+1 : ℕ) * v^k * (u-v)) := by
        have hn : ((b+k+1 : ℕ):ℝ) ≤ ((b+1 : ℕ):ℝ) * (k+1 : ℕ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) k,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) k)]
        have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ v^k*(u-v) from mul_nonneg (pow_nonneg hv _) (sub_nonneg.mpr huv))
        simpa [mul_assoc] using hh
      _ ≤ _ := by gcongr
  have hfc : (0:ℝ) < (b.factorial:ℝ) := by positivity
  have hfd : (0:ℝ) < ((b+k).factorial:ℝ) := by positivity
  have eqpow (z : ℝ) : z^(b+k+1) = z^b*z^(k+1) := by rw [Nat.add_assoc,pow_add]
  have hmul := mul_le_mul_of_nonneg_left hdom (show 0 ≤ w^b*u^b*v^b from by positivity)
  unfold gammaFactor
  simp only [eqpow, pow_add w b k, pow_succ u b, pow_succ v b, Nat.factorial_succ, Nat.cast_mul]
  have hb : (0:ℝ) < ((b+1:ℕ):ℝ) := by positivity
  have hbk : (0:ℝ) < ((b+k+1:ℕ):ℝ) := by positivity
  field_simp
  ring_nf at hmul ⊢
  nlinarith only [hmul]
end BallAllocation
