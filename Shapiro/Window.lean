import Shapiro.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The fixed window

Clearing the positive denominator of T(x) - 2 gives a quadratic in exp x.
Its two roots are positive; their logarithms are exactly the endpoints
of the interval in the paper.
-/

noncomputable section
namespace Shapiro

open Real Set

def window : Set ℝ := Icc (log (2 - √2)) (log (2 + √2))

private theorem sq_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem lower_pos : (0 : ℝ) < 2 - √2 := by
  nlinarith only [sq_two]

private theorem upper_pos : (0 : ℝ) < 2 + √2 := by positivity

private theorem endpoint_lt : (2 : ℝ) - √2 < 2 + √2 := by
  linarith only [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

private theorem T_factor (x : ℝ) :
    (T x - 2) * (2 * exp x) = (exp x - (2 - √2)) * (exp x - (2 + √2)) := by
  have h : exp (-x) * exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold T
  linear_combination 2 * h + sq_two

theorem T_le_two_iff (x : ℝ) : T x ≤ 2 ↔ x ∈ window := by
  have hp : 0 < 2 * exp x := by positivity
  rw [window, mem_Icc, Real.log_le_iff_le_exp lower_pos, Real.le_log_iff_exp_le upper_pos]
  rw [← sub_nonpos, ← mul_le_mul_iff_left₀ hp, zero_mul, T_factor, mul_nonpos_iff,
      sub_nonneg, sub_nonpos, sub_nonpos, sub_nonneg]
  exact or_iff_left (fun h => endpoint_lt.not_ge (h.2.trans h.1))

theorem T_lt_two_iff (x : ℝ) :
    T x < 2 ↔ x ∈ Ioo (log (2 - √2)) (log (2 + √2)) := by
  have hp : 0 < 2 * exp x := by positivity
  rw [mem_Ioo, Real.log_lt_iff_lt_exp lower_pos, Real.lt_log_iff_exp_lt upper_pos]
  rw [← sub_neg, ← mul_lt_mul_iff_left₀ hp, zero_mul, T_factor, mul_neg_iff,
      sub_pos, sub_neg, sub_neg, sub_pos]
  exact or_iff_left (fun h => endpoint_lt.not_gt (h.2.trans h.1))

theorem window_left :
    log (2 - √2) = 1 / 2 * log 2 - log (1 + √2) := by
  have hp : 0 < (1 : ℝ) + √2 := by positivity
  have he : (2 : ℝ) - √2 = √2 / (1 + √2) := by
    apply (eq_div_iff hp.ne').mpr
    linear_combination -sq_two
  rw [he, Real.log_div (by positivity) hp.ne', Real.log_sqrt (by norm_num)]
  ring

theorem window_right :
    log (2 + √2) = 1 / 2 * log 2 + log (1 + √2) := by
  have he : (2 : ℝ) + √2 = √2 * (1 + √2) := by
    linear_combination -sq_two
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by norm_num)]
  ring

theorem window_eq :
    window = Icc (1 / 2 * log 2 - log (1 + √2)) (1 / 2 * log 2 + log (1 + √2)) := by
  rw [window, window_left, window_right]

theorem window_length :
    log (2 + √2) - log (2 - √2) = 2 * log (1 + √2) := by
  rw [window_left, window_right]
  ring

end Shapiro
