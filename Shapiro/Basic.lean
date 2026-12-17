import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The five-term exponential polynomial

All frequency parameters and arguments are real. The coefficients, characteristic
roots and function values are complex. The real part of a characteristic root
is different from that of every other root, even at frequency zero.
-/

noncomputable section
namespace Shapiro

def T (x : ℝ) : ℝ := Real.exp (-x) + (1 / 2 : ℝ) * Real.exp x

def g (B x : ℝ) : ℝ := 2 * Real.cos (B * x) - T x

def wave (a : ℂ) (x : ℝ) : ℂ := Complex.exp (a * (x : ℂ))

def spectrum (B : ℝ) : Fin 5 → ℂ :=
  ![2 * Complex.I * (B : ℂ), -1 - Complex.I * (B : ℂ), 1 - Complex.I * (B : ℂ), -2, 2]

def coeff : Fin 5 → ℂ := ![1, 1, 1/2, -1, -1/4]

def f (B x : ℝ) : ℂ := ∑ j : Fin 5, coeff j * wave (spectrum B j) x

theorem continuous_T : Continuous T := by unfold T; fun_prop

theorem continuous_g (B : ℝ) : Continuous (g B) := by
  unfold g T
  fun_prop

theorem T_square (x : ℝ) :
    (T x)^2 = 2 + (Real.exp (-x) - (1 / 2 : ℝ) * Real.exp x)^2 := by
  have hx : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  unfold T
  linear_combination 2 * hx

theorem one_lt_T (x : ℝ) : 1 < T x := by
  have h : 0 < T x := by unfold T; positivity
  nlinarith [T_square x, sq_nonneg (Real.exp (-x) - (1 / 2 : ℝ) * Real.exp x)]

theorem coeff_ne_zero (j : Fin 5) : coeff j ≠ 0 := by
  fin_cases j <;> norm_num [coeff]

theorem spectrum_re (B : ℝ) (j : Fin 5) :
    (spectrum B j).re = (![0, -1, 1, -2, 2] : Fin 5 → ℝ) j := by
  fin_cases j <;> norm_num [spectrum, Complex.mul_re, Complex.mul_im]

theorem spectrum_re_injective (B : ℝ) :
    Function.Injective (fun j => (spectrum B j).re) := by
  intro i j h
  change (spectrum B i).re = (spectrum B j).re at h
  rw [spectrum_re, spectrum_re] at h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h

theorem f_ne_zero (B : ℝ) : f B 0 ≠ 0 := by
  norm_num [f, Fin.sum_univ_succ, coeff, wave]

end Shapiro
