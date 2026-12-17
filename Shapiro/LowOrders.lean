import Shapiro.Main
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The exact bounds in orders one and two

We work with all solutions of class C^k. An integrating factor proves
uniqueness for the first-order equation. In order two, compare the moduli
of two first-order solutions at the alleged zeros. For a double characteristic
root the integrating factor gives an affine function instead.
-/

noncomputable section
namespace Shapiro
open Polynomial

namespace LowOrderAux

theorem derivative_wave (a : ℂ) (t : ℝ) :
    HasDerivAt (wave a) (a * wave a t) t := by
  rw [mul_comm a (wave a t)]
  simpa only [wave, mul_one] using
    ((hasDerivAt_id' (t : ℂ)).const_mul a).cexp.comp_ofReal

theorem product_deriv {y : ℝ → ℂ} (a : ℂ) {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (fun t => y t * wave (-a) t)
      ((deriv y x - a * y x) * wave (-a) x) x := by
  convert hy.hasDerivAt.mul (derivative_wave (-a) x) using 1
  ring

theorem fixed_value {y : ℝ → ℂ} (h : ∀ x, HasDerivAt y 0 x) (x z : ℝ) :
    y x = y z :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x z

theorem integrating_factor {a : ℂ} {y : ℝ → ℂ}
    (h : ∀ t, HasDerivAt y (a * y t) t) (x z : ℝ) :
    y x * wave (-a) x = y z * wave (-a) z := by
  apply fixed_value (y := fun t => y t * wave (-a) t) _ x z
  intro t
  simpa only [(h t).deriv, sub_self, zero_mul] using
    product_deriv a (h t).differentiableAt

theorem first_unique {a : ℂ} {y : ℝ → ℂ}
    (h : ∀ t, HasDerivAt y (a * y t) t) {x : ℝ} (hx : y x = 0) : y = 0 := by
  funext z
  have hh := integrating_factor h z x
  rw [hx, zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_right (Complex.exp_ne_zero _)

/-- An elementary construction of the two complex characteristic roots
    using a logarithm to take a square root when the discriminant is nonzero. -/
theorem roots (s c : ℂ) : ∃ a b : ℂ, a + b = s ∧ a * b = c := by
  have hs (w : ℂ) : ∃ d : ℂ, d ^ 2 = w := by
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw]⟩
    · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
  obtain ⟨d, hd⟩ := hs (s ^ 2 - 4 * c)
  exact ⟨(s+d)/2, (s-d)/2, by ring, by linear_combination -hd / 4⟩

def residual (a : ℂ) (y : ℝ → ℂ) (x : ℝ) : ℂ := deriv y x - a * y x

theorem residual_deriv {a b : ℂ} {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (h : ∀ t, a * b * y t - (a + b) * deriv y t + deriv (deriv y) t = 0) (x : ℝ) :
    HasDerivAt (residual a y) (b * residual a y x) x := by
  have hy' := hy.differentiable (by norm_num) x
  have hy'' := hy.differentiable_deriv_two x
  convert hy''.hasDerivAt.sub (hy'.hasDerivAt.const_mul a) using 1
  unfold residual
  linear_combination -(h x)

theorem nonzero_deriv {a b : ℂ} {y : ℝ → ℂ} (hy : Differentiable ℝ y)
    (hu : ∀ t, HasDerivAt (residual a y) (b * residual a y t) t)
    (hn : y ≠ 0) {x : ℝ} (hx : y x = 0) : deriv y x ≠ 0 := by
  intro hd
  have hz : residual a y x = 0 := by simp [residual, hx, hd]
  have hzero := first_unique hu hz
  apply hn
  apply first_unique (a := a) _ hx
  intro t
  have he : deriv y t - a * y t = 0 := congrFun hzero t
  rw [← sub_eq_zero.mp he]
  exact (hy t).hasDerivAt

/-- If the characteristic roots have distinct real parts, a nonzero
    first derivative at a zero excludes any other zero. -/
theorem distinct_case {a b : ℂ} {y : ℝ → ℂ} (hab : a.re ≠ b.re)
    (hu : ∀ t, HasDerivAt (residual a y) (b * residual a y t) t)
    (hv : ∀ t, HasDerivAt (residual b y) (a * residual b y t) t)
    {x z : ℝ} (hx : y x = 0) (hz : y z = 0) (hd : deriv y x ≠ 0) : x = z := by
  have h₁ := integrating_factor hu x z
  have h₂ := integrating_factor hv x z
  simp only [residual, hx, hz, mul_zero, sub_zero] at h₁ h₂
  have hw : wave (-b) x * wave (-a) z = wave (-a) x * wave (-b) z := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← mul_assoc, h₁, h₂]
    ring
  unfold wave at hw
  rw [← Complex.exp_add, ← Complex.exp_add] at hw
  have he := congrArg norm hw
  rw [Complex.norm_exp, Complex.norm_exp] at he
  have hr := Real.exp_injective he
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hr
  have hm : (a.re - b.re) * (x - z) = 0 := by linarith only [hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hab))

/-- In the repeated-root case the derivative after multiplication by the
    integrating factor is a nonzero constant. -/
theorem repeated_case {a : ℂ} {y : ℝ → ℂ} (hy : Differentiable ℝ y)
    (hu : ∀ t, HasDerivAt (residual a y) (a * residual a y t) t)
    {x z : ℝ} (hx : y x = 0) (hz : y z = 0) (hd : deriv y x ≠ 0) : x = z := by
  let c := residual a y x * wave (-a) x
  have hc : c ≠ 0 := by
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    simpa only [residual, hx, mul_zero, sub_zero] using hd
  let v := fun t : ℝ => y t * wave (-a) t - (t : ℂ) * c
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have hprod : HasDerivAt (fun s => y s * wave (-a) s) c t := by
      unfold c
      rw [integrating_factor hu x t]
      exact product_deriv a (hy t)
    have hh := (hasDerivAt_id' t).ofReal_comp.mul_const c
    simpa only [Complex.ofReal_one, one_mul, sub_self, v] using hprod.sub hh
  have he := fixed_value hv x z
  simp only [v, hx, hz, zero_mul, zero_sub, neg_inj] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hc he)

end LowOrderAux

open LowOrderAux

/-- Every nonzero solution in order one is nowhere zero. -/
theorem order_one_no_zeros {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = 1)
    {y : ℝ → ℂ} (hy : ContDiff ℝ 1 y) (hn : y ≠ 0) (he : ∀ t, ode p y t = 0) :
    {x : ℝ | y x = 0} = ∅ := by
  have hc : p.coeff 1 = 1 := by rw [← hd, hm.coeff_natDegree]
  have hu (t : ℝ) : HasDerivAt y (-p.coeff 0 * y t) t := by
    have h := he t
    simp [ode, hd, hc, Finset.sum_range_succ, iteratedDeriv_succ] at h
    convert (hy.differentiable_one t).hasDerivAt using 1
    linear_combination -h
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hn (first_unique hu hx)

/-- The zero set of any nonzero solution of an admissible second-order
    equation is a subsingleton, even for a repeated characteristic root. -/
theorem order_two_subsingleton {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = 2)
    (ha : admissible p) {y : ℝ → ℂ} (hy : ContDiff ℝ 2 y)
    (hn : y ≠ 0) (he : ∀ t, ode p y t = 0) :
    {x : ℝ | y x = 0}.Subsingleton := by
  have hc : p.coeff 2 = 1 := by rw [← hd, hm.coeff_natDegree]
  obtain ⟨a, b, hs, ht⟩ := roots (-p.coeff 1) (p.coeff 0)
  have hp (w : ℂ) : p.eval w = (w - a) * (w - b) := by
    rw [eval_eq_sum_range]
    simp [hd, hc, Finset.sum_range_succ]
    linear_combination w * hs - ht
  have ha' : p.eval a = 0 := by simp [hp]
  have hb' : p.eval b = 0 := by simp [hp]
  have ho (t : ℝ) : a * b * y t - (a + b) * deriv y t + deriv (deriv y) t = 0 := by
    have h := he t
    simp [ode, hd, hc, Finset.sum_range_succ, iteratedDeriv_succ] at h
    rw [hs, ht, neg_mul, sub_neg_eq_add]
    exact h
  have hu := residual_deriv hy ho
  have hy' := hy.differentiable (by norm_num)
  intro x hx z hz
  have hdx := nonzero_deriv hy' hu hn hx
  by_cases hab : a.re = b.re
  · have hab' := ha a b ha' hb' hab
    subst b
    exact repeated_case hy' hu hx hz hdx
  · have hv := residual_deriv (a := b) (b := a) hy (by
      intro t
      rw [mul_comm b a, add_comm b a]
      exact ho t)
    exact distinct_case hab hu hv hx hz hdx

/-- The uniform upper bound and an example attaining it, in a formulation
    that requires finiteness of the zero set explicitly. -/
def SharpOrderBound (k m : ℕ) : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = k → admissible p →
    ∀ y : ℝ → ℂ, ContDiff ℝ k y → y ≠ 0 → (∀ t, ode p y t = 0) →
      {x : ℝ | y x = 0}.Finite ∧ {x : ℝ | y x = 0}.ncard ≤ m) ∧
  (∃ (p : ℂ[X]) (y : ℝ → ℂ), p.Monic ∧ p.natDegree = k ∧ admissible p ∧
    ContDiff ℝ k y ∧ y ≠ 0 ∧ (∀ t, ode p y t = 0) ∧
      {x : ℝ | y x = 0}.Finite ∧ {x : ℝ | y x = 0}.ncard = m)

theorem SharpOrderBound.uniform {k m : ℕ} (h : SharpOrderBound k m) : UniformBound k :=
  ⟨m, h.1⟩

private theorem X_admissible (n : ℕ) : admissible ((X : ℂ[X]) ^ n) := by
  intro u v hu hv _
  rw [eval_pow, eval_X] at hu hv
  have hu' : u = 0 := Classical.byContradiction fun h => pow_ne_zero n h hu
  have hv' : v = 0 := Classical.byContradiction fun h => pow_ne_zero n h hv
  exact hu'.trans hv'.symm

/-- M₁ = 0. Take y = 1 in the equation y′ = 0. -/
theorem M_one : SharpOrderBound 1 0 := by
  constructor
  · intro p hm hd _ y hy hn he
    have hc : ContDiff ℝ 1 y := by simpa using hy
    rw [order_one_no_zeros hm hd hc hn he]
    simp
  · refine ⟨X, fun _ => 1, monic_X, natDegree_X, by simpa using X_admissible 1,
      contDiff_const, ?_, ?_, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · intro t
      simp [ode, Finset.sum_range_succ, iteratedDeriv_succ]
    · simp
    · simp

/-- M₂ = 1. Take y(x) = x in the equation y″ = 0. -/
theorem M_two : SharpOrderBound 2 1 := by
  constructor
  · intro p hm hd ha y hy hn he
    have hc : ContDiff ℝ 2 y := by simpa using hy
    have hs := order_two_subsingleton hm hd ha hc hn he
    exact ⟨hs.finite, (Set.ncard_le_one hs.finite).mpr fun _ hx _ hz => hs hx hz⟩
  · let y := fun t : ℝ => (t : ℂ)
    have hz : {x : ℝ | y x = 0} = {0} := by ext; simp [y]
    refine ⟨X ^ 2, y, monic_X_pow 2, by simp, X_admissible 2,
      Complex.ofRealCLM.contDiff, ?_, ?_, ?_, ?_⟩
    · intro h
      have he := congrFun h 1
      simp [y] at he
    · intro t
      have hd : deriv y = fun _ => (1 : ℂ) := by
        funext s
        simpa only [Complex.ofReal_one, y] using (hasDerivAt_id' s).ofReal_comp.deriv
      simp [ode, iteratedDeriv_succ, coeff_X_pow, hd]
    · rw [hz]
      exact Set.finite_singleton _
    · rw [hz, Set.ncard_singleton]

end Shapiro
