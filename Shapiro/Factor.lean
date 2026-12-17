import Shapiro.Basic

/-! # The factorization on the real axis and preservation of simple zeros -/

noncomputable section
namespace Shapiro

def phase (B x : ℝ) : ℂ := Complex.exp (((B * x : ℝ) : ℂ) * Complex.I)
def multiplier (B x : ℝ) : ℂ := phase B x + (T x : ℂ)

theorem norm_phase (B x : ℝ) : ‖phase B x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem multiplier_ne_zero (B x : ℝ) : multiplier B x ≠ 0 := by
  intro h
  have hh : phase B x = -(T x : ℂ) := eq_neg_of_add_eq_zero_left h
  have hu := norm_phase B x
  rw [hh, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one (one_lt_T x))] at hu
  exact (one_lt_T x).ne hu.symm

theorem phase_inv (B x : ℝ) :
    (phase B x)⁻¹ = Complex.exp (-(((B * x : ℝ) : ℂ) * Complex.I)) :=
  (Complex.exp_neg _).symm

theorem g_complex (B x : ℝ) :
    (g B x : ℂ) = phase B x + (phase B x)⁻¹ - (T x : ℂ) := by
  unfold g
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.two_cos, neg_mul, phase_inv]
  rfl

private theorem factor_algebra (a b y : ℂ) (hab : a * b = 1) (hy : y ≠ 0) :
    y^2 + a * y⁻¹ + 1 / 2 * (b * y⁻¹) + -1 * a^2 + -1 / 4 * b^2 =
      (y + y⁻¹ - (a + 1 / 2 * b)) * (y + (a + 1 / 2 * b)) := by
  have hyy := inv_mul_cancel₀ hy
  linear_combination hab - hyy

theorem f_expansion (B x : ℝ) :
    f B x = phase B x ^ 2 + Complex.exp (-(x : ℂ)) * (phase B x)⁻¹ +
      1 / 2 * (Complex.exp (x : ℂ) * (phase B x)⁻¹) +
      -1 * Complex.exp (-(x : ℂ)) ^ 2 + -1 / 4 * Complex.exp (x : ℂ) ^ 2 := by
  have split (a b : ℂ) (h : a = b + b) :
      Complex.exp a = Complex.exp b ^ 2 := by rw [h, Complex.exp_add, sq]
  have e0 : wave (2 * Complex.I * B) x = phase B x ^ 2 := by
    unfold wave phase
    apply split
    push_cast
    ring
  have e1 : wave (-1 - Complex.I * B) x =
      Complex.exp (-(x : ℂ)) * (phase B x)⁻¹ := by
    unfold wave
    rw [phase_inv, ← Complex.exp_add, Complex.ofReal_mul]
    congr 1
    ring
  have e2 : wave (1 - Complex.I * B) x =
      Complex.exp (x : ℂ) * (phase B x)⁻¹ := by
    unfold wave
    rw [phase_inv, ← Complex.exp_add, Complex.ofReal_mul]
    congr 1
    ring
  have e3 : wave (-2) x = Complex.exp (-(x : ℂ)) ^ 2 := by
    unfold wave
    apply split
    ring
  have e4 : wave 2 x = Complex.exp (x : ℂ) ^ 2 := by
    unfold wave
    apply split
    ring
  simp only [f, Fin.sum_univ_succ, coeff, spectrum, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  rw [e0, e1, e2, e3, e4]
  ring

/-- Formula (3) of the paper. The second factor never vanishes on the real axis. -/
theorem factor (B x : ℝ) : f B x = (g B x : ℂ) * multiplier B x := by
  rw [f_expansion, g_complex]
  unfold multiplier T
  push_cast
  apply factor_algebra
  · rw [← Complex.exp_add]; simp
  · exact Complex.exp_ne_zero _

theorem zero_iff (B x : ℝ) : f B x = 0 ↔ g B x = 0 := by
  rw [factor, mul_eq_zero, or_iff_left (multiplier_ne_zero B x), Complex.ofReal_eq_zero]

theorem deriv_at_zero (B x : ℝ) (h : g B x = 0) :
    deriv (f B) x = ((deriv (g B) x : ℝ) : ℂ) * multiplier B x := by
  have hg : DifferentiableAt ℝ (g B) x := by unfold g T; fun_prop
  have hm : DifferentiableAt ℝ (multiplier B) x := by
    have ht : DifferentiableAt ℝ T x := by unfold T; fun_prop
    have hp := ((((hasDerivAt_id' x).const_mul B).ofReal_comp).mul_const Complex.I).cexp
    exact (hp.add ht.hasDerivAt.ofReal_comp).differentiableAt
  have he : f B = fun t : ℝ => (g B t : ℂ) * multiplier B t := funext (factor B)
  rw [he]
  have hd := (hg.hasDerivAt.ofReal_comp.mul hm.hasDerivAt).deriv
  simp only [h, Complex.ofReal_zero, zero_mul, add_zero] at hd
  exact hd

theorem simple_iff (B x : ℝ) (h : g B x = 0) :
    deriv (f B) x ≠ 0 ↔ deriv (g B) x ≠ 0 := by
  rw [deriv_at_zero B x h, ne_eq, mul_eq_zero, or_iff_left (multiplier_ne_zero B x),
    Complex.ofReal_eq_zero]

end Shapiro
