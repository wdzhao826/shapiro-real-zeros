/-
Shapiro real-zero problem. Lean 4.24.0 and Mathlib v4.24.0.
Standalone source. Only Lean and Mathlib are imported. The main theorem is
Shapiro.no_uniform_bound. See Shapiro.explicit_counterexample for the full statement.
The audit at the end separates mathematical premises from kernel axioms.
-/
import Lean.Util.CollectAxioms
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
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/- Shapiro/Basic.lean -/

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

end

/- Shapiro/Factor.lean -/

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

end

/- Shapiro/Exact.lean -/

/-!
# Exact zero count on a fixed interval

On each half-period the endpoints have opposite signs. Between any two
hypothetical zeros in that half-period, monotonicity up to a sign forces
the cosine into a band where the derivative of the entire real function
cannot vanish. This contradicts Rolle's theorem and proves simplicity too.
-/

noncomputable section

open Set Real

namespace Shapiro

namespace ExactAux

/-- The interval under consideration lies in the range where
    1 ≤ exp x ≤ 2. Multiplication by exp x gives the desired quadratic. -/
theorem T_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (π / 5)) :
    0 < T x ∧ T x ≤ 3 / 2 := by
  have he : 1 ≤ exp x := Real.one_le_exp hx.1
  have he' : exp x ≤ 2 := by
    have h : x ≤ Real.log 2 := by
      linarith only [hx.2, Real.pi_lt_d2, Real.log_two_gt_d9]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
  have hprod : exp (-x) * exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold T
  constructor
  · linarith only [Real.exp_pos (-x), he]
  · apply (mul_le_mul_iff_left₀ (Real.exp_pos x)).mp
    have hq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr he')
    linarith only [hprod, hq]

theorem g_deriv_at (B x : ℝ) :
    HasDerivAt (g B)
      (2 * (-sin (B * x) * (B * 1)) - (exp (-x) * (-1) + 1 / 2 * exp x)) x := by
  exact (((hasDerivAt_id' x).const_mul B).cos.const_mul 2).sub
    ((hasDerivAt_id' x).neg.exp.add ((Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)))

theorem g_cont (B : ℝ) : Continuous (g B) :=
  continuous_iff_continuousAt.mpr fun x => (g_deriv_at B x).continuousAt

theorem root_band {x B : ℝ} (hx : x ∈ Icc (0 : ℝ) (π / 5)) (h : g B x = 0) :
    |cos (B * x)| ≤ 3 / 4 := by
  obtain ⟨hp, ht⟩ := T_bounds hx
  unfold g at h
  exact abs_le.mpr ⟨by linarith only [hp, h], by linarith only [ht, h]⟩

/-- Throughout the cosine band containing all roots the derivative is nonzero. -/
theorem regular {x B : ℝ} (hB : 5 ≤ B) (hx : x ∈ Icc (0 : ℝ) (π / 5))
    (hc : |cos (B * x)| ≤ 3 / 4) : deriv (g B) x ≠ 0 := by
  intro hd
  rw [(g_deriv_at B x).deriv] at hd
  have ht := (T_bounds hx).2
  unfold T at ht
  have hb : 0 < B := by linarith only [hB]
  have hs : |sin (B * x)| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_left₀ hb).mp
      linarith only [hd, ht, hB, Real.exp_pos (-x)]
    · apply (mul_le_mul_iff_left₀ hb).mp
      linarith only [hd, ht, hB, Real.exp_pos x]
  have hs2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have hc2 := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
  linarith only [Real.sin_sq_add_cos_sq (B * x), hs2, hc2]

/-- Half-period endpoints, with the frequency held fixed. -/
def cut (B : ℝ) (j : ℕ) : ℝ := (j : ℝ) * π / B

theorem cut_strict {B : ℝ} (hB : 0 < B) : StrictMono (cut B) := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hB

theorem cut_zero (B : ℝ) : cut B 0 = 0 := by simp [cut]

theorem cut_mul {B : ℝ} (hB : 0 < B) (j : ℕ) :
    B * cut B j = (j : ℝ) * π := by
  unfold cut
  rw [mul_comm, div_mul_cancel₀ _ hB.ne']

theorem cut_value {B : ℝ} (hB : 0 < B) (j : ℕ) :
    g B (cut B j) = 2 * (-1 : ℝ) ^ j - T (cut B j) := by
  unfold g
  rw [cut_mul hB]
  have hc : cos ((j : ℝ) * π) = (-1 : ℝ) ^ j := by
    simpa using Real.cos_add_nat_mul_pi 0 j
  rw [hc]

theorem cell_exists {B : ℝ} (hB : 0 < B) {j : ℕ}
    (hl : 0 ≤ cut B j) (hr : cut B (j + 1) ≤ π / 5) :
    ∃ x ∈ Ioo (cut B j) (cut B (j + 1)), g B x = 0 := by
  have hlt := cut_strict hB (Nat.lt_succ_self j)
  obtain ⟨hlp, hlt'⟩ := T_bounds ⟨hl, hlt.le.trans hr⟩
  obtain ⟨hrp, hrt'⟩ := T_bounds ⟨hl.trans hlt.le, hr⟩
  have ha := cut_value hB j
  have hb := cut_value hB (j + 1)
  rw [pow_succ] at hb
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [h] at ha hb
    have hsign : (0 : ℝ) ∈ Ioo (g B (cut B (j + 1))) (g B (cut B j)) :=
      ⟨by linarith only [hb, hrp], by linarith only [ha, hlt']⟩
    exact intermediate_value_Ioo' hlt.le (g_cont B).continuousOn hsign
  · rw [h] at ha hb
    have hsign : (0 : ℝ) ∈ Ioo (g B (cut B j)) (g B (cut B (j + 1))) :=
      ⟨by linarith only [ha, hlp], by linarith only [hb, hrt']⟩
    exact intermediate_value_Ioo hlt.le (g_cont B).continuousOn hsign

theorem phase_mem {B x : ℝ} {j : ℕ} (hB : 0 < B)
    (hx : x ∈ Icc (cut B j) (cut B (j + 1))) :
    B * x - (j : ℝ) * π ∈ Icc (0 : ℝ) π := by
  have hl := mul_le_mul_of_nonneg_left hx.1 hB.le
  have hr := mul_le_mul_of_nonneg_left hx.2 hB.le
  rw [cut_mul hB] at hl hr
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hr
  exact ⟨sub_nonneg.mpr hl, by linarith only [hr]⟩

theorem shift_abs (t : ℝ) (j : ℕ) : |cos (t - (j : ℝ) * π)| = |cos t| := by
  simp [Real.cos_sub_nat_mul_pi, abs_mul, abs_pow]

theorem cell_no_pair {B x y : ℝ} {j : ℕ} (hB : 5 ≤ B)
    (hx0 : 0 ≤ x) (hyπ : y ≤ π / 5)
    (hxj : cut B j ≤ x) (hyj : y ≤ cut B (j + 1))
    (hx : g B x = 0) (hy : g B y = 0) (hxy : x < y) : False := by
  have hb : 0 < B := by linarith only [hB]
  obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy (g_cont B).continuousOn (hx.trans hy.symm)
  have hcx := root_band ⟨hx0, hxy.le.trans hyπ⟩ hx
  have hcy := root_band ⟨hx0.trans hxy.le, hyπ⟩ hy
  rw [← shift_abs _ j] at hcx hcy
  have hphx := phase_mem hb ⟨hxj, hxy.le.trans hyj⟩
  have hphy := phase_mem hb ⟨hxj.trans hxy.le, hyj⟩
  have hphz := phase_mem hb ⟨hxj.trans hz.1.le, hz.2.le.trans hyj⟩
  have hzx := Real.antitoneOn_cos hphx hphz
    (sub_le_sub (mul_le_mul_of_nonneg_left hz.1.le hb.le) le_rfl)
  have hyz := Real.antitoneOn_cos hphz hphy
    (sub_le_sub (mul_le_mul_of_nonneg_left hz.2.le hb.le) le_rfl)
  have hcz : |cos (B * z)| ≤ 3 / 4 := by
    rw [← shift_abs _ j]
    exact abs_le.mpr ⟨(abs_le.mp hcy).1.trans hyz, hzx.trans (abs_le.mp hcx).2⟩
  exact regular hB ⟨hx0.trans hz.1.le, hz.2.le.trans hyπ⟩ hcz hdz

theorem cover {B x : ℝ} {N : ℕ} (hlo : cut B 0 ≤ x)
    (hhi : x ≤ cut B N) (hN : 0 < N) :
    ∃ i : Fin N, x ∈ Icc (cut B i.val) (cut B (i.val + 1)) := by
  induction N with
  | zero => exact False.elim (Nat.lt_irrefl _ hN)
  | succ n ih =>
    by_cases hem : cut B n ≤ x
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hem, hhi⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hem hlo)
      obtain ⟨i, hi⟩ := ih (le_of_not_ge hem) hn
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

end ExactAux

open ExactAux in
/-- Exactly N distinct zeros on the stipulated closed interval. The final conjunct
    states simplicity by a nonvanishing derivative at every listed zero. -/
theorem exact_count (N : ℕ) (hN : 0 < N) :
    ∃ z : Fin N → ℝ, Function.Injective z ∧
      (∀ x : ℝ, (x ∈ Set.Icc (0 : ℝ) (Real.pi / 5) ∧ g (5 * (N : ℝ)) x = 0) ↔
        ∃ j, z j = x) ∧
      (∀ j, deriv (g (5 * (N : ℝ))) (z j) ≠ 0) := by
  let B := 5 * (N : ℝ)
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hB : 5 ≤ B := by unfold B; linarith only [hn]
  have hb : 0 < B := by linarith only [hB]
  have htop : cut B N = π / 5 := by
    have hn' : (N : ℝ) ≠ 0 := by linarith only [hn]
    unfold cut B
    field_simp
  have hleft : ∀ i : Fin N, 0 ≤ cut B i.val := by
    intro i
    rw [← cut_zero B]
    exact (cut_strict hb).monotone (Nat.zero_le i.val)
  have hright : ∀ i : Fin N, cut B (i.val + 1) ≤ π / 5 := by
    intro i
    rw [← htop]
    exact (cut_strict hb).monotone i.isLt
  have hcell := fun i : Fin N => cell_exists hb (hleft i) (hright i)
  let z : Fin N → ℝ := fun i => Classical.choose (hcell i)
  have hspec (i : Fin N) :
      z i ∈ Ioo (cut B i.val) (cut B (i.val + 1)) ∧ g B (z i) = 0 :=
    Classical.choose_spec (hcell i)
  have hmem (i : Fin N) : z i ∈ Icc (0 : ℝ) (π / 5) :=
    ⟨(hleft i).trans (hspec i).1.1.le, (hspec i).1.2.le.trans (hright i)⟩
  have hstrict : StrictMono z := by
    intro i j hij
    exact (hspec i).1.2.trans_le
      (((cut_strict hb).monotone (show i.val + 1 ≤ j.val from hij)).trans (hspec j).1.1.le)
  refine ⟨z, hstrict.injective, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hxm, hx⟩
      obtain ⟨i, hi⟩ := cover (B := B) (x := x) (by rw [cut_zero]; exact hxm.1)
        (by rw [htop]; exact hxm.2) hN
      refine ⟨i, ?_⟩
      rcases lt_trichotomy (z i) x with h | h | h
      · exact False.elim (cell_no_pair hB (hmem i).1 hxm.2 (hspec i).1.1.le hi.2
          (hspec i).2 hx h)
      · exact h
      · exact False.elim (cell_no_pair hB hxm.1 (hmem i).2 hi.1 (hspec i).1.2.le
          hx (hspec i).2 h)
    · rintro ⟨i, rfl⟩
      exact ⟨hmem i, (hspec i).2⟩
  · intro i
    exact regular hB (hmem i) (root_band (hmem i) (hspec i).2)

end Shapiro

end

/- Shapiro/ODE.lean -/

/-!
# Constant-coefficient differential equations for finite exponential sums

We evaluate a polynomial at the actual real derivative of a complex-valued
function. Applying a second differential operator which kills all but one
exponential gives the converse to the usual annihilation criterion.
-/

noncomputable section
open scoped ContDiff
open Polynomial

namespace Shapiro

/-- Distinct roots have distinct real parts. This permits multiple roots. -/
def admissible (p : Polynomial ℂ) : Prop :=
  ∀ u v : ℂ, p.eval u = 0 → p.eval v = 0 → u.re = v.re → u = v

/-- The value of the differential operator p(D) on y at x. -/
def ode (p : Polynomial ℂ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * iteratedDeriv n y x

variable {m : ℕ}

/-- An arbitrary finite sum of complex exponentials on the real line. -/
def waveSum (a c : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ i, c i * wave (a i) x

theorem waveSum_hasDerivAt (a c : Fin m → ℂ) (x : ℝ) :
    HasDerivAt (waveSum a c) (waveSum a (fun i => c i * a i) x) x := by
  apply HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i t => c i * wave (a i) t)
    (A' := fun i => c i * a i * wave (a i) x)
  intro i _
  have h : HasDerivAt (wave (a i)) (a i * wave (a i) x) x := by
    rw [mul_comm (a i) (wave (a i) x)]
    simpa only [wave, mul_one] using
      ((hasDerivAt_id' (x : ℂ)).const_mul (a i)).cexp.comp_ofReal
  simpa only [mul_assoc] using h.const_mul (c i)

theorem waveSum_iteratedDeriv (a c : Fin m → ℂ) (n : ℕ) :
    iteratedDeriv n (waveSum a c) = waveSum a (fun i => c i * a i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    simpa only [pow_succ, mul_assoc] using
      (waveSum_hasDerivAt a (fun i => c i * a i ^ n) x).deriv

theorem waveSum_smooth (a c : Fin m → ℂ) : ContDiff ℝ ∞ (waveSum a c) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [waveSum_iteratedDeriv]
  exact fun x => (waveSum_hasDerivAt _ _ x).differentiableAt

/-- Diagonal action of arbitrary p(D) on exponential sums. -/
theorem ode_waveSum (p : Polynomial ℂ) (a c : Fin m → ℂ) :
    ode p (waveSum a c) = waveSum a (fun i => c i * p.eval (a i)) := by
  funext x
  unfold ode
  simp_rw [waveSum_iteratedDeriv]
  simp only [waveSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem ode_zero (p : Polynomial ℂ) : ode p 0 = 0 := by
  have h (n : ℕ) : iteratedDeriv n (0 : ℝ → ℂ) = 0 := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ, ih, deriv_zero]
  funext x
  simp [ode, h]

/-- A Lagrange interpolation polynomial applied to D isolates a single coefficient. -/
theorem waveSum_independent {a c : Fin m → ℂ} (ha : Function.Injective a)
    (h : waveSum a c = 0) (i : Fin m) : c i = 0 := by
  let q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (X - C (a j))
  have hi : q.eval (a i) ≠ 0 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm)
  have hj (j : Fin m) (hne : j ≠ i) : q.eval (a j) = 0 := by
    simp only [q, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero_iff.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, sub_self _⟩
  have z := congrFun (ode_waveSum q a c).symm 0
  rw [h, ode_zero] at z
  change (∑ j, c j * q.eval (a j) * wave (a j) 0) = 0 at z
  rw [Finset.sum_eq_single i] at z
  · simpa [wave, hi] using z
  · intro j _ hne
    simp [hj j hne]
  · simp

/-- Criterion for a differential equation to annihilate a sum with full support. -/
theorem ode_waveSum_iff (p : Polynomial ℂ) {a c : Fin m → ℂ}
    (ha : Function.Injective a) (hc : ∀ i, c i ≠ 0) :
    (∀ x, ode p (waveSum a c) x = 0) ↔ ∀ i, p.eval (a i) = 0 := by
  rw [ode_waveSum]
  constructor
  · intro h i
    have hz : waveSum a (fun j => c j * p.eval (a j)) = 0 := funext h
    exact (mul_eq_zero.mp (waveSum_independent ha hz i)).resolve_left (hc i)
  · intro h x
    simp [waveSum, h]

/-- The monic polynomial whose roots, with multiplicity, are the entries of a. -/
def charPoly (a : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i, (X - C (a i))

theorem charPoly_monic (a : Fin m → ℂ) : (charPoly a).Monic :=
  monic_prod_X_sub_C a Finset.univ

theorem charPoly_degree (a : Fin m → ℂ) : (charPoly a).natDegree = m := by
  simp [charPoly]

theorem charPoly_roots (a : Fin m → ℂ) :
    (charPoly a).roots = Finset.univ.val.map a := by
  unfold charPoly
  rw [roots_prod _ _ (charPoly_monic a).ne_zero]
  simp_rw [roots_X_sub_C]
  rw [Multiset.bind_singleton]

theorem charPoly_simple {a : Fin m → ℂ} (h : Function.Injective a) :
    (charPoly a).roots.Nodup := by
  rw [charPoly_roots]
  exact Multiset.Nodup.map h Finset.univ.nodup

theorem charPoly_root (a : Fin m → ℂ) (u : ℂ) :
    (charPoly a).eval u = 0 ↔ ∃ i, u = a i := by
  simp [charPoly, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem charPoly_admissible {a : Fin m → ℂ}
    (h : Function.Injective (fun i => (a i).re)) : admissible (charPoly a) := by
  intro u v hu hv huv
  obtain ⟨i, rfl⟩ := (charPoly_root _ _).mp hu
  obtain ⟨j, rfl⟩ := (charPoly_root _ _).mp hv
  exact congrArg a (h huv)

theorem charPoly_dvd {a c : Fin m → ℂ} (ha : Function.Injective a)
    (hc : ∀ i, c i ≠ 0) {p : Polynomial ℂ} (h : ∀ x, ode p (waveSum a c) x = 0) :
    charPoly a ∣ p := by
  have hr := (ode_waveSum_iff p ha hc).mp h
  exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C ha)
    (fun i => dvd_iff_isRoot.mpr (hr i))

/-- In particular, the annihilator ideal is generated by the characteristic polynomial. -/
theorem ode_iff_charPoly_dvd {a c : Fin m → ℂ} (ha : Function.Injective a)
    (hc : ∀ i, c i ≠ 0) (p : Polynomial ℂ) :
    (∀ x, ode p (waveSum a c) x = 0) ↔ charPoly a ∣ p := by
  refine ⟨charPoly_dvd ha hc, fun h => (ode_waveSum_iff p ha hc).mpr (fun i => ?_)⟩
  exact eval_eq_zero_of_dvd_of_eval_eq_zero h ((charPoly_root _ _).mpr ⟨i, rfl⟩)

/-- A full-support sum with m different real parts has minimal order exactly m. -/
theorem waveSum_minimal {a c : Fin m → ℂ}
    (ha : Function.Injective (fun i => (a i).re)) (hc : ∀ i, c i ≠ 0) :
    (charPoly a).Monic ∧ (charPoly a).natDegree = m ∧ (charPoly a).roots.Nodup ∧
      admissible (charPoly a) ∧ (∀ x, ode (charPoly a) (waveSum a c) x = 0) ∧
      ∀ p : Polynomial ℂ, p ≠ 0 → (∀ x, ode p (waveSum a c) x = 0) → m ≤ p.natDegree := by
  have hi : Function.Injective a := fun _ _ h => ha (congrArg Complex.re h)
  refine ⟨charPoly_monic a, charPoly_degree a, charPoly_simple hi, charPoly_admissible ha,
    (ode_iff_charPoly_dvd hi hc _).mpr dvd_rfl, ?_⟩
  intro p hp h
  simpa only [charPoly_degree] using natDegree_le_of_dvd (charPoly_dvd hi hc h) hp

theorem f_smooth (B : ℝ) : ContDiff ℝ ∞ (f B) :=
  waveSum_smooth (spectrum B) Shapiro.coeff

private theorem spectrum_inj_ode (B : ℝ) : Function.Injective (spectrum B) :=
  fun _ _ h => spectrum_re_injective B (congrArg Complex.re h)

/-- The minimal polynomial divides every annihilator of the five-term sum. -/
theorem f_charPoly_dvd (B : ℝ) (p : Polynomial ℂ) (h : ∀ x, ode p (f B) x = 0) :
    charPoly (spectrum B) ∣ p :=
  charPoly_dvd (spectrum_inj_ode B) coeff_ne_zero h

theorem ode_minimal (B : ℝ) (p : Polynomial ℂ) (hp : p ≠ 0)
    (h : ∀ x, ode p (f B) x = 0) : 5 ≤ p.natDegree := by
  simpa only [charPoly_degree] using natDegree_le_of_dvd (f_charPoly_dvd B p h) hp

/-- To raise the order to k, add the real roots 3, 4, ..., k − 3. -/
def extendedSpectrum (B : ℝ) (k : ℕ) (i : Fin k) : ℂ :=
  if h : i.val < 5 then spectrum B ⟨i.val, h⟩ else (i.val : ℂ) - 2

theorem extendedSpectrum_re_injective (B : ℝ) (k : ℕ) :
    Function.Injective (fun i => (extendedSpectrum B k i).re) := by
  have hlo (j : Fin 5) : (spectrum B j).re ≤ 2 := by
    rw [spectrum_re]
    fin_cases j <;> norm_num
  have hhi (i : Fin k) (hi : ¬i.val < 5) : 2 < ((i.val : ℂ) - 2).re := by
    have : (5 : ℝ) ≤ i.val := by exact_mod_cast Nat.le_of_not_lt hi
    simp only [Complex.sub_re, Complex.natCast_re, Complex.re_ofNat]
    linarith
  intro i j hij
  change (extendedSpectrum B k i).re = (extendedSpectrum B k j).re at hij
  unfold extendedSpectrum at hij
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · rw [dif_pos hi, dif_pos hj] at hij
    exact Fin.ext (congrArg (fun t : Fin 5 => t.val) (spectrum_re_injective B hij))
  · rw [dif_pos hi, dif_neg hj] at hij
    exact ((lt_of_le_of_lt (hlo ⟨i.val, hi⟩) (hhi j hj)).ne hij).elim
  · rw [dif_neg hi, dif_pos hj] at hij
    exact ((lt_of_le_of_lt (hlo ⟨j.val, hj⟩) (hhi i hi)).ne hij.symm).elim
  · rw [dif_neg hi, dif_neg hj] at hij
    simp only [Complex.sub_re, Complex.natCast_re, sub_left_inj] at hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)

/-- All k characteristic roots of the displayed equation are simple. -/
theorem ode_witness_simple (B : ℝ) (k : ℕ) (hk : 5 ≤ k) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = k ∧ p.roots.Nodup ∧ admissible p ∧
      ∀ x, ode p (f B) x = 0 := by
  have hi : Function.Injective (extendedSpectrum B k) :=
    fun _ _ h => extendedSpectrum_re_injective B k (congrArg Complex.re h)
  refine ⟨charPoly (extendedSpectrum B k), charPoly_monic _, charPoly_degree _,
    charPoly_simple hi, charPoly_admissible (extendedSpectrum_re_injective B k), ?_⟩
  apply (ode_waveSum_iff _ (spectrum_inj_ode B) coeff_ne_zero).mpr
  intro i
  apply (charPoly_root _ _).mpr
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩
  simp [extendedSpectrum, i.isLt]

/-- A monic, admissible k-th order equation with the given nonzero solution. -/
theorem ode_witness (B : ℝ) (k : ℕ) (hk : 5 ≤ k) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = k ∧ admissible p ∧
      ∀ x, ode p (f B) x = 0 := by
  obtain ⟨p, hm, hd, _, ha, h⟩ := ode_witness_simple B k hk
  exact ⟨p, hm, hd, ha, h⟩

end Shapiro

end

/- Shapiro/Main.lean -/

/-!
# Theorem 1.1 and the negation of the uniform bound

In this file there are no arithmetic hypotheses and no results about asymptotic
estimates. The contradiction already occurs on one fixed compact interval.
-/

noncomputable section
open scoped ContDiff
namespace Shapiro

def segment : Set ℝ := Set.Icc 0 (Real.pi / 5)

def zerosOn (y : ℝ → ℂ) (J : Set ℝ) : Set ℝ := {x ∈ J | y x = 0}

theorem exact_simple_zeros (N : ℕ) (hN : 0 < N) :
    (zerosOn (f (5 * (N : ℝ))) segment).Finite ∧
    (zerosOn (f (5 * (N : ℝ))) segment).ncard = N ∧
    ∀ x ∈ zerosOn (f (5 * (N : ℝ))) segment, deriv (f (5 * (N : ℝ))) x ≠ 0 := by
  obtain ⟨z, hi, hz, hd⟩ := exact_count N hN
  have hset : zerosOn (f (5 * (N : ℝ))) segment = Set.range z := by
    ext x
    change (x ∈ Set.Icc _ _ ∧ f _ x = 0) ↔ ∃ j, z j = x
    rw [zero_iff]
    exact hz x
  refine ⟨hset ▸ ?_, ?_, ?_⟩
  · exact Set.finite_range z
  · rw [hset, Set.ncard_range_of_injective hi]
    simp
  · intro x hx
    have hg := (zero_iff _ _).mp hx.2
    apply (simple_iff _ _ hg).mpr
    rw [hset] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hd i

/-- With the five real parts and all coefficients fixed, the constructed
function has minimal order five, and has exactly N simple zeros on segment. -/
theorem five_term_counterexample (N : ℕ) (hN : 0 < N) :
    let B := 5 * (N : ℝ)
    f B 0 ≠ 0 ∧ ContDiff ℝ ∞ (f B) ∧
    (∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = 5 ∧ p.roots.Nodup ∧
      admissible p ∧ ∀ x, ode p (f B) x = 0) ∧
    (∀ p : Polynomial ℂ, p ≠ 0 → (∀ x, ode p (f B) x = 0) → 5 ≤ p.natDegree) ∧
    (zerosOn (f B) segment).Finite ∧ (zerosOn (f B) segment).ncard = N ∧
    ∀ x ∈ zerosOn (f B) segment, deriv (f B) x ≠ 0 := by
  exact ⟨f_ne_zero _, f_smooth _, ode_witness_simple _ 5 le_rfl,
    ode_minimal _, exact_simple_zeros N hN⟩

/-- An order-only bound for all admissible equations, with complex coefficients
and complex-valued solutions of class C^k. Finiteness is included explicitly
because Set.ncard would take the value 0 for an infinite set. -/
def UniformBound (k : ℕ) : Prop :=
  ∃ M : ℕ, ∀ p : Polynomial ℂ, p.Monic → p.natDegree = k → admissible p →
    ∀ y : ℝ → ℂ, ContDiff ℝ k y → y ≠ 0 → (∀ x, ode p y x = 0) →
      {x : ℝ | y x = 0}.Finite ∧ {x : ℝ | y x = 0}.ncard ≤ M

theorem no_uniform_bound (k : ℕ) (hk : 5 ≤ k) : ¬ UniformBound k := by
  rintro ⟨M, hM⟩
  let B := 5 * ((M + 1 : ℕ) : ℝ)
  obtain ⟨p, hm, hdeg, _, ha, he⟩ := ode_witness_simple B k hk
  have hn : f B ≠ 0 := fun h => f_ne_zero B (congrFun h 0)
  obtain ⟨hfin, hle⟩ := hM p hm hdeg ha (f B) (contDiff_infty.mp (f_smooth B) k) hn he
  have hsub : zerosOn (f B) segment ⊆ {x : ℝ | f B x = 0} := fun _ hx => hx.2
  have hcard : (zerosOn (f B) segment).ncard = M + 1 :=
    (exact_simple_zeros (M + 1) (Nat.succ_pos _)).2.1
  have hh := (Set.ncard_le_ncard hsub hfin).trans hle
  rw [hcard] at hh
  exact Nat.not_succ_le_self M hh

theorem shapiro_conjecture_false : ¬ (∀ k : ℕ, 0 < k → UniformBound k) :=
  fun h => no_uniform_bound 5 le_rfl (h 5 (by decide))

end Shapiro

end

/- Shapiro/Statement.lean -/

/-!
# A fully expanded statement of the counterexample

This file makes both the formula of the exponential sum and the quantifiers of
the failed uniform bound visible without having to unfold a custom definition.
-/

noncomputable section
open scoped ContDiff

namespace Shapiro

theorem formula (B x : ℝ) :
    f B x =
      Complex.exp (2 * Complex.I * B * x) +
      Complex.exp ((-1 - Complex.I * B) * x) +
      (1/2 : ℂ) * Complex.exp ((1 - Complex.I * B) * x) -
      Complex.exp (-2 * (x : ℂ)) - (1/4 : ℂ) * Complex.exp (2 * (x : ℂ)) := by
  norm_num [f, coeff, spectrum, wave, Fin.sum_univ_succ]
  ring

/-- Avoids even the use of a cardinality function on infinite sets.
All the exhibited zeros lie on a single fixed segment, are simple and are
the only zeros on that segment. The polynomial has simple roots. -/
theorem explicit_counterexample (k N : ℕ) (hk : 5 ≤ k) (hN : 0 < N) :
    ∃ (p : Polynomial ℂ) (y : ℝ → ℂ) (z : Fin N → ℝ),
      p.Monic ∧ p.natDegree = k ∧ p.roots.Nodup ∧
      (∀ a b : ℂ, p.eval a = 0 → p.eval b = 0 → a.re = b.re → a = b) ∧
      ContDiff ℝ ∞ y ∧ y 0 ≠ 0 ∧
      (∀ x : ℝ, (∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * iteratedDeriv j y x) = 0) ∧
      Function.Injective z ∧
      (∀ x : ℝ, (0 ≤ x ∧ x ≤ Real.pi / 5 ∧ y x = 0) ↔ ∃ i, z i = x) ∧
      (∀ i, deriv y (z i) ≠ 0) := by
  let B := 5 * (N : ℝ)
  obtain ⟨p, hm, hd, hs, ha, he⟩ := ode_witness_simple B k hk
  obtain ⟨z, hi, hz, hdz⟩ := exact_count N hN
  refine ⟨p, f B, z, hm, hd, hs, ha, f_smooth B, f_ne_zero B, he, hi, ?_, ?_⟩
  · intro x
    rw [zero_iff, ← and_assoc]
    exact hz x
  · intro i
    have hg : g B (z i) = 0 := ((hz _).mpr ⟨i, rfl⟩).2
    exact (simple_iff _ _ hg).mpr (hdz i)

end Shapiro

end

/- Shapiro/Oscillation.lean -/

/-! # Arbitrarily many zeros for a continuous envelope near the origin -/

noncomputable section
namespace Shapiro

open Set Real Filter Topology ExactAux

/-- A continuous real envelope R with |R(0)| < 2 admits arbitrarily many
    intersections with the cosine of a suitable positive integer frequency.
    Each intersection is chosen in a different open half-period. -/
theorem oscillation (R : ℝ → ℝ) (hR : Continuous R) (h0 : |R 0| < 2) (N : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∃ z : Fin N → ℝ, Function.Injective z ∧
      ∀ i, z i ∈ Set.Icc (0 : ℝ) (Real.pi / 5) ∧
        2 * Real.cos ((B : ℝ) * z i) - R (z i) = 0 := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |R x| < 2 :=
    hR.abs.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨B, hb⟩ := exists_nat_gt (max (5 * (N : ℝ)) ((N : ℝ) * π / δ))
  obtain ⟨hB₁, hB₂⟩ := max_lt_iff.mp hb
  have hB : (0 : ℝ) < B := lt_of_le_of_lt (by positivity) hB₁
  have hcutδ : cut B N < δ := by
    apply (div_lt_iff₀ hB).mpr
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hB₂
  have htop : cut B N ≤ π / 5 := by
    apply (div_le_iff₀ hB).mpr
    linarith only [mul_lt_mul_of_pos_right hB₁ Real.pi_pos]
  have lower (j : ℕ) : 0 ≤ cut B j := by
    rw [← cut_zero (B : ℝ)]
    exact (cut_strict hB).monotone (Nat.zero_le _)
  have bounds (j : ℕ) (hj : j ≤ N) : -2 < R (cut B j) ∧ R (cut B j) < 2 := by
    apply abs_lt.mp
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lower j)]
    exact ((cut_strict hB).monotone hj).trans_lt hcutδ
  let F := fun x : ℝ => 2 * cos ((B : ℝ) * x) - R x
  have hc : Continuous F := by unfold F; fun_prop
  have hv (j : ℕ) : F (cut B j) = 2 * (-1 : ℝ) ^ j - R (cut B j) := by
    unfold F
    rw [cut_mul hB]
    have he : cos ((j : ℝ) * π) = (-1 : ℝ) ^ j := by
      simpa using Real.cos_add_nat_mul_pi 0 j
    rw [he]
  have cell (i : Fin N) :
      ∃ x ∈ Ioo (cut B i.val) (cut B (i.val + 1)), F x = 0 := by
    have hlt := cut_strict hB (Nat.lt_succ_self i.val)
    obtain ⟨hl, hl'⟩ := bounds i.val i.isLt.le
    obtain ⟨hu, hu'⟩ := bounds (i.val + 1) i.isLt
    have ha := hv i.val
    have hb' := hv (i.val + 1)
    rw [pow_succ] at hb'
    rcases neg_one_pow_eq_or ℝ i.val with h | h
    · rw [h] at ha hb'
      have hs : (0 : ℝ) ∈ Ioo (F (cut B (i.val + 1))) (F (cut B i.val)) :=
        ⟨by linarith only [hb', hu], by linarith only [ha, hl']⟩
      exact intermediate_value_Ioo' hlt.le hc.continuousOn hs
    · rw [h] at ha hb'
      have hs : (0 : ℝ) ∈ Ioo (F (cut B i.val)) (F (cut B (i.val + 1))) :=
        ⟨by linarith only [ha, hl], by linarith only [hb', hu']⟩
      exact intermediate_value_Ioo hlt.le hc.continuousOn hs
  let z : Fin N → ℝ := fun i => Classical.choose (cell i)
  have spec (i : Fin N) :
      z i ∈ Ioo (cut B i.val) (cut B (i.val + 1)) ∧ F (z i) = 0 :=
    Classical.choose_spec (cell i)
  have hs : StrictMono z := by
    intro i j hij
    exact (spec i).1.2.trans_le
      (((cut_strict hB).monotone (show i.val + 1 ≤ j.val from hij)).trans (spec j).1.1.le)
  refine ⟨B, Nat.cast_pos.mp hB, z, hs.injective, ?_⟩
  intro i
  exact ⟨⟨(lower i.val).trans (spec i).1.1.le,
    (spec i).1.2.le.trans (((cut_strict hB).monotone i.isLt).trans htop)⟩, (spec i).2⟩

end Shapiro

end

/- Shapiro/Terms.lean -/

/-!
# Constructing exactly s active terms

A tone (r,m,c) contributes c exp((r + i m B)x). We build the cases 5,6,7
and then add three new real parts at a time. The initial cases use the same
cancellations as the paper. For the induction step we separate successive
blocks so that no new coefficient can cancel an earlier one.
-/

noncomputable section
namespace Shapiro

structure Tone where
  r : ℤ
  m : ℤ
  c : ℚ

def Tone.freq (t : Tone) (B : ℝ) : ℂ := t.r + Complex.I * t.m * B

theorem Tone.real_freq (t : Tone) (B : ℝ) : (t.freq B).re = t.r := by
  simp [Tone.freq, Complex.mul_re, Complex.mul_im]

variable {n : ℕ}

def synth (v : Fin n → Tone) (B : ℝ) : ℝ → ℂ :=
  waveSum (fun i => (v i).freq B) (fun i => ((v i).c : ℂ))

namespace Blocks

def add (t : Tone) (v : Fin n → Tone) : Fin (n+1) → Tone := Fin.cons t v

theorem synth_add (t : Tone) (v : Fin n → Tone) (B x : ℝ) :
    synth (add t v) B x = t.c * wave (t.freq B) x + synth v B x := by
  unfold synth waveSum
  rw [Fin.sum_univ_succ]
  simp [add]

def Fits (v : Fin n → Tone) (M : ℤ) : Prop :=
  Function.Injective (fun i => (v i).r) ∧ (∀ i, (v i).c ≠ 0) ∧ (∀ i, (v i).r < M)

theorem fits_add {v : Fin n → Tone} {m a : ℤ} {c : ℚ}
    (hv : Fits v a) (hc : c ≠ 0) : Fits (add ⟨a,m,c⟩ v) (a+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp [add] at hij
      exact ((hv.2.2 _).ne hij.symm).elim
    · simp [add] at hij
      exact ((hv.2.2 _).ne hij).elim
    · simp [add] at hij
      exact congrArg Fin.succ (hv.1 hij)
  · intro i
    cases i using Fin.cases
    · simpa [add] using hc
    · simpa [add] using hv.2.1 _
  · intro i
    cases i using Fin.cases
    · simp [add]
    · simp only [add, Fin.cons_succ]
      exact lt_trans (hv.2.2 _) (by omega)

def Identity (v : Fin n → Tone) (R : ℝ → ℝ) : Prop :=
  ∀ B x : ℝ, synth v B x = ((2 * Real.cos (B * x) - R x : ℝ) : ℂ) * multiplier B x

def E (a : ℤ) (x : ℝ) : ℝ := Real.exp (a * x)

theorem Esub (a : ℤ) (x : ℝ) : E (a-1) x = E a x * Real.exp (-x) := by
  unfold E
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

theorem Eadd (a : ℤ) (x : ℝ) : E (a+1) x = E a x * Real.exp x := by
  unfold E
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

def perturb (R : ℝ → ℝ) (a : ℤ) (c : ℚ) (x : ℝ) : ℝ := R x + c * E a x

inductive Built : (ℝ → ℝ) → Prop
  | base : Built T
  | step {R : ℝ → ℝ} (h : Built R) (a : ℤ) (ha : 0 ≤ a) (c : ℚ) :
      Built (perturb R a c)

def Ready (n : ℕ) : Prop :=
  ∃ (v : Fin n → Tone) (M : ℤ) (R : ℝ → ℝ),
    Fits v M ∧ Continuous R ∧ |R 0| < 2 ∧ Identity v R ∧ 0 ≤ M ∧ Built R

theorem continuous_perturb {R : ℝ → ℝ} (h : Continuous R) (a : ℤ) (c : ℚ) :
    Continuous (perturb R a c) := by unfold perturb E; fun_prop

theorem wave_zero (a : ℤ) (c : ℚ) (B x : ℝ) :
    wave (Tone.freq ⟨a,0,c⟩ B) x = (E a x : ℂ) := by
  simp [wave, Tone.freq, E]

theorem wave_one (a : ℤ) (c : ℚ) (B x : ℝ) :
    wave (Tone.freq ⟨a,1,c⟩ B) x = (E a x : ℂ) * phase B x := by
  unfold wave Tone.freq E phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem correction (a : ℤ) (c : ℚ) (B x : ℝ) :
    (((c : ℝ) * E a x : ℝ) : ℂ) * multiplier B x =
      (c : ℂ) * (E a x * phase B x) + c * (E (a-1) x : ℂ) +
        ((c : ℂ) / 2) * (E (a+1) x : ℂ) := by
  rw [Esub, Eadd]
  unfold multiplier T
  push_cast
  ring

def block (v : Fin n → Tone) (a : ℤ) (c : ℚ) : Fin (n+3) → Tone :=
  add ⟨a+1,0,-c/2⟩ (add ⟨a,1,-c⟩ (add ⟨a-1,0,-c⟩ v))

theorem block_identity {v : Fin n → Tone} {R : ℝ → ℝ} (hv : Identity v R)
    (a : ℤ) (c : ℚ) : Identity (block v a c) (perturb R a c) := by
  intro B x
  unfold block perturb
  rw [synth_add, synth_add, synth_add, hv, wave_zero, wave_one, wave_zero,
    ← sub_sub]
  conv_rhs => rw [Complex.ofReal_sub, sub_mul, correction]
  norm_num
  ring

theorem ready_step (hn : Ready n) : Ready (n+3) := by
  obtain ⟨v, M, R, hv, hr, h, he, hm, ht⟩ := hn
  let c : ℚ := if R 0 < 0 then 1/8 else -1/8
  have hne : c ≠ 0 := by unfold c; split <;> norm_num
  refine ⟨block v (M+1) c, M+3, perturb R (M+1) c, ?_, continuous_perturb hr _ _, ?_,
    block_identity he _ _, by omega, ht.step _ (by omega) _⟩
  · have h1 : Fits v (M+1-1) := by simpa using hv
    have h2 := fits_add (m := 0) h1 (neg_ne_zero.mpr hne)
    have h3 : Fits (add ⟨M+1-1,0,-c⟩ v) (M+1) := by simpa using h2
    have h4 := fits_add (m := 1) h3 (neg_ne_zero.mpr hne)
    have h5 := fits_add (m := 0) (c := -c/2) h4
      (div_ne_zero (neg_ne_zero.mpr hne) (by norm_num))
    rw [show M + 1 + 1 + 1 = M + 3 by omega] at h5
    exact h5
  · rw [abs_lt] at h ⊢
    simp only [perturb, E, mul_zero, Real.exp_zero, mul_one]
    unfold c
    split <;> push_cast <;> constructor <;> linarith

end Blocks
end Shapiro

end

/- Shapiro/Seeds.lean -/

/-! # The initial configurations for five, six and seven terms -/

noncomputable section
namespace Shapiro.Blocks

def low : Fin 4 → Tone :=
  ![⟨0,2,1⟩, ⟨-1,-1,1⟩, ⟨1,-1,1/2⟩, ⟨-2,0,-1⟩]

theorem fits_low : Fits low 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [low] at h)
  · intro i
    fin_cases i <;> norm_num [low]
  · intro i
    fin_cases i <;> norm_num [low]

theorem low_identity (B x : ℝ) :
    synth low B x = f B x + 1/4 * (E 2 x : ℂ) := by
  have ee : (E 2 x : ℂ) = wave 2 x := by simp [E, wave]
  rw [ee]
  norm_num [synth, waveSum, f, coeff, spectrum, low, Tone.freq, Fin.sum_univ_succ,
    mul_neg, sub_eq_add_neg]
  ring_nf

theorem ready5 : Ready 5 := by
  refine ⟨add ⟨2,0,-1/4⟩ low, 3, T, fits_add fits_low (by norm_num), continuous_T,
    by norm_num [T], ?_, by decide, .base⟩
  intro B x
  rw [synth_add, wave_zero, low_identity, factor]
  unfold g
  norm_num

theorem corrected (B x : ℝ) (q : ℚ) :
    ((2 * Real.cos (B*x) - perturb T 3 q x : ℝ) : ℂ) * multiplier B x =
      f B x - (q * ((E 3 x : ℂ) * phase B x) + q * (E 2 x : ℂ) +
      q / 2 * (E 4 x : ℂ)) := by
  unfold perturb
  rw [← sub_sub, Complex.ofReal_sub, sub_mul, correction, factor]
  rfl

theorem ready6 : Ready 6 := by
  have h : Fits low 3 :=
    ⟨fits_low.1, fits_low.2.1, fun i => (fits_low.2.2 i).trans (by decide)⟩
  refine ⟨add ⟨4,0,1/8⟩ (add ⟨3,1,1/4⟩ low), 5, perturb T 3 (-1/4),
    fits_add (fits_add h (by norm_num)) (by norm_num), continuous_perturb continuous_T _ _,
    by norm_num [perturb, T, E], ?_, by decide, .step .base _ (by decide) _⟩
  intro B x
  rw [synth_add, synth_add, wave_zero, wave_one, low_identity, corrected]
  norm_num
  ring

theorem ready7 : Ready 7 := by
  refine ⟨add ⟨4,0,-1/16⟩ (add ⟨3,1,-1/8⟩ (add ⟨2,0,-3/8⟩ low)), 5,
    perturb T 3 (1/8), fits_add (fits_add (fits_add fits_low (by norm_num)) (by norm_num))
      (by norm_num), continuous_perturb continuous_T _ _,
    by norm_num [perturb, T, E], ?_, by decide, .step .base _ (by decide) _⟩
  intro B x
  rw [synth_add, synth_add, synth_add, wave_zero, wave_one, wave_zero,
    low_identity, corrected]
  norm_num
  ring

theorem ready (n : ℕ) (hn : 5 ≤ n) : Ready n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h8 : 8 ≤ n
    · have ht := ready_step (ih (n-3) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)] at ht
    · have h : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases h with h | h | h <;> subst n
      · exact ready5
      · exact ready6
      · exact ready7

end Shapiro.Blocks

end

/- Shapiro/Many.lean -/

/-!
# Proposition 2.1 with minimality

The vector of tones, including rational coefficients and integral real parts,
is chosen before the requested number of zeros. Each frequency is of the form
r + i m B with r,m in ℤ and B in ℕ.
-/

noncomputable section
open scoped ContDiff
namespace Shapiro

theorem gaussian_frequency (t : Tone) (B : ℕ) :
    ∃ r m : ℤ, t.freq B = (r : ℂ) + Complex.I * (m : ℂ) := by
  refine ⟨t.r, t.m * B, ?_⟩
  unfold Tone.freq
  push_cast
  ring

theorem exactly_s_terms (s : ℕ) (hs : 5 ≤ s) :
    ∃ v : Fin s → Tone, Function.Injective (fun i => (v i).r) ∧
      (∀ i, (v i).c ≠ 0) ∧
      ∀ N : ℕ, ∃ B : ℕ, 0 < B ∧
        (∀ i, ∃ r m : ℤ, (v i).freq B = (r : ℂ) + Complex.I * (m : ℂ)) ∧
        Function.Injective (fun i => ((v i).freq B).re) ∧
        synth v B 0 ≠ 0 ∧ ContDiff ℝ ∞ (synth v B) ∧
        (∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = s ∧ p.roots.Nodup ∧
          admissible p ∧ ∀ x, ode p (synth v B) x = 0) ∧
        (∀ p : Polynomial ℂ, p ≠ 0 → (∀ x, ode p (synth v B) x = 0) → s ≤ p.natDegree) ∧
        ∃ z : Fin N → ℝ, Function.Injective z ∧ ∀ i, z i ∈ zerosOn (synth v B) segment := by
  obtain ⟨v, _, R, hv, hR, h0, hid, _, _⟩ := Blocks.ready s hs
  refine ⟨v, hv.1, hv.2.1, ?_⟩
  intro N
  obtain ⟨B, hB, z, hzi, hz⟩ := oscillation R hR h0 N
  have hi : Function.Injective (fun i => ((v i).freq B).re) := by
    intro i j e
    apply hv.1
    simp only [Tone.real_freq] at e
    exact_mod_cast e
  have hcoef : ∀ i, ((v i).c : ℂ) ≠ 0 := by
    intro i
    exact_mod_cast hv.2.1 i
  obtain ⟨hm, hd, hsimple, ha, he, hmin⟩ := waveSum_minimal hi hcoef
  refine ⟨B, hB, fun i => gaussian_frequency _ _, hi, ?_, waveSum_smooth _ _,
    ⟨_, hm, hd, hsimple, ha, he⟩, hmin, z, hzi, ?_⟩
  · rw [hid]
    apply mul_ne_zero _ (multiplier_ne_zero _ _)
    rw [Ne, Complex.ofReal_eq_zero, mul_zero, Real.cos_zero, mul_one]
    exact (sub_pos.mpr (abs_lt.mp h0).2).ne'
  · intro i
    refine ⟨(hz i).1, ?_⟩
    rw [hid, (hz i).2, Complex.ofReal_zero, zero_mul]

end Shapiro

end

/- Shapiro/Window.lean -/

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

end

/- Shapiro/Interval.lean -/

/-!
# Counting distinct zeros on every real interval

We measure positions in units of one period. At a root the distance to the
nearest peak is at most one eighth of a period. Each peak has at most two
roots and each peak interior to the window has two. We count integer peak
indices in the enlarged and contracted intervals, including the boundary
uncertainty in both estimates.
-/

noncomputable section

namespace Shapiro
open Real Set

namespace Peaks

/-- Number of periods per unit length. -/
def ν (B : ℝ) := B / (2 * π)

/-- Index of the nearest cosine maximum. -/
def idx (B x : ℝ) : ℤ := round (ν B * x)

theorem ν_pos {B : ℝ} (hB : 0 < B) : 0 < ν B := by
  unfold ν
  positivity

theorem T_lower (x : ℝ) : √2 ≤ T x := by
  have ht := one_lt_T x
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith, by rw [T_square]; exact le_add_of_nonneg_right (sq_nonneg _)⟩

private theorem phase_eq (B x : ℝ) (m : ℤ) :
    (ν B * x - m) * (2 * π) = B * x - m * (2 * π) := by
  unfold ν
  have hp := pi_pos
  field_simp

private theorem phase_cos (B x : ℝ) (m : ℤ) :
    cos ((ν B * x - m) * (2 * π)) = cos (B * x) := by
  rw [phase_eq, cos_sub_int_mul_two_pi]

/-- At a root, the nearest cosine maximum is at most 1/8 of a period away. -/
theorem close {B x : ℝ} (hx : g B x = 0) :
    |ν B * x - idx B x| ≤ 1/8 := by
  let r := ν B * x - idx B x
  have hr : |r| ≤ 1/2 := abs_sub_round (ν B * x)
  have hp := pi_pos
  have hb : |r| * (2 * π) ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right hr hp.le]
  by_contra! h
  have hd : 1/8 < |r| := h
  have ha : π / 4 < |r| * (2 * π) := by
    nlinarith [mul_lt_mul_of_pos_right hd hp]
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hb ha
  have he : |r| * (2 * π) = |r * (2 * π)| := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  rw [he, Real.cos_abs, Real.cos_pi_div_four] at hcos
  change cos ((ν B * x - idx B x) * (2 * π)) < √2 / 2 at hcos
  rw [phase_cos] at hcos
  unfold g at hx
  linarith [T_lower x]

private theorem phase_mem {B x : ℝ} {m : ℤ}
    (hx : g B x = 0) (hm : idx B x = m) :
    B * x - m * (2 * π) ∈ Icc (-(π/2)) (π/2) := by
  have h := close hx
  rw [hm, abs_le] at h
  rw [← phase_eq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h.1 pi_pos.le, pi_pos]
  · nlinarith [mul_le_mul_of_nonneg_right h.2 pi_pos.le, pi_pos]

private theorem T_convex {x z a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1) :
    T (a * x + b * z) ≤ a * T x + b * T z := by
  have h₁ := convexOn_exp.2 (mem_univ x) (mem_univ z) ha.le hb.le hs
  have h₂ := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-z)) ha.le hb.le hs
  simp only [smul_eq_mul] at h₁ h₂
  rw [show a * -x + b * -z = -(a * x + b * z) by ring] at h₂
  unfold T
  linarith

set_option maxHeartbeats 800000 in
private theorem no_three_aux {B x y z : ℝ} {m : ℤ} (hB : 0 < B)
    (hx : g B x = 0 ∧ idx B x = m) (hy : g B y = 0 ∧ idx B y = m)
    (hz : g B z = 0 ∧ idx B z = m) (hxy : x < y) (hyz : y < z) : False := by
  have hxz := hxy.trans hyz
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 < a := div_pos (sub_pos.mpr hyz) (sub_pos.mpr hxz)
  have hb : 0 < b := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hxz)
  have hz' := sub_pos.mpr hxz
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have he : a*x+b*z = y := by unfold a b; field_simp; ring
  have hne : B*x-m*(2*π) ≠ B*z-m*(2*π) :=
    by linarith [mul_lt_mul_of_pos_left hxz hB]
  have hc := strictConcaveOn_cos_Icc.2 (phase_mem hx.1 hx.2) (phase_mem hz.1 hz.2)
    hne ha hb hs
  simp only [smul_eq_mul] at hc
  have hw : a * (B*x-m*(2*π)) + b * (B*z-m*(2*π)) = B*y-m*(2*π) := by
    linear_combination B * he - (m * (2 * π)) * hs
  rw [hw, cos_sub_int_mul_two_pi, cos_sub_int_mul_two_pi, cos_sub_int_mul_two_pi] at hc
  have ht := T_convex (x := x) (z := z) ha hb hs
  rw [he] at ht
  have hx' := hx.1
  have hy' := hy.1
  have hz'' := hz.1
  unfold g at hx' hy' hz''
  linarith only [hc, ht, congrArg (fun t => a * t) hx',
    congrArg (fun t => b * t) hz'', hy']

/-- No three distinct roots have the same nearest peak. -/
theorem local_upper {B : ℝ} (hB : 0 < B) {s : Finset ℝ} {m : ℤ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ idx B x = m) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp h
  have ha := hs x hx
  have hb := hs y hy
  have hc := hs z hz
  rcases lt_or_gt_of_ne xy with hxy | hyx
  · rcases lt_or_gt_of_ne yz with hyz | hzy
    · exact no_three_aux hB ha hb hc hxy hyz
    rcases lt_or_gt_of_ne xz with hxz | hzx
    · exact no_three_aux hB ha hc hb hxz hzy
    · exact no_three_aux hB hc ha hb hzx hxy
  · rcases lt_or_gt_of_ne xz with hxz | hzx
    · exact no_three_aux hB hb ha hc hyx hxz
    rcases lt_or_gt_of_ne yz with hyz | hzy
    · exact no_three_aux hB hb hc ha hyz hzx
    · exact no_three_aux hB hc hb ha hzy hyx

private theorem at_band_end {B x : ℝ} (m : ℤ)
    (he : |ν B * x - m| = 1/8) : g B x ≤ 0 := by
  have hc := phase_cos B x m
  rw [← Real.cos_abs, abs_mul, he, abs_of_pos (show 0 < 2 * π by positivity),
    show (1 : ℝ)/8 * (2 * π) = π/4 by ring, cos_pi_div_four] at hc
  unfold g
  linarith [T_lower x]

private theorem idx_of_band {B x : ℝ} {m : ℤ}
    (h₁ : (m : ℝ) - 1/8 ≤ ν B * x) (h₂ : ν B * x ≤ m + 1/8) :
    idx B x = m := by
  unfold idx
  rw [← sub_eq_zero, ← round_sub_intCast, round_eq_zero_iff]
  exact ⟨by linarith, by linarith⟩

/-- Each interior peak contributes two distinct roots of its own. -/
theorem local_lower {B : ℝ} (hB : 0 < B) {m : ℤ} (ht : T (m / ν B) < 2) :
    ∃ x y : ℝ, x < y ∧ g B x = 0 ∧ g B y = 0 ∧ idx B x = m ∧ idx B y = m := by
  let l := (m - 1/8) / ν B
  let c := (m : ℝ) / ν B
  let r := (m + 1/8) / ν B
  have hν := ν_pos hB
  have hl : ν B * l = m - 1/8 := mul_div_cancel₀ _ hν.ne'
  have hc : ν B * c = m := mul_div_cancel₀ _ hν.ne'
  have hr : ν B * r = m + 1/8 := mul_div_cancel₀ _ hν.ne'
  have hlc : l ≤ c := (mul_le_mul_iff_right₀ hν).mp (by linarith)
  have hcr : c ≤ r := (mul_le_mul_iff_right₀ hν).mp (by linarith)
  have hgl : g B l ≤ 0 := at_band_end m (by rw [hl, abs_of_neg (by linarith)]; ring)
  have hgr : g B r ≤ 0 := at_band_end m (by rw [hr, abs_of_pos (by linarith)]; ring)
  have hgc : 0 < g B c := by
    unfold g
    rw [← phase_cos B c m, hc, sub_self, zero_mul, cos_zero]
    change T c < 2 at ht
    linarith
  obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc hlc (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Icc (g B l) (g B c) from ⟨hgl,hgc.le⟩)
  obtain ⟨y,hy,hgy⟩ := intermediate_value_Icc' hcr (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Icc (g B r) (g B c) from ⟨hgr,hgc.le⟩)
  have hxc : x < c := lt_of_le_of_ne hx.2 (fun h => by rw [h] at hgx; exact hgc.ne' hgx)
  refine ⟨x, y, hxc.trans_le hy.1, hgx, hgy, ?_, ?_⟩
  · apply idx_of_band
    · rw [← hl]
      exact mul_le_mul_of_nonneg_left hx.1 hν.le
    · rw [← hr]
      exact mul_le_mul_of_nonneg_left (hx.2.trans hcr) hν.le
  · apply idx_of_band
    · rw [← hl]
      exact mul_le_mul_of_nonneg_left (hlc.trans hy.1) hν.le
    · rw [← hr]
      exact mul_le_mul_of_nonneg_left hy.2 hν.le

/-- Integer peak indices in the interval dilated by one eighth at each end. -/
def outer (a b : ℝ) := Finset.Icc ⌈a - 1/8⌉ ⌊b + 1/8⌋

/-- Integer peak indices strictly inside the contracted interval. -/
def inner (a b : ℝ) := Finset.Ioo ⌊a + 1/8⌋ ⌈b - 1/8⌉

theorem card_outer {a b : ℝ} (hab : a ≤ b) :
    ((outer a b).card : ℝ) ≤ (b - a) + 5/4 := by
  rw [outer, Int.card_Icc]
  by_cases hz : 0 ≤ ⌊b + 1/8⌋ + 1 - ⌈a - 1/8⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    push_cast
    linarith [Int.floor_le (b + 1/8), Int.le_ceil (a - 1/8)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hz), Nat.cast_zero]
    linarith

private theorem card_inner (a b : ℝ) :
    (b - a) - 5/4 ≤ ((inner a b).card : ℝ) := by
  rw [inner, Int.card_Ioo]
  have h : ((⌈b - 1/8⌉ - ⌊a + 1/8⌋ - 1 : ℤ) : ℝ) ≤
           (((⌈b - 1/8⌉ - ⌊a + 1/8⌋ - 1 : ℤ).toNat) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  push_cast at h
  linarith [Int.floor_le (a + 1/8), Int.le_ceil (b - 1/8)]

theorem idx_outer {B u v x : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hxu : u ≤ x) (hxv : x ≤ v) : idx B x ∈ outer (ν B * u) (ν B * v) := by
  have hr := abs_le.mp (close hx)
  rw [outer, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hν := ν_pos hB
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hxu hν.le],
         by linarith [mul_le_mul_of_nonneg_left hxv hν.le]⟩

private theorem upper_aux {B u v : ℝ} (hB : 0 < B) {s : Finset ℝ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ x ∈ Icc u v) :
    s.card ≤ (outer (ν B * u) (ν B * v)).card * 2 := by
  let τ := outer (ν B * u) (ν B * v)
  have h : MapsTo (idx B) (↑s) (↑τ) := by
    intro x hx
    obtain ⟨he,hl,hr⟩ := hs x hx
    exact idx_outer hB he hl hr
  rw [Finset.card_eq_sum_card_fiberwise h]
  calc
    _ ≤ ∑ _m ∈ τ, 2 := by
      apply Finset.sum_le_sum
      intro m _
      apply local_upper (B := B) (m := m) hB
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact ⟨(hs x hx).1,he⟩
    _ = τ.card * 2 := by simp

private theorem lower_aux {B u v : ℝ} (hB : 0 < B) {s : Finset ℝ}
    (hi : ∀ x ∈ Ioo u v, T x < 2 ∧ (g B x = 0 → x ∈ s)) :
    (inner (ν B * u) (ν B * v)).card * 2 ≤ s.card := by
  let τ := inner (ν B * u) (ν B * v)
  have hν := ν_pos hB
  calc
    τ.card * 2 = ∑ _m ∈ τ, 2 := by simp
    _ ≤ ∑ m ∈ τ, (s.filter (fun x => idx B x = m)).card := by
      apply Finset.sum_le_sum
      intro m hm
      change m ∈ inner (ν B * u) (ν B * v) at hm
      rw [inner, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil] at hm
      have hc : (m : ℝ) / ν B ∈ Ioo u v := by
        rw [mem_Ioo, lt_div_iff₀ hν, div_lt_iff₀ hν]
        constructor <;> linarith
      obtain ⟨x,y,hxy,hx,hy,hix,hiy⟩ := local_lower hB (hi _ hc).1
      have hs : ∀ z, g B z = 0 → idx B z = m → z ∈ s := by
        intro z hz he
        have hclose := close hz
        rw [he, abs_le] at hclose
        have hmem : z ∈ Ioo u v := by
          constructor
          · apply (mul_lt_mul_iff_right₀ hν).mp
            linarith
          · apply (mul_lt_mul_iff_right₀ hν).mp
            linarith
        exact (hi z hmem).2 hz
      change 1 < (s.filter (fun x => idx B x = m)).card
      exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hs x hx hix,hix⟩,
        y, Finset.mem_filter.mpr ⟨hs y hy hiy,hiy⟩, hxy.ne⟩
    _ ≤ s.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _

/-- The clipped interval is specified just by its endpoints. Endpoints may
or may not be included. -/
theorem estimate {B u v : ℝ} (hB : 0 < B) (huv : u ≤ v) {S : Set ℝ}
    (h₁ : ∀ x ∈ S, g B x = 0 ∧ x ∈ Icc u v)
    (h₂ : ∀ x ∈ Ioo u v, T x < 2 ∧ (g B x = 0 → x ∈ S)) :
    S.Finite ∧ |(S.ncard : ℝ) - B/π * (v-u)| ≤ 5/2 := by
  have hf : S.Finite := by
    by_contra h
    have h' : S.Infinite := h
    obtain ⟨s,hs,hc⟩ := h'.exists_subset_card_eq
      ((outer (ν B * u) (ν B * v)).card * 2 + 1)
    have hupper := upper_aux (u := u) (v := v) (s := s) hB (fun x hx => h₁ x (hs hx))
    omega
  refine ⟨hf, ?_⟩
  have hupper := upper_aux (u := u) (v := v) (s := hf.toFinset) hB
    (fun x hx => h₁ x (hf.mem_toFinset.mp hx))
  have hlower := lower_aux (u := u) (v := v) (s := hf.toFinset) hB
    (fun x hx => ⟨(h₂ x hx).1, fun hg => hf.mem_toFinset.mpr ((h₂ x hx).2 hg)⟩)
  have hu := Nat.cast_le (α := ℝ) |>.mpr hupper
  have hl := Nat.cast_le (α := ℝ) |>.mpr hlower
  push_cast at hu hl
  have hmid : B/π * (v-u) = 2 * (ν B * v - ν B * u) := by
    unfold ν
    have hp := Real.pi_pos
    field_simp
  rw [ncard_eq_toFinset_card _ hf, hmid, abs_le]
  constructor
  · linarith only [hl, card_inner (ν B * u) (ν B * v)]
  · linarith only [hu, card_outer (mul_le_mul_of_nonneg_left huv (ν_pos hB).le)]

end Peaks

/-- Real zeros lie in the fixed window, including its endpoints. -/
theorem root_in_window {B x : ℝ} (hx : g B x = 0) : x ∈ window := by
  apply (T_le_two_iff x).mp
  unfold g at hx
  linarith [Real.cos_le_one (B*x)]

/-- The discrepancy estimate for distinct real zeros. The interval J may be
open, closed, half open, unbounded, empty or a singleton. The clipped length
is zero for empty intersection, since real sSup and sInf of ∅ are zero. -/
theorem interval_estimate {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    {x ∈ J | g B x = 0}.Finite ∧
      |({x ∈ J | g B x = 0}.ncard : ℝ) - B/π * (sSup (J ∩ window) - sInf (J ∩ window))|
        ≤ 5/2 := by
  rcases (J ∩ window).eq_empty_or_nonempty with hempty | hne
  · have hz : {x ∈ J | g B x = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : x ∈ J ∩ window := ⟨hx.1, root_in_window hx.2⟩
      rw [hempty] at hx'
      exact hx'
    rw [hz, hempty]
    norm_num
  have hlow : BddBelow (J ∩ window) :=
    ⟨log (2 - √2), fun _ hx => hx.2.1⟩
  have hhigh : BddAbove (J ∩ window) :=
    ⟨log (2 + √2), fun _ hx => hx.2.2⟩
  apply Peaks.estimate hB (csInf_le_csSup hlow hhigh hne)
  · intro x hx
    have hx' : x ∈ J ∩ window := ⟨hx.1, root_in_window hx.2⟩
    exact ⟨hx.2, csInf_le hlow hx', le_csSup hhigh hx'⟩
  · intro x hx
    obtain ⟨l,hl,hxl⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨r,hr,hxr⟩ := exists_lt_of_lt_csSup hne hx.2
    refine ⟨(T_lt_two_iff x).mpr ⟨hl.2.1.trans_lt hxl, hxr.trans_le hr.2.2⟩,
            fun he => ⟨hJ.out hl.1 hr.1 ⟨hxl.le,hxr.le⟩,he⟩⟩

end Shapiro

end

/- Shapiro/Length.lean -/

/-!
# Spectral length for the five characteristic roots

The path is open. Each permutation gives four actual Euclidean line segments.
The infimum over these permutations is attained.
-/

noncomputable section
open Filter
open scoped Topology
namespace Shapiro

def leastRealGap (B : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ i j : Fin 5, i ≠ j ∧ d = |(spectrum B i).re - (spectrum B j).re|}

theorem leastRealGap_eq_one (B : ℝ) : leastRealGap B = 1 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, 1, by decide, by norm_num [spectrum_re]⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [spectrum_re, spectrum_re]
    fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim | norm_num)

/-- Length of the open polygonal path through the spectrum in the prescribed order. -/
def pathLength (B : ℝ) (σ : Equiv.Perm (Fin 5)) : ℝ :=
  let z := fun i => spectrum B (σ i)
  dist (z 0) (z 1) + dist (z 1) (z 2) + dist (z 2) (z 3) + dist (z 3) (z 4)

def spectralLength (B : ℝ) : ℝ := sInf (Set.range (pathLength B))

theorem spectralLength_attained (B : ℝ) :
    ∃ σ, pathLength B σ = spectralLength B :=
  (Set.range_nonempty (pathLength B)).csInf_mem (Set.finite_range (pathLength B))

theorem spectralLength_le_pathLength (B : ℝ) (σ : Equiv.Perm (Fin 5)) :
    spectralLength B ≤ pathLength B σ :=
  csInf_le (Set.finite_range (pathLength B)).bddBelow (Set.mem_range_self σ)

/-- The projected displacement between any two visited points is at most the path length. -/
private theorem im_sub_le_length (z : Fin 5 → ℂ) (i j : Fin 5) :
    (z i).im - (z j).im ≤
      dist (z 0) (z 1) + dist (z 1) (z 2) + dist (z 2) (z 3) + dist (z 3) (z 4) := by
  have step (a b : Fin 5) : (z a).im - (z b).im ≤ dist (z a) (z b) ∧
      (z b).im - (z a).im ≤ dist (z a) (z b) := by
    constructor
    · rw [dist_eq_norm, ← Complex.sub_im]
      exact Complex.im_le_norm _
    · rw [dist_comm, dist_eq_norm, ← Complex.sub_im]
      exact Complex.im_le_norm _
  obtain ⟨h01, h10⟩ := step 0 1
  obtain ⟨h12, h21⟩ := step 1 2
  obtain ⟨h23, h32⟩ := step 2 3
  obtain ⟨h34, h43⟩ := step 3 4
  have ids : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases ids i with rfl | rfl | rfl | rfl | rfl <;>
    rcases ids j with rfl | rfl | rfl | rfl | rfl <;>
    linarith only [h01, h10, h12, h21, h23, h32, h34, h43]

theorem pathLength_lower (B : ℝ) (σ : Equiv.Perm (Fin 5)) :
    3 * B ≤ pathLength B σ := by
  have h := im_sub_le_length (fun i => spectrum B (σ i)) (σ.symm 0) (σ.symm 1)
  simp only [Equiv.apply_symm_apply] at h
  have d : (spectrum B 0).im - (spectrum B 1).im = 3 * B := by
    norm_num [spectrum, Complex.mul_im, Complex.mul_re]
    ring
  rw [d] at h
  exact h

/-- This permutation visits -1-iB, 1-iB, 2, -2, 2iB in order. -/
def explicitPath : Equiv.Perm (Fin 5) :=
  (Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 4))

private theorem dist_formula (z w : ℂ) :
    dist z w = Real.sqrt ((z.re - w.re)^2 + (z.im - w.im)^2) := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      sq, sq]

theorem explicitPath_length (B : ℝ) :
    pathLength B explicitPath = 6 + 3 * Real.sqrt (1 + B^2) := by
  have p2 : spectrum B 2 = 1 - Complex.I * (B : ℂ) := rfl
  have p3 : spectrum B 3 = -2 := rfl
  have p4 : spectrum B 4 = 2 := rfl
  have h12 : dist (spectrum B 1) (spectrum B 2) = 2 := by
    rw [p2, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num [spectrum, Complex.mul_re, Complex.mul_im]
  have h24 : dist (spectrum B 2) (spectrum B 4) = Real.sqrt (1 + B^2) := by
    rw [p2, p4, dist_formula]
    congr 1
    norm_num [Complex.mul_re, Complex.mul_im]
  have h43 : dist (spectrum B 4) (spectrum B 3) = 4 := by
    rw [p4, p3, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  have h30 : dist (spectrum B 3) (spectrum B 0) = 2 * Real.sqrt (1 + B^2) := by
    rw [p3, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    norm_num [spectrum, Complex.mul_re, Complex.mul_im]
    ring
  unfold pathLength
  dsimp only
  rw [show explicitPath 0 = 1 by decide, show explicitPath 1 = 2 by decide,
      show explicitPath 2 = 4 by decide, show explicitPath 3 = 3 by decide,
      show explicitPath 4 = 0 by decide, h12, h24, h43, h30]
  ring

theorem spectralLength_bounds (B : ℝ) :
    3 * B ≤ spectralLength B ∧ spectralLength B ≤ 6 + 3 * Real.sqrt (1 + B^2) := by
  constructor
  · obtain ⟨σ, h⟩ := spectralLength_attained B
    exact h ▸ pathLength_lower B σ
  · exact (spectralLength_le_pathLength B explicitPath).trans_eq (explicitPath_length B)

theorem spectralLength_le_linear (B : ℝ) (hB : 0 ≤ B) :
    spectralLength B ≤ 3 * B + 9 := by
  have h : Real.sqrt (1 + B^2) ≤ B + 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  linarith [(spectralLength_bounds B).2]

theorem spectralLength_limit :
    Tendsto (fun B : ℝ => spectralLength B / B) atTop (𝓝 3) := by
  have h : Tendsto (fun B : ℝ => 3 + 9 / B) atTop (𝓝 3) := by
    have h₀ : Tendsto (fun B : ℝ => 9 / B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact (le_div_iff₀ hB).mpr (spectralLength_bounds B).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [div_le_iff₀ hB, add_mul, div_mul_cancel₀ _ hB.ne']
    exact spectralLength_le_linear B hB.le

end Shapiro

end

/- Shapiro/Distribution.lean -/

/-!
# Limiting distribution and spectral growth

The counting results in this module count distinct real zeros. The estimate
for normalized counts has a constant independent of both interval endpoints.
-/

noncomputable section
open Real Set Filter
open scoped Topology

namespace Shapiro

/-- The length of the intersection with the fixed window. The real supremum
and infimum of the empty set are both zero. -/
def clippedLength (J : Set ℝ) : ℝ :=
  sSup (J ∩ window) - sInf (J ∩ window)

theorem window_width_pos : 0 < 2 * log (1 + √2) := by
  have h : 0 < log (1 + √2) := log_pos (by linarith [Real.sqrt_pos.mpr (show 0 < (2 : ℝ) by norm_num)])
  positivity

theorem clippedLength_univ : clippedLength univ = 2 * log (1 + √2) := by
  have h : log (2 - √2) ≤ log (2 + √2) := by
    linarith [window_length, window_width_pos]
  rw [clippedLength, univ_inter, window, csSup_Icc h, csInf_Icc h, window_length]

theorem interval_estimate_f {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    (zerosOn (f B) J).Finite ∧
      |((zerosOn (f B) J).ncard : ℝ) - B/π * clippedLength J| ≤ 5/2 := by
  have he : zerosOn (f B) J = {x ∈ J | g B x = 0} := by
    ext x
    exact and_congr_right (fun _ => zero_iff B x)
  rw [he]
  exact interval_estimate hB hJ

theorem total_zero_estimate {B : ℝ} (hB : 0 < B) :
    (zerosOn (f B) univ).Finite ∧
      |((zerosOn (f B) univ).ncard : ℝ) - (2 * log (1 + √2) / π) * B| ≤ 5/2 := by
  have h := interval_estimate_f hB (J := univ) ordConnected_univ
  rw [clippedLength_univ, show B/π * (2 * log (1 + √2)) = 2 * log (1 + √2) / π * B by ring] at h
  exact h

/-- The denominator of the normalized count is genuinely positive for every B > 0. -/
theorem total_zero_pos {B : ℝ} (hB : 0 < B) :
    0 < ((zerosOn (f B) univ).ncard : ℝ) := by
  obtain ⟨x, _, _, hx, _⟩ := Peaks.local_lower hB (m := 0) (by norm_num [T])
  exact Nat.cast_pos.mpr ((Set.ncard_pos (total_zero_estimate hB).1).mpr
    ⟨x, Set.mem_univ _, (zero_iff B x).mpr hx⟩)

theorem tendsto_of_abs_sub_le_div {u : ℝ → ℝ} {a C : ℝ}
    (h : ∀ B : ℝ, 0 < B → |u B - a| ≤ C/B) : Tendsto u atTop (𝓝 a) := by
  have ht : Tendsto (fun B : ℝ => C/B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Real.dist_eq]
  exact h B hB

theorem total_zero_limit :
    Tendsto (fun B : ℝ => ((zerosOn (f B) univ).ncard : ℝ) / B)
      atTop (𝓝 (2 * log (1 + √2) / π)) := by
  apply tendsto_of_abs_sub_le_div (C := 5/2)
  intro B hB
  rw [div_sub' hB.ne', mul_comm B, abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right (total_zero_estimate hB).2 hB.le

/-- Combining the two counting errors uses only that the observed mass lies in [0,1]. -/
theorem normalize_discrepancy {m n b l w : ℝ}
    (hm : 0 ≤ m) (hn : 0 < n) (hmn : m ≤ n) (hb : 0 < b) (hw : 0 < w)
    (h : |m - b*l| ≤ 5/2) (ht : |n - b*w| ≤ 5/2) :
    |m/n - l/w| ≤ 5/(b*w) := by
  have hrat : |m/n| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hm hn.le), div_le_iff₀ hn, one_mul]
    exact hmn
  have h₂ : |(m/n) * (n - b*w)| ≤ 5/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hrat (abs_nonneg _)).trans (by simpa using ht)
  rw [le_div_iff₀ (mul_pos hb hw)]
  calc
    _ = |(m/n - l/w) * (b*w)| := by rw [abs_mul, abs_of_pos (mul_pos hb hw)]
    _ = |(m - b*l) - (m/n) * (n - b*w)| := by
      congr 1
      field_simp
      ring
    _ ≤ |m - b*l| + |(m/n) * (n - b*w)| := abs_sub _ _
    _ ≤ 5 := by linarith

/-- Uniform quantitative form of the convergence on all intervals. -/
theorem distribution_bound {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    |((zerosOn (f B) J).ncard : ℝ) / (zerosOn (f B) univ).ncard -
      clippedLength J / (2 * log (1 + √2))| ≤ (5 * π / (2 * log (1 + √2))) / B := by
  have hU := interval_estimate_f hB (J := univ) ordConnected_univ
  rw [clippedLength_univ] at hU
  have hs : zerosOn (f B) J ⊆ zerosOn (f B) univ := fun _ hx => ⟨mem_univ _, hx.2⟩
  have hm := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard hs hU.1)
  apply (normalize_discrepancy (Nat.cast_nonneg _) (total_zero_pos hB) hm
    (div_pos hB Real.pi_pos) window_width_pos (interval_estimate_f hB hJ).2 hU.2).trans_eq
  have hp := Real.pi_pos
  have hw := window_width_pos
  field_simp

theorem distribution_limit {J : Set ℝ} (hJ : J.OrdConnected) :
    Tendsto (fun B : ℝ => ((zerosOn (f B) J).ncard : ℝ) / (zerosOn (f B) univ).ncard)
      atTop (𝓝 (clippedLength J / (2 * log (1 + √2)))) :=
  tendsto_of_abs_sub_le_div (C := 5 * π / (2 * log (1 + √2)))
    (fun _ hB => distribution_bound hB hJ)

/-- Proposition 4.1. The factor multiplying the spectral length is the inverse
of the least gap between the real parts. -/
theorem zero_spectral_limit :
    Tendsto (fun B : ℝ => ((zerosOn (f B) univ).ncard : ℝ) /
      (spectralLength B * (leastRealGap B)⁻¹))
      atTop (𝓝 (2 * log (1 + √2) / (3 * π))) := by
  have h := total_zero_limit.div spectralLength_limit (by norm_num)
  rw [show 2 * log (1 + √2) / π / 3 = 2 * log (1 + √2) / (3 * π) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Pi.div_apply, leastRealGap_eq_one, inv_one, mul_one, div_div_div_cancel_right₀ hB.ne']

end Shapiro

end

/- Shapiro/Multiplicity.lean -/

/-!
# The interval estimate with multiplicities

A root order is characterized as the least index of a nonzero derivative.
For this family the only possible orders are one and two. A double root
occupies an entire peak by Rolle's theorem applied twice.
-/

noncomputable section

namespace Shapiro
open Real Set
open scoped ContDiff

namespace MultiplicityAux

theorem second_at (B x : ℝ) :
    HasDerivAt (deriv (g B)) (-2 * B^2 * cos (B*x) - T x) x := by
  have h : deriv (g B) = fun t =>
      2 * (-sin (B*t) * (B*1)) - (exp (-t) * (-1) + 1/2 * exp t) :=
    funext fun t => (ExactAux.g_deriv_at B t).deriv
  rw [h]
  have hd := (((((hasDerivAt_id' x).const_mul B).sin.neg).mul_const (B * 1)).const_mul 2).sub
    ((((hasDerivAt_id' x).neg.exp).mul_const (-1)).add
      ((Real.hasDerivAt_exp x).const_mul (1/2 : ℝ)))
  convert hd using 1
  unfold T
  simp only [Pi.neg_apply]
  ring

private theorem second_neg {B x : ℝ} (hc : 0 ≤ cos (B*x)) :
    deriv (deriv (g B)) x < 0 := by
  rw [(second_at B x).deriv]
  nlinarith [one_lt_T x, mul_nonneg (sq_nonneg B) hc]

private theorem smooth_multiplier (B : ℝ) : ContDiff ℝ ∞ (multiplier B) := by
  have ho : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hp : ContDiff ℝ ∞ (fun t : ℝ => B*t) := by fun_prop
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  exact ((ho.comp hp).mul contDiff_const).cexp.add (ho.comp ht)

theorem second_f {B x : ℝ} (hx : g B x = 0) (hd : deriv (g B) x = 0) :
    deriv (deriv (f B)) x ≠ 0 := by
  have hcn : 0 ≤ cos (B*x) := by
    unfold g at hx
    linarith [one_lt_T x]
  have hne := (second_neg hcn).ne
  have hm := contDiff_infty_iff_deriv.mp (smooth_multiplier B)
  have hm' := (contDiff_infty_iff_deriv.mp hm.2).1
  have hg : Differentiable ℝ (g B) := fun t => (ExactAux.g_deriv_at B t).differentiableAt
  have hgd : DifferentiableAt ℝ (deriv (g B)) x := (second_at B x).differentiableAt
  have he : deriv (f B) =
      ((fun t : ℝ => ((deriv (g B) t : ℝ) : ℂ)) * multiplier B) +
      ((fun t : ℝ => (g B t : ℂ)) * deriv (multiplier B)) := by
    rw [show f B = (fun t => (g B t : ℂ)) * multiplier B from funext (factor B)]
    exact funext fun t => ((hg t).hasDerivAt.ofReal_comp.mul (hm.1 t).hasDerivAt).deriv
  have hs := ((hgd.hasDerivAt.ofReal_comp.mul (hm.1 x).hasDerivAt).add
    ((hg x).hasDerivAt.ofReal_comp.mul (hm' x).hasDerivAt)).deriv
  rw [he, hs]
  simpa only [hx, hd, Complex.ofReal_zero, zero_mul, add_zero] using
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) (multiplier_ne_zero B x)

open Peaks

private theorem phase_interval {B x y t : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hy : g B y = 0) (hm : idx B x = idx B y) (ht : t ∈ Icc x y) :
    0 ≤ cos (B*t) := by
  have hl := close hx
  have hr := close hy
  rw [hm, abs_le] at hl
  rw [abs_le] at hr
  have hν := ν_pos hB
  have h₁ : -(1/8) ≤ ν B * t - idx B y := by
    linarith [mul_le_mul_of_nonneg_left ht.1 hν.le]
  have h₂ : ν B * t - idx B y ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_left ht.2 hν.le]
  have hc : (ν B * t - idx B y) * (2 * π) ∈ Icc (-(π/2)) (π/2) := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h₁ pi_pos.le, pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_right h₂ pi_pos.le, pi_pos]
  have he : (ν B * t - idx B y) * (2 * π) = B*t - idx B y * (2 * π) := by
    unfold ν
    have hp := pi_pos
    field_simp
  rw [he] at hc
  rw [← cos_sub_int_mul_two_pi (B*t) (idx B y)]
  exact cos_nonneg_of_mem_Icc hc

theorem two_simple {B x y : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hy : g B y = 0) (hm : idx B x = idx B y) (hxy : x < y) :
    deriv (g B) x ≠ 0 ∧ deriv (g B) y ≠ 0 := by
  have hd : Continuous (deriv (g B)) :=
    continuous_iff_continuousAt.mpr fun t => (second_at B t).continuousAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hxy (continuous_g B).continuousOn (hx.trans hy.symm)
  constructor
  · intro hex
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero hz.1 hd.continuousOn (hex.trans he.symm)
    exact (second_neg (phase_interval hB hx hy hm ⟨ht.1.le, (ht.2.trans hz.2).le⟩)).ne ht'
  · intro hey
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero hz.2 hd.continuousOn (he.trans hey.symm)
    exact (second_neg (phase_interval hB hx hy hm ⟨(hz.1.trans ht.1).le, ht.2.le⟩)).ne ht'

end MultiplicityAux

/-- Weight used only at a root. Its interpretation by the first nonzero
derivative is proved in `rootOrder_spec`. -/
def rootOrder (B x : ℝ) : ℕ := if deriv (f B) x = 0 then 2 else 1

/-- Every root has order one or two, and `rootOrder` is its exact order. -/
theorem rootOrder_spec {B x : ℝ} (hx : f B x = 0) :
    IsLeast {n : ℕ | iteratedDeriv n (f B) x ≠ 0} (rootOrder B x) := by
  unfold rootOrder
  split_ifs with hd
  · have hg := (zero_iff B x).mp hx
    have hdg : deriv (g B) x = 0 := by
      by_contra h
      exact ((simple_iff B x hg).mpr h) hd
    constructor
    · change iteratedDeriv (1+1) (f B) x ≠ 0
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact MultiplicityAux.second_f hg hdg
    · intro n hn
      change iteratedDeriv n (f B) x ≠ 0 at hn
      by_contra h
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact hn (by rw [iteratedDeriv_zero, hx])
      · exact hn (by rw [iteratedDeriv_one, hd])
  · constructor
    · change iteratedDeriv 1 (f B) x ≠ 0
      rw [iteratedDeriv_one]
      exact hd
    · intro n hn
      by_contra h
      have : n = 0 := by omega
      subst n
      exact hn (by rw [iteratedDeriv_zero, hx])

/-- Number of roots counted with multiplicity. The fallback for an infinite
set is irrelevant by `interval_estimate_f` for all intervals and B > 0. -/
def Zstar (B : ℝ) (J : Set ℝ) : ℕ := by
  classical
  exact if h : (zerosOn (f B) J).Finite then ∑ x ∈ h.toFinset, rootOrder B x else 0

namespace MultiplicityAux
open Peaks

/-- A peak contributes either at most two simple zeros or one double zero. -/
theorem local_mult {B : ℝ} (hB : 0 < B) {s : Finset ℝ} {m : ℤ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ idx B x = m) :
    (∑ x ∈ s, rootOrder B x) ≤ 2 := by
  classical
  by_cases h : ∀ x ∈ s, deriv (f B) x ≠ 0
  · have hw : ∀ x ∈ s, rootOrder B x = 1 := fun x hx => if_neg (h x hx)
    rw [Finset.sum_const_nat hw, mul_one]
    exact local_upper hB hs
  push Not at h
  obtain ⟨x,hx,hd⟩ := h
  obtain ⟨hg,hix⟩ := hs x hx
  have he : s = {x} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩
    intro y hy
    obtain ⟨hg',hiy⟩ := hs y hy
    by_contra hne
    apply ((simple_iff B x hg).mpr ?_) hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (two_simple hB hg' hg (hiy.trans hix.symm) hlt).2
    · exact (two_simple hB hg hg' (hix.trans hiy.symm) hgt).1
  rw [he, Finset.sum_singleton, rootOrder, if_pos hd]

theorem sum_bound {B u v : ℝ} (hB : 0 < B) (huv : u ≤ v) {s : Finset ℝ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ x ∈ Icc u v) :
    ((∑ x ∈ s, rootOrder B x : ℕ) : ℝ) ≤ B/π * (v-u) + 5/2 := by
  let τ := outer (ν B * u) (ν B * v)
  have h : ∀ x ∈ s, idx B x ∈ τ := by
    intro x hx
    obtain ⟨he,hl,hr⟩ := hs x hx
    exact idx_outer hB he hl hr
  have hupper : (∑ x ∈ s, rootOrder B x) ≤ τ.card * 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to h]
    calc
      _ ≤ ∑ _m ∈ τ, 2 := by
        apply Finset.sum_le_sum
        intro m _
        apply local_mult (B := B) (m := m) hB
        intro x hx
        obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
        exact ⟨(hs x hx).1,he⟩
      _ = τ.card * 2 := by simp
  have hu := Nat.cast_le (α := ℝ) |>.mpr hupper
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  have hmid : B/π * (v-u) = 2 * (ν B * v - ν B * u) := by
    unfold ν
    have hp := Real.pi_pos
    field_simp
  unfold τ at hu
  linarith only [hmid, hu, card_outer (mul_le_mul_of_nonneg_left huv (ν_pos hB).le)]

end MultiplicityAux

/-- The full interval estimate, including multiplicities. -/
theorem interval_estimate_mult {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    (zerosOn (f B) J).ncard ≤ Zstar B J ∧ |(Zstar B J : ℝ) - B/π * clippedLength J| ≤ 5/2 := by
  classical
  obtain ⟨hf,hcount⟩ := interval_estimate_f hB hJ
  have hlo : (zerosOn (f B) J).ncard ≤ Zstar B J := by
    rw [ncard_eq_toFinset_card _ hf, Zstar, dif_pos hf, Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro x _
    unfold rootOrder
    split <;> decide
  have hl : ((zerosOn (f B) J).ncard : ℝ) ≤ (Zstar B J : ℝ) := by exact_mod_cast hlo
  refine ⟨hlo, abs_le.mpr ⟨by linarith only [hl,(abs_le.mp hcount).1], ?_⟩⟩
  have hlow : BddBelow (J ∩ window) :=
    ⟨log (2 - √2), fun _ hx => hx.2.1⟩
  have hhigh : BddAbove (J ∩ window) :=
    ⟨log (2 + √2), fun _ hx => hx.2.2⟩
  have hle : sInf (J ∩ window) ≤ sSup (J ∩ window) := by
    rcases (J ∩ window).eq_empty_or_nonempty with hempty | hne
    · rw [hempty,Real.sInf_empty, Real.sSup_empty]
    · exact csInf_le_csSup hlow hhigh hne
  rw [Zstar, dif_pos hf, clippedLength, sub_le_iff_le_add']
  apply MultiplicityAux.sum_bound hB hle
  intro x hx
  have ht := hf.mem_toFinset.mp hx
  have hg := (zero_iff B x).mp ht.2
  have hmem : x ∈ J ∩ window := ⟨ht.1,root_in_window hg⟩
  exact ⟨hg, csInf_le hlow hmem, le_csSup hhigh hmem⟩

open Filter
open scoped Topology

/-- The total count with multiplicity grows linearly with frequency. -/
theorem total_zero_limit_mult :
    Tendsto (fun B : ℝ => (Zstar B univ : ℝ) / B)
      atTop (𝓝 (2 * log (1 + √2) / π)) := by
  apply tendsto_of_abs_sub_le_div (C := 5/2)
  intro B hB
  have h := (interval_estimate_mult hB (J := univ) ordConnected_univ).2
  rw [clippedLength_univ, show B/π * (2 * log (1 + √2)) = B * (2 * log (1 + √2) / π) by ring] at h
  rw [div_sub' hB.ne', abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right h hB.le

theorem distribution_bound_mult {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    |(Zstar B J : ℝ) / Zstar B univ - clippedLength J / (2 * log (1 + √2))|
      ≤ (5 * π / (2 * log (1 + √2))) / B := by
  classical
  have hU := interval_estimate_mult hB (J := univ) ordConnected_univ
  rw [clippedLength_univ] at hU
  have hm : Zstar B J ≤ Zstar B univ := by
    have hf J hJ := (interval_estimate_f hB (J := J) hJ).1
    rw [Zstar, dif_pos (hf J hJ), Zstar, dif_pos (hf univ ordConnected_univ)]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    have hx' := (hf J hJ).mem_toFinset.mp hx
    exact (hf univ ordConnected_univ).mem_toFinset.mpr ⟨mem_univ _, hx'.2⟩
  have hp := (total_zero_pos hB).trans_le ((Nat.cast_le (α := ℝ)).mpr hU.1)
  apply (normalize_discrepancy (Nat.cast_nonneg _) hp ((Nat.cast_le (α := ℝ)).mpr hm)
    (div_pos hB Real.pi_pos) window_width_pos (interval_estimate_mult hB hJ).2 hU.2).trans_eq
  have hπ := Real.pi_pos
  have hw := window_width_pos
  field_simp

theorem distribution_limit_mult {J : Set ℝ} (hJ : J.OrdConnected) :
    Tendsto (fun B : ℝ => (Zstar B J : ℝ) / Zstar B univ)
      atTop (𝓝 (clippedLength J / (2 * log (1 + √2)))) :=
  tendsto_of_abs_sub_le_div (C := 5 * π / (2 * log (1 + √2)))
    (fun _ hB => distribution_bound_mult hB hJ)

theorem zero_spectral_limit_mult :
    Tendsto (fun B : ℝ => (Zstar B univ : ℝ) / (spectralLength B * (leastRealGap B)⁻¹))
      atTop (𝓝 (2 * log (1 + √2) / (3 * π))) := by
  have h := total_zero_limit_mult.div spectralLength_limit (by norm_num)
  rw [show 2 * log (1 + √2) / π / 3 = 2 * log (1 + √2) / (3 * π) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Pi.div_apply, leastRealGap_eq_one, inv_one, mul_one, div_div_div_cancel_right₀ hB.ne']

end Shapiro

end

/- Shapiro/SharpError.lean -/

/-!
# Lower bound for the absolute error constant

Fix a small phase q > 0. Just inside the right endpoint of the window
the envelope lies strictly between 2 cos q and 2. Put a peak there and
increase its integer index, keeping its location t fixed. The signs of g
at t−q/B, t, t+q/B are then −, +, −, so two roots fit in length 2q/B.
-/

noncomputable section
namespace Shapiro
open Real Set Filter Topology

namespace ErrorAux

/-- A nonempty interval inside the window on which the envelope exceeds
    2 cos q. This uses continuity at the right endpoint only. -/
theorem near_endpoint {q : ℝ} (h0 : 0 < q) (hq : q ≤ π) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ x ∈ Ioo u v, 2 * cos q < T x ∧ T x < 2 := by
  let l := log (2 - √2)
  let v := log (2 + √2)
  have hw : l < v := by
    unfold l v
    linarith only [window_length, window_width_pos]
  have hv : 0 < v := by
    apply Real.log_pos
    linarith only [Real.sqrt_nonneg 2]
  have hbound : T v = 2 := by
    refine le_antisymm ((T_le_two_iff v).mpr ⟨hw.le, le_rfl⟩) (le_of_not_gt ?_)
    intro h
    exact (lt_irrefl v) (((T_lt_two_iff v).mp h).2)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hq h0
  rw [Real.cos_zero] at hcos
  have hlow : 2 * cos q < T v := by linarith only [hbound, hcos]
  have hev : ∀ᶠ x in 𝓝 v, 2 * cos q < T x :=
    continuous_T.continuousAt.eventually (lt_mem_nhds hlow)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨max (v/2) (max l (v-δ)), v, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < v/2) (le_max_left _ _)
  · exact max_lt (by linarith only [hv]) (max_lt hw (sub_lt_self _ hδ))
  · intro x hx
    obtain ⟨hl, hn⟩ := max_lt_iff.mp (max_lt_iff.mp hx.1).2
    refine ⟨hδ' ?_, (T_lt_two_iff x).mpr ⟨hl, hx.2⟩⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith only [hn]

/-- A peak of arbitrarily large frequency with both nearby test points
    strictly inside the chosen interval. -/
theorem tune_peak {u v q : ℝ} (hu : 0 < u) (huv : u < v) (hq : 0 < q) (M : ℝ) :
    ∃ (B t : ℝ) (m : ℕ), 0 < B ∧ M < B ∧ B * t = m * (2 * π) ∧
      u < t - q / B ∧ t + q / B < v := by
  obtain ⟨t, hut, htv⟩ := exists_between huv
  have ht := hu.trans hut
  let d := min (t-u) (v-t)
  have hd : 0 < d := lt_min (sub_pos.mpr hut) (sub_pos.mpr htv)
  obtain ⟨m, hm⟩ := exists_nat_gt (max M (q/d) * t / (2 * π))
  let B := m * (2 * π) / t
  have h : max M (q/d) < B :=
    (lt_div_iff₀ ht).mpr ((div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hm)
  obtain ⟨hM, hb⟩ := max_lt_iff.mp h
  have hB := (div_pos hq hd).trans hb
  have he : q / B < d := by
    rw [div_lt_iff₀ hB, mul_comm d]
    exact (div_lt_iff₀ hd).mp hb
  refine ⟨B, t, m, hB, hM, div_mul_cancel₀ _ ht.ne', ?_, ?_⟩
  · linarith only [(lt_min_iff.mp he).1]
  · linarith only [(lt_min_iff.mp he).2]

theorem two_roots {B a b t : ℝ} (hB : 0 < B)
    (ha : a < t) (hb : t < b)
    (hs : g B a < 0) (ht : 0 < g B t) (he : g B b < 0) :
    (2 : ℝ) ≤ ((zerosOn (f B) (Icc a b)).ncard : ℝ) := by
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo ha.le (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Ioo (g B a) (g B t) from ⟨hs, ht⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo' hb.le (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Ioo (g B b) (g B t) from ⟨he, ht⟩)
  have hfin := (interval_estimate_f hB (J := Icc a b) ordConnected_Icc).1
  have hcard : 2 ≤ (zerosOn (f B) (Icc a b)).ncard := by
    apply (Set.one_lt_ncard hfin).mpr
    refine ⟨x, ⟨⟨hx.1.le, (hx.2.trans hb).le⟩, (zero_iff B x).mpr hx'⟩,
      y, ⟨⟨(ha.trans hy.1).le, hy.2.le⟩, (zero_iff B y).mpr hy'⟩, (hx.2.trans hy.1).ne⟩
  exact_mod_cast hcard

end ErrorAux

/-- No constant below two can bound the discrepancy, even for arbitrarily
    large frequencies and closed bounded intervals. -/
theorem sharp_error_closed (C M : ℝ) (hC : C < 2) :
    ∃ B : ℝ, 0 < B ∧ M < B ∧ ∃ a b : ℝ, a < b ∧ Icc a b ⊆ window ∧
      C < ((zerosOn (f B) (Icc a b)).ncard : ℝ) - B/π * clippedLength (Icc a b) := by
  have hp := Real.pi_pos
  have hq0 : 0 < min π ((2 - C) * π / 2) :=
    lt_min hp (div_pos (mul_pos (sub_pos.mpr hC) hp) (by norm_num))
  obtain ⟨q, hq, hm⟩ := exists_between hq0
  obtain ⟨hπ, hc⟩ := lt_min_iff.mp hm
  obtain ⟨u, v, hu, huv, henv⟩ := ErrorAux.near_endpoint hq hπ.le
  obtain ⟨B, t, m, hB, hM, ht, hl, hr⟩ := ErrorAux.tune_peak hu huv hq M
  let a := t - q / B
  let b := t + q / B
  have ha : a < t := sub_lt_self _ (div_pos hq hB)
  have hb : t < b := lt_add_of_pos_right _ (div_pos hq hB)
  have hab := ha.trans hb
  have hsub : Icc a b ⊆ Ioo u v := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hs : g B a < 0 := by
    have h' := (henv a (hsub (left_mem_Icc.mpr hab.le))).1
    unfold g a
    rw [mul_sub, ht, mul_div_cancel₀ _ hB.ne', Real.cos_nat_mul_two_pi_sub]
    exact sub_neg.mpr h'
  have hmid : 0 < g B t := by
    have h' := (henv t (hsub ⟨ha.le, hb.le⟩)).2
    unfold g
    rw [ht, Real.cos_nat_mul_two_pi, mul_one]
    exact sub_pos.mpr h'
  have he : g B b < 0 := by
    have h' := (henv b (hsub (right_mem_Icc.mpr hab.le))).1
    unfold g b
    rw [mul_add, ht, mul_div_cancel₀ _ hB.ne', add_comm, Real.cos_add_nat_mul_two_pi]
    exact sub_neg.mpr h'
  have hcard := ErrorAux.two_roots hB ha hb hs hmid he
  have hwin : Icc a b ⊆ window :=
    fun x hx => (T_le_two_iff x).mp (henv x (hsub hx)).2.le
  have hlength : B/π * clippedLength (Icc a b) = 2*q/π := by
    rw [clippedLength, inter_eq_self_of_subset_left hwin, csSup_Icc hab.le, csInf_Icc hab.le]
    unfold a b
    field_simp
    ring
  have hsmall : 2*q/π < 2-C := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [hc]
  refine ⟨B, hB, hM, a, b, hab, hwin, ?_⟩
  rw [hlength]
  linarith only [hsmall, hcard]

theorem sharp_error (C M : ℝ) (hC : C < 2) :
    ∃ B : ℝ, 0 < B ∧ M < B ∧ ∃ J : Set ℝ, J.OrdConnected ∧
      C < ((zerosOn (f B) J).ncard : ℝ) - B/π * clippedLength J := by
  obtain ⟨B, hB, hM, a, b, _, _, h⟩ := sharp_error_closed C M hC
  exact ⟨B, hB, hM, Icc a b, ordConnected_Icc, h⟩

end Shapiro

end

/- Shapiro/Extremal.lean -/

/-!
# The extremal question for five prescribed real parts

The lower-bound witnesses require no external strip estimate. In the
liminf and limsup statement the needed specialization of the external
strip estimate is a named hypothesis of the theorem.
-/

noncomputable section
open Real Set Filter
open scoped Topology
namespace Shapiro

/-- Exponents are indexed by their real parts in the same order as the
five-term counterexample. All five coefficients must be nonzero. -/
def PrescribedFive (a c : Fin 5 → ℂ) : Prop :=
  (∀ i, (a i).re = (![0, -1, 1, -2, 2] : Fin 5 → ℝ) i) ∧ (∀ i, c i ≠ 0)

def spectralLengthOf (a : Fin 5 → ℂ) : ℝ :=
  sInf (Set.range (fun σ : Equiv.Perm (Fin 5) =>
    dist (a (σ 0)) (a (σ 1)) + dist (a (σ 1)) (a (σ 2)) +
    dist (a (σ 2)) (a (σ 3)) + dist (a (σ 3)) (a (σ 4))))

theorem spectralLengthOf_spectrum (B : ℝ) :
    spectralLengthOf (spectrum B) = spectralLength B := rfl

def fiveCounts (L : ℝ) : Set ℝ :=
  {z | ∃ a c : Fin 5 → ℂ, PrescribedFive a c ∧ spectralLengthOf a ≤ L ∧
    (zerosOn (waveSum a c) univ).Finite ∧ z = ((zerosOn (waveSum a c) univ).ncard : ℝ)}

/-- The real supremum is used only where nonemptiness and boundedness are proved. -/
def extremalCount (L : ℝ) : ℝ := sSup (fiveCounts L)

/-- The explicit choice B = (L − 9) / 3 works at every length L > 9. -/
theorem length_budget_witness (L : ℝ) (hL : 9 < L) :
    ∃ B : ℝ, 0 < B ∧ spectralLength B ≤ L ∧
      ((zerosOn (f B) univ).ncard : ℝ) ∈ fiveCounts L ∧
      2 * log (1 + √2) / (3 * π) * L - (5/2 + 6 * log (1 + √2) / π)
        ≤ ((zerosOn (f B) univ).ncard : ℝ) := by
  let B := (L - 9) / 3
  have hB : 0 < B := div_pos (sub_pos.mpr hL) (by norm_num)
  have hb : spectralLength B ≤ L := by
    apply (spectralLength_le_linear B hB.le).trans_eq
    dsimp [B]
    ring
  obtain ⟨hfin, hcount⟩ := total_zero_estimate hB
  refine ⟨B, hB, hb, ⟨spectrum B, coeff, ⟨spectrum_re B, coeff_ne_zero⟩, hb, hfin, rfl⟩, ?_⟩
  calc
    _ = (2 * log (1 + √2) / π) * B - 5/2 := by
      dsimp [B]
      have hp := Real.pi_pos
      field_simp
      ring
    _ ≤ _ := by linarith only [(abs_le.mp hcount).1]

/-- The k = 5 and Θ = 1 strip bound for distinct zeros, treated as a hypothesis. -/
def StripBoundFive : Prop :=
  ∀ a c : Fin 5 → ℂ, PrescribedFive a c →
    (zerosOn (waveSum a c) univ).Finite ∧
    ((zerosOn (waveSum a c) univ).ncard : ℝ) ≤ 16 + 8 * log 3 / π * spectralLengthOf a

theorem extremalCount_lower {L : ℝ} (hL : 9 < L) (hb : BddAbove (fiveCounts L)) :
    2 * log (1 + √2) / (3 * π) * L - (5/2 + 6 * log (1 + √2) / π)
      ≤ extremalCount L := by
  obtain ⟨_, _, _, hmem, h⟩ := length_budget_witness L hL
  exact h.trans (le_csSup hb hmem)

theorem extremalCount_upper (hStrip : StripBoundFive) {L : ℝ} (hL : 9 < L) :
    BddAbove (fiveCounts L) ∧ extremalCount L ≤ 16 + 8 * log 3 / π * L := by
  have hpos : 0 ≤ 8 * log 3 / π := by
    have := Real.log_pos (show 1 < (3 : ℝ) by norm_num)
    positivity
  have hu : ∀ z ∈ fiveCounts L, z ≤ 16 + 8 * log 3 / π * L := by
    rintro _ ⟨a, c, hac, hlen, _, rfl⟩
    exact (hStrip a c hac).2.trans (by gcongr)
  obtain ⟨_, _, _, hmem, _⟩ := length_budget_witness L hL
  exact ⟨⟨_, hu⟩, csSup_le ⟨_, hmem⟩ hu⟩

/-- Corollary 4.2, conditional on the external upper bound for five terms. -/
theorem extremal_limits (hStrip : StripBoundFive) :
    2 * log (1 + √2) / (3 * π) ≤ liminf (fun L => extremalCount L / L) atTop ∧
    liminf (fun L => extremalCount L / L) atTop ≤ limsup (fun L => extremalCount L / L) atTop ∧
    limsup (fun L => extremalCount L / L) atTop ≤ 8 * log 3 / π := by
  let c := 2 * log (1 + √2) / (3 * π)
  let d := 8 * log 3 / π
  let e := 5/2 + 6 * log (1 + √2) / π
  have hl : Tendsto (fun L : ℝ => c - e/L) atTop (𝓝 c) := by
    have hz : Tendsto (fun L : ℝ => e/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := c)).sub hz
  have hu : Tendsto (fun L : ℝ => 16/L + d) atTop (𝓝 d) := by
    have hz : Tendsto (fun L : ℝ => 16/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using hz.add (tendsto_const_nhds (x := d))
  have h₁ : (fun L => c - e/L) ≤ᶠ[atTop] (fun L => extremalCount L / L) := by
    filter_upwards [eventually_gt_atTop (9 : ℝ)] with L hL
    have hp : 0 < L := by linarith
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    exact extremalCount_lower hL (extremalCount_upper hStrip hL).1
  have h₂ : (fun L => extremalCount L / L) ≤ᶠ[atTop] (fun L => 16/L + d) := by
    filter_upwards [eventually_gt_atTop (9 : ℝ)] with L hL
    have hp : 0 < L := by linarith
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    exact (extremalCount_upper hStrip hL).2
  have hge := hl.isBoundedUnder_ge.mono_ge h₁
  have hle := hu.isBoundedUnder_le.mono_le h₂
  exact ⟨hl.liminf_eq.symm.le.trans
      (liminf_le_liminf h₁ hl.isBoundedUnder_ge hle.isCoboundedUnder_ge),
    liminf_le_limsup hle hge,
    (limsup_le_limsup h₂ hge.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le⟩

end Shapiro

end

/- Shapiro/Arithmetic.lean -/

/-!
# Arithmetic of the five-term family

The elimination calculation and the implications about algebraicity are
unconditional. The final transcendence statements are parametrized by two
explicit propositions. They introduce no new axioms into Lean.
-/

noncomputable section
namespace Shapiro

/-- The finite linear relation formulation of Lindemann–Weierstrass.
    This is a proposition, supplied as a hypothesis where needed. -/
def LindemannWeierstrass : Prop :=
  ∀ (n : ℕ) (a c : Fin n → ℂ), Function.Injective a →
    (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (c i)) →
    (∑ i, c i * Complex.exp (a i)) = 0 → ∀ i, c i = 0

/-- Gelfond–Schneider, parametrized by any logarithm z of the base exp z.
    The base is automatically nonzero, and b is required to lie outside ℚ. -/
def GelfondSchneider : Prop :=
  ∀ (z b : ℂ), IsAlgebraic ℚ (Complex.exp z) → Complex.exp z ≠ 1 →
    IsAlgebraic ℚ b → (∀ q : ℚ, b ≠ (q : ℂ)) →
    Transcendental ℚ (Complex.exp (z * b))

namespace ArithmeticAux

theorem algR2 : IsAlgebraic ℚ (2 : ℝ) := by
  simpa using (isAlgebraic_nat (R := ℚ) (A := ℝ) 2)

theorem algC2 : IsAlgebraic ℚ (2 : ℂ) := by
  simpa using (isAlgebraic_nat (R := ℚ) (A := ℂ) 2)

theorem algC4 : IsAlgebraic ℚ (4 : ℂ) := by
  simpa using (isAlgebraic_nat (R := ℚ) (A := ℂ) 4)

theorem algI : IsAlgebraic ℚ Complex.I := by
  apply IsAlgebraic.of_pow (show 0 < (2 : ℕ) by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

theorem lift_alg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  h.algebraMap (A := ℂ)

theorem coeff_alg (j : Fin 5) : IsAlgebraic ℚ (coeff j) := by
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  fin_cases j
  · exact h1
  · exact h1
  · change IsAlgebraic ℚ ((1 : ℂ) / 2)
    rw [div_eq_mul_inv]
    exact h1.mul algC2.inv
  · exact h1.neg
  · change IsAlgebraic ℚ ((-1 : ℂ) / 4)
    rw [div_eq_mul_inv]
    exact h1.neg.mul algC4.inv

theorem spectrum_alg {B : ℝ} (hB : IsAlgebraic ℚ B) (j : Fin 5) :
    IsAlgebraic ℚ (spectrum B j) := by
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have hb := lift_alg hB
  fin_cases j
  · exact (algC2.mul algI).mul hb
  · exact h1.neg.sub (algI.mul hb)
  · exact h1.sub (algI.mul hb)
  · exact algC2.neg
  · exact algC2

theorem root_ne_zero {B x : ℝ} (h : g B x = 0) : x ≠ 0 := by
  rintro rfl
  exact f_ne_zero B ((zero_iff B 0).mpr h)

/-- Algebraicity of exp x would imply algebraicity of the envelope. -/
theorem T_alg_of_exp {x : ℝ} (h : IsAlgebraic ℚ (Real.exp x)) :
    IsAlgebraic ℚ (T x) := by
  unfold T
  rw [Real.exp_neg, one_div]
  exact h.inv.add (algR2.inv.mul h)

/-- The converse follows by extracting the square root in the identity for T². -/
theorem exp_alg_of_T {x : ℝ} (ht : IsAlgebraic ℚ (T x)) :
    IsAlgebraic ℚ (Real.exp x) := by
  have hd : IsAlgebraic ℚ (Real.exp (-x) - (1 / 2 : ℝ) * Real.exp x) := by
    apply IsAlgebraic.of_pow (show 0 < (2 : ℕ) by decide)
    rw [show (Real.exp (-x) - (1 / 2 : ℝ) * Real.exp x) ^ 2 = (T x)^2 - 2 by
      linarith only [T_square x]]
    exact (ht.pow 2).sub algR2
  have h := ht.sub hd
  unfold T at h
  convert h using 1
  ring

/-- At any real zero, algebraicity of exp x forces that of the unit phase.
    Its sum with its inverse equals T, and the square of the difference is T²−4. -/
theorem phase_alg {B x : ℝ} (h : g B x = 0) (he : IsAlgebraic ℚ (Real.exp x)) :
    IsAlgebraic ℚ (phase B x) := by
  have hv := g_complex B x
  rw [h, Complex.ofReal_zero] at hv
  have ht : IsAlgebraic ℚ (phase B x + (phase B x)⁻¹) := by
    rw [sub_eq_zero.mp hv.symm]
    exact lift_alg (T_alg_of_exp he)
  have hy : phase B x ≠ 0 := Complex.exp_ne_zero _
  have hd : IsAlgebraic ℚ (phase B x - (phase B x)⁻¹) := by
    apply IsAlgebraic.of_pow (show 0 < (2 : ℕ) by decide)
    have hid : (phase B x - (phase B x)⁻¹) ^ 2 =
        (phase B x + (phase B x)⁻¹) ^ 2 - 4 := by
      linear_combination -4 * mul_inv_cancel₀ hy
    rw [hid]
    exact (ht.pow 2).sub algC4
  have hh := (ht.add hd).mul algC2.inv
  convert hh using 1
  ring

end ArithmeticAux

open ArithmeticAux

/-- An unconditional necessary condition for a multiple zero on the real axis. -/
theorem multiple_zero_identity {B x : ℝ} (h : g B x = 0)
    (hd : deriv (g B) x = 0) :
    (1 + B ^ 2) * T x ^ 2 = 4 * B ^ 2 + 2 := by
  rw [(ExactAux.g_deriv_at B x).deriv] at hd
  have hD : Real.exp (-x) - (1 / 2 : ℝ) * Real.exp x = 2 * B * Real.sin (B * x) := by
    linarith only [hd]
  have ht := T_square x
  rw [hD] at ht
  have hv : T x = 2 * Real.cos (B * x) := (sub_eq_zero.mp h).symm
  calc
    _ = T x ^ 2 + B ^ 2 * T x ^ 2 := by ring
    _ = 2 + (2 * B * Real.sin (B * x)) ^ 2 + B ^ 2 * (2 * Real.cos (B * x)) ^ 2 := by
      conv_lhs => lhs; rw [ht]
      rw [hv]
    _ = _ := by linear_combination 4 * B ^ 2 * Real.sin_sq_add_cos_sq (B * x)

/-- The elimination step requires no transcendence result. -/
theorem multiple_zero_exp_algebraic {B x : ℝ} (hB : IsAlgebraic ℚ B)
    (h : g B x = 0) (hd : deriv (g B) x = 0) :
    IsAlgebraic ℚ (Real.exp x) := by
  apply exp_alg_of_T
  apply IsAlgebraic.of_pow (show 0 < (2 : ℕ) by decide)
  have he : T x ^ 2 = (4 * B ^ 2 + 2) / (1 + B ^ 2) := by
    apply (eq_div_iff (by positivity : 1 + B ^ 2 ≠ 0)).mpr
    rw [mul_comm]
    exact multiple_zero_identity h hd
  have h4 : IsAlgebraic ℚ (4 : ℝ) := by
    simpa using (isAlgebraic_nat (R := ℚ) (A := ℝ) 4)
  rw [he, div_eq_mul_inv]
  exact ((h4.mul (hB.pow 2)).add algR2).mul (isAlgebraic_one.add (hB.pow 2)).inv

/-- Only the finite Lindemann–Weierstrass statement is needed for the root itself. -/
theorem root_transcendental (lw : LindemannWeierstrass) {B x : ℝ}
    (hB : IsAlgebraic ℚ B) (h : g B x = 0) : Transcendental ℚ x := by
  intro hx
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (root_ne_zero h)
  let u : Fin 5 → ℂ := fun i => spectrum B i * (x : ℂ)
  have hinj : Function.Injective u := by
    intro i j hij
    apply spectrum_re_injective B
    exact congrArg Complex.re (mul_right_cancel₀ hxc hij)
  have halg : ∀ i, IsAlgebraic ℚ (u i) :=
    fun i => (spectrum_alg hB i).mul (lift_alg hx)
  have hrel : (∑ i, coeff i * Complex.exp (u i)) = 0 := (zero_iff B x).mpr h
  exact coeff_ne_zero 0 (lw 5 u coeff hinj halg coeff_alg hrel 0)

/-- Only Gelfond–Schneider is needed for transcendence of exp x. -/
theorem exp_root_transcendental (gs : GelfondSchneider) {B x : ℝ} (hb : 0 < B)
    (hB : IsAlgebraic ℚ B) (h : g B x = 0) : Transcendental ℚ (Real.exp x) := by
  intro he
  have ha : IsAlgebraic ℚ (Complex.exp (x : ℂ)) := by
    rw [← Complex.ofReal_exp]
    exact lift_alg he
  have hn : Complex.exp (x : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_exp, Complex.ofReal_ne_one, ne_eq, Real.exp_eq_one_iff]
    exact root_ne_zero h
  have hq : ∀ q : ℚ, (B : ℂ) * Complex.I ≠ (q : ℂ) := by
    intro q hq'
    have hi := congrArg Complex.im hq'
    simp [Complex.mul_im] at hi
    exact hb.ne' hi
  have htr := gs (x : ℂ) ((B : ℂ) * Complex.I) ha hn ((lift_alg hB).mul algI) hq
  apply htr
  rw [show (x : ℂ) * ((B : ℂ) * Complex.I) = ((B * x : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact phase_alg h he

/-- The simplicity assertion is independent of Lindemann–Weierstrass. -/
theorem simple_of_gelfond_schneider (gs : GelfondSchneider) {B x : ℝ} (hb : 0 < B)
    (hB : IsAlgebraic ℚ B) (h : g B x = 0) : deriv (g B) x ≠ 0 :=
  fun hd => exp_root_transcendental gs hb hB h (multiple_zero_exp_algebraic hB h hd)

theorem arithmetic_g (lw : LindemannWeierstrass) (gs : GelfondSchneider) {B x : ℝ}
    (hb : 0 < B) (hB : IsAlgebraic ℚ B) (h : g B x = 0) :
    Transcendental ℚ x ∧ Transcendental ℚ (Real.exp x) ∧ deriv (g B) x ≠ 0 :=
  ⟨root_transcendental lw hB h, exp_root_transcendental gs hb hB h,
    simple_of_gelfond_schneider gs hb hB h⟩

/-- Theorem 5.1 for the original five-term sum, conditional on the two named inputs. -/
theorem arithmetic_f (lw : LindemannWeierstrass) (gs : GelfondSchneider) {B x : ℝ}
    (hb : 0 < B) (hB : IsAlgebraic ℚ B) (h : f B x = 0) :
    Transcendental ℚ x ∧ Transcendental ℚ (Real.exp x) ∧ deriv (f B) x ≠ 0 := by
  have hg := (zero_iff B x).mp h
  obtain ⟨hx, he, hd⟩ := arithmetic_g lw gs hb hB hg
  exact ⟨hx, he, (simple_iff B x hg).mpr hd⟩

end Shapiro

end

/- Shapiro/Envelope.lean -/

/-!
# Algebraic elimination for Laurent envelopes

The polynomials p and q encode respectively exp(x) times the envelope
and exp(x) times its derivative. At a multiple zero the two trigonometric
terms eliminate to a polynomial with constant term B²+1.
-/

noncomputable section
namespace Shapiro

def RegularEnvelope (R : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℚ, p.eval 0 = 1 ∧ q.eval 0 = -1 ∧ ∀ x : ℝ,
    Real.exp x * R x = p.eval₂ (algebraMap ℚ ℝ) (Real.exp x) ∧
    HasDerivAt R (q.eval₂ (algebraMap ℚ ℝ) (Real.exp x) / Real.exp x) x


namespace EnvelopeAux
open Polynomial ArithmeticAux

/-- The polynomial arising at a multiple root cannot vanish at a transcendental
    real. We work over the subalgebra of real algebraic numbers so that even
    a nonrational algebraic frequency is allowed. -/
theorem elimination {B y : ℝ} (hB : IsAlgebraic ℚ B) (hy : Transcendental ℚ y)
    {p q : Polynomial ℚ} (hp : p.eval 0 = 1) (hq : q.eval 0 = -1) :
    B ^ 2 * (aeval y p) ^ 2 + (aeval y q) ^ 2 ≠ 4 * B ^ 2 * y ^ 2 := by
  let K := Subalgebra.algebraicClosure ℚ ℝ
  let b : K := ⟨B, hB⟩
  let F : Polynomial K :=
    C b ^ 2 * (p.map (algebraMap ℚ K)) ^ 2 + (q.map (algebraMap ℚ K)) ^ 2 -
      4 * C b ^ 2 * X ^ 2
  have he (t : ℝ) : aeval t F =
      B ^ 2 * (aeval t p) ^ 2 + (aeval t q) ^ 2 - 4 * B ^ 2 * t ^ 2 := by
    unfold F
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, aeval_map_algebraMap,
      map_ofNat]
    rfl
  have hp0 : aeval (0 : ℝ) p = 1 := by
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, hp, map_one]
  have hq0 : aeval (0 : ℝ) q = -1 := by
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, hq, map_neg, map_one]
  intro h
  have hf : F = 0 := (transcendental_iff.mp hy.subalgebraAlgebraicClosure) F
    (by rw [he, h, sub_self])
  have hbad := he 0
  rw [hf, map_zero, hp0, hq0] at hbad
  linarith only [hbad, sq_nonneg B]

theorem envelope_value_alg {R : ℝ → ℝ} (hr : RegularEnvelope R) {x : ℝ}
    (hx : IsAlgebraic ℚ (Real.exp x)) : IsAlgebraic ℚ (R x) := by
  obtain ⟨p, _, _, _, hv⟩ := hr
  have he : IsAlgebraic ℚ (aeval (Real.exp x) p) :=
    (Algebra.isAlgebraic_adjoin_singleton_iff.mpr hx) _
      (aeval_mem_adjoin_singleton ℚ (Real.exp x))
  rw [aeval_def, ← (hv x).1] at he
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero x), one_mul] using hx.inv.mul he

theorem phase_alg_of_cos {t : ℝ} (hc : IsAlgebraic ℚ (Real.cos t)) :
    IsAlgebraic ℚ (Complex.exp ((t : ℂ) * Complex.I)) := by
  have hs : IsAlgebraic ℚ (Real.sin t) := by
    apply IsAlgebraic.of_pow (show 0 < (2 : ℕ) by decide)
    rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq t]]
    exact isAlgebraic_one.sub (hc.pow 2)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (lift_alg hc).add ((lift_alg hs).mul algI)

theorem root_exp_transcendental (gs : GelfondSchneider)
    {R : ℝ → ℝ} (hr : RegularEnvelope R) (h0 : |R 0| < 2) {B : ℝ}
    (hb : 0 < B) (hB : IsAlgebraic ℚ B) {x : ℝ} (h : 2 * Real.cos (B * x) - R x = 0) :
    Transcendental ℚ (Real.exp x) := by
  intro he
  have hx : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, Real.cos_zero, mul_one] at h
    exact (abs_lt.mp h0).2.ne (sub_eq_zero.mp h).symm
  have hc : IsAlgebraic ℚ (Real.cos (B * x)) := by
    have ha := envelope_value_alg hr he
    rw [← sub_eq_zero.mp h] at ha
    simpa only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      using algR2.inv.mul ha
  have ha : IsAlgebraic ℚ (Complex.exp (x : ℂ)) := by
    rw [← Complex.ofReal_exp]
    exact lift_alg he
  have hn : Complex.exp (x : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_exp, Complex.ofReal_ne_one, ne_eq, Real.exp_eq_one_iff]
    exact hx
  have hq : ∀ q : ℚ, (B : ℂ) * Complex.I ≠ (q : ℂ) := by
    intro q hq'
    have hi := congrArg Complex.im hq'
    simp [Complex.mul_im] at hi
    exact hb.ne' hi
  apply gs (x : ℂ) ((B : ℂ) * Complex.I) ha hn ((lift_alg hB).mul algI) hq
  rw [show (x : ℂ) * ((B : ℂ) * Complex.I) = ((B * x : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact phase_alg_of_cos hc

end EnvelopeAux

open EnvelopeAux Polynomial

/-- Unconditional simplicity whenever exp x is transcendental and B algebraic. -/
theorem envelope_simple {R : ℝ → ℝ} (hr : RegularEnvelope R) {B : ℝ}
    (hB : IsAlgebraic ℚ B) {x : ℝ} (h : 2 * Real.cos (B * x) - R x = 0)
    (ht : Transcendental ℚ (Real.exp x)) :
    deriv (fun t : ℝ => 2 * Real.cos (B * t) - R t) x ≠ 0 := by
  obtain ⟨p, q, hp, hq, hv⟩ := hr
  obtain ⟨he, hd⟩ := hv x
  intro hbad
  have hd' := (((hasDerivAt_id' x).const_mul B).cos.const_mul 2).sub hd
  change deriv ((fun t => 2 * Real.cos (B * t)) - R) x = 0 at hbad
  rw [hd'.deriv] at hbad
  have hq' : aeval (Real.exp x) q = -2 * B * Real.sin (B * x) * Real.exp x := by
    rw [aeval_def]
    apply (div_eq_iff (Real.exp_ne_zero x)).mp
    linarith only [hbad]
  have hp' : aeval (Real.exp x) p = Real.exp x * (2 * Real.cos (B * x)) := by
    rw [aeval_def, ← he, sub_eq_zero.mp h]
  apply elimination hB ht hp hq
  rw [hp', hq']
  linear_combination 4 * B ^ 2 * (Real.exp x) ^ 2 * Real.sin_sq_add_cos_sq (B * x)

/-- Only Gelfond–Schneider is required for these two conclusions, even for
    arbitrary positive real algebraic B. -/
theorem envelope_arithmetic_real (gs : GelfondSchneider) {R : ℝ → ℝ}
    (hr : RegularEnvelope R) (h0 : |R 0| < 2) {B : ℝ}
    (hb : 0 < B) (hB : IsAlgebraic ℚ B) {x : ℝ} (h : 2 * Real.cos (B * x) - R x = 0) :
    Transcendental ℚ (Real.exp x) ∧
      deriv (fun t : ℝ => 2 * Real.cos (B * t) - R t) x ≠ 0 := by
  have ht := root_exp_transcendental gs hr h0 hb hB h
  exact ⟨ht, envelope_simple hr hB h ht⟩

theorem envelope_arithmetic (gs : GelfondSchneider) {R : ℝ → ℝ}
    (hr : RegularEnvelope R) (h0 : |R 0| < 2) {B : ℕ} (hb : 0 < B) {x : ℝ}
    (h : 2 * Real.cos ((B : ℝ) * x) - R x = 0) :
    Transcendental ℚ (Real.exp x) ∧
      deriv (fun t : ℝ => 2 * Real.cos ((B : ℝ) * t) - R t) x ≠ 0 :=
  envelope_arithmetic_real gs hr h0 (Nat.cast_pos.mpr hb) (isAlgebraic_nat B) h

end Shapiro

end

/- Shapiro/Regular.lean -/

/-! # Every envelope in the three-block induction is a Laurent polynomial -/

noncomputable section
open Polynomial
namespace Shapiro.Blocks

theorem regular_T : RegularEnvelope T := by
  refine ⟨1 + C (1/2) * X^2, -1 + C (1/2) * X^2,
    by simp, by simp, ?_⟩
  intro x
  have hx := (Real.exp_pos x).ne'
  have hder : HasDerivAt T (Real.exp (-x) * (-1) + 1/2 * Real.exp x) x :=
    (hasDerivAt_id' x).neg.exp.add ((Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ))
  norm_num [eval₂_add, eval₂_mul, eval₂_pow, eval₂_neg]
  constructor
  · unfold T
    rw [Real.exp_neg]
    field_simp
  · convert hder using 1
    rw [Real.exp_neg]
    field_simp

theorem regular_perturb {R : ℝ → ℝ} (hr : RegularEnvelope R) (a : ℕ) (c : ℚ) :
    RegularEnvelope (perturb R a c) := by
  obtain ⟨p, q, hp, hq, h⟩ := hr
  refine ⟨p + C c * X^(a+1), q + C (c*a) * X^(a+1),
    by simp [hp], by simp [hq], ?_⟩
  intro x
  have hx := (Real.exp_pos x).ne'
  have hg : HasDerivAt (fun u : ℝ => (c : ℝ) * E a u)
      ((c : ℝ) * (Real.exp ((a : ℝ) * x) * ((a : ℝ) * 1))) x := by
    unfold E
    push_cast
    exact (((hasDerivAt_id' x).const_mul (a : ℝ)).exp.const_mul (c : ℝ))
  have he := (h x).2.add hg
  have hc : algebraMap ℚ ℝ c = (c : ℝ) := by
    rw [← map_ratCast (algebraMap ℚ ℝ) c, Rat.cast_id]
  simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C]
  simp only [map_mul, map_natCast, hc, pow_succ]
  constructor
  · unfold perturb E
    rw [mul_add, (h x).1]
    push_cast
    rw [Real.exp_nat_mul]
    ring
  · have hd : (q.eval₂ (algebraMap ℚ ℝ) (Real.exp x) +
          (c : ℝ) * a * (Real.exp x ^ a * Real.exp x)) / Real.exp x =
        q.eval₂ (algebraMap ℚ ℝ) (Real.exp x) / Real.exp x +
          (c : ℝ) * (Real.exp ((a : ℝ)*x) * ((a : ℝ)*1)) := by
      rw [Real.exp_nat_mul]
      field_simp
    rw [hd]
    exact he

theorem Built.regular {R : ℝ → ℝ} (h : Built R) : RegularEnvelope R := by
  induction h with
  | base => exact regular_T
  | step _ a ha c ih =>
    lift a to ℕ using ha
    exact regular_perturb ih a c

end Shapiro.Blocks

end

/- Shapiro/ManyArithmetic.lean -/

/-!
# Arithmetic for every number of active terms

Lindemann–Weierstrass is used only for the argument x. Gelfond–Schneider is
used for exp x and simplicity. These propositions are explicit hypotheses.
-/

noncomputable section
namespace Shapiro
open Blocks ArithmeticAux

variable {s : ℕ} {v : Fin s → Tone} {B x : ℝ}

theorem synth_transcendental (lw : LindemannWeierstrass)
    (hi : Function.Injective (fun i => (v i).r)) (hB : IsAlgebraic ℚ B)
    (hn : synth v B 0 ≠ 0) (h : synth v B x = 0) : Transcendental ℚ x := by
  intro hx
  have hnx : (x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h0 => hn (h0 ▸ h))
  let u : Fin s → ℂ := fun i => (v i).freq B * (x : ℂ)
  have hinj : Function.Injective u := by
    intro i j he
    have hr := congrArg Complex.re (mul_right_cancel₀ hnx he :
      (v i).freq B = (v j).freq B)
    rw [Tone.real_freq, Tone.real_freq] at hr
    apply hi
    exact_mod_cast hr
  have ha : ∀ i, IsAlgebraic ℚ (u i) := by
    intro i
    have hir : IsAlgebraic ℚ ((v i).r : ℂ) := isAlgebraic_int _
    have him : IsAlgebraic ℚ ((v i).m : ℂ) := isAlgebraic_int _
    exact (hir.add ((algI.mul him).mul (lift_alg hB))).mul (lift_alg hx)
  have hc := lw s u (fun i => ((v i).c : ℂ)) hinj ha (fun i => isAlgebraic_rat ℚ _) h
  apply hn
  unfold synth waveSum
  exact Finset.sum_eq_zero fun i _ => by rw [hc i, zero_mul]

theorem synth_deriv {R : ℝ → ℝ} (hid : Identity v R)
    (h : 2 * Real.cos (B*x) - R x = 0)
    (hd : deriv (fun t : ℝ => 2 * Real.cos (B*t) - R t) x ≠ 0) :
    deriv (synth v B) x ≠ 0 := by
  let G := fun t : ℝ => 2 * Real.cos (B*t) - R t
  have hg : DifferentiableAt ℝ G x := differentiableAt_of_deriv_ne_zero hd
  have hm : DifferentiableAt ℝ (multiplier B) x := by
    have ht : DifferentiableAt ℝ T x := by unfold T; fun_prop
    have hp := ((((hasDerivAt_id' x).const_mul B).ofReal_comp).mul_const Complex.I).cexp
    exact (hp.add ht.hasDerivAt.ofReal_comp).differentiableAt
  have he : synth v B = fun t : ℝ => (G t : ℂ) * multiplier B t := funext (hid B)
  have hd' := (hg.hasDerivAt.ofReal_comp.mul hm.hasDerivAt).deriv
  have hz : G x = 0 := h
  simp only [hz, Complex.ofReal_zero, zero_mul, add_zero] at hd'
  rw [he]
  exact hd'.symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (multiplier_ne_zero _ _)

/-- All the sums constructed by the induction satisfy the arithmetic
conclusion. No transcendence assumption enters the induction itself. -/
theorem arithmetic_synth (lw : LindemannWeierstrass) (gs : GelfondSchneider)
    {R : ℝ → ℝ} (hr : Built R) (h0 : |R 0| < 2)
    (hi : Function.Injective (fun i => (v i).r)) (hid : Identity v R)
    (hb : 0 < B) (hB : IsAlgebraic ℚ B) (h : synth v B x = 0) :
    Transcendental ℚ x ∧ Transcendental ℚ (Real.exp x) ∧ deriv (synth v B) x ≠ 0 := by
  have hn : synth v B 0 ≠ 0 := by
    rw [hid]
    apply mul_ne_zero _ (multiplier_ne_zero _ _)
    rw [Ne, Complex.ofReal_eq_zero, mul_zero, Real.cos_zero, mul_one]
    exact (sub_pos.mpr (abs_lt.mp h0).2).ne'
  have ht := synth_transcendental lw hi hB hn h
  rw [hid, mul_eq_zero, or_iff_left (multiplier_ne_zero _ _), Complex.ofReal_eq_zero] at h
  obtain ⟨he, hd⟩ := envelope_arithmetic_real gs hr.regular h0 hb hB h
  exact ⟨ht, he, synth_deriv hid h hd⟩

theorem many_arithmetic (lw : LindemannWeierstrass) (gs : GelfondSchneider)
    (s : ℕ) (hs : 5 ≤ s) :
    ∃ v : Fin s → Tone, Function.Injective (fun i => (v i).r) ∧ (∀ i, (v i).c ≠ 0) ∧
      (∀ N : ℕ, ∃ k : ℕ, 0 < k ∧ ∃ z : Fin N → ℝ, Function.Injective z ∧
        ∀ i, z i ∈ zerosOn (synth v k) segment) ∧
      ∀ B x : ℝ, 0 < B → IsAlgebraic ℚ B → synth v B x = 0 →
        Transcendental ℚ x ∧ Transcendental ℚ (Real.exp x) ∧ deriv (synth v B) x ≠ 0 := by
  obtain ⟨v, _, R, hv, hR, h0, hid, _, ht⟩ := ready s hs
  refine ⟨v, hv.1, hv.2.1, ?_, fun _ _ => arithmetic_synth lw gs ht h0 hv.1 hid⟩
  intro N
  obtain ⟨k, hk, z, hzi, hz⟩ := oscillation R hR h0 N
  refine ⟨k, hk, z, hzi, ?_⟩
  intro i
  exact ⟨(hz i).1, by rw [hid, (hz i).2, Complex.ofReal_zero, zero_mul]⟩

end Shapiro

end

/- Shapiro/Lattice.lean -/

/-!
# Sampling on an arithmetic progression

The sequence is indexed by all integers. A list of characteristic roots
acts by successive applications of (E - a), where E shifts the index by one.
Schmidt's theorem is an explicit premise only in the final reduction.
-/

noncomputable section
open Polynomial
namespace Shapiro.Lattice

variable {m : ℕ}

/-- The first-order factor E − a. -/
def step (a : ℂ) (u : ℤ → ℂ) (n : ℤ) : ℂ := u (n+1) - a * u n

/-- A monic constant-coefficient recurrence in factored form. -/
def factors (l : List ℂ) (u : ℤ → ℂ) : ℤ → ℂ := l.foldl (fun v a => step a v) u

theorem factors_replicate (a : ℂ) (d : ℕ) (l : List ℂ) (u : ℤ → ℂ) :
    factors (List.replicate d a ++ l) u = factors l ((step a)^[d] u) := by
  induction d generalizing u with
  | zero => simp [factors]
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact ih (step a u)

def modes (s : Finset (Fin m)) (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ s, (p i).eval (n : ℂ) * (a i)^n

/-- Acting by E − a on a term p(n)bⁿ replaces p by this polynomial. -/
def adjust (a b : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  C b * p.comp (X + C 1) - C a * p

theorem adjust_degree (a b : ℂ) (p : Polynomial ℂ) :
    (adjust a b p).natDegree ≤ p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le _ (natDegree_C_mul_le _ _)
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp, natDegree_X_add_C, mul_one])

theorem adjust_top (a b : ℂ) (p : Polynomial ℂ) :
    (adjust a b p).coeff p.natDegree = (b - a) * p.leadingCoeff := by
  have hd : (p.comp (X + C 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hc : (p.comp (X + C 1)).coeff p.natDegree = p.leadingCoeff := by
    rw [← hd, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_X_add_C]
    simp
  rw [adjust, coeff_sub, coeff_C_mul, hc, coeff_C_mul, coeff_natDegree, sub_mul]

theorem adjusted_degree (a b : ℂ) (p : Polynomial ℂ) (d : ℕ) :
    ((adjust a b)^[d] p).natDegree ≤ p.natDegree := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact (adjust_degree _ _ _).trans ih

theorem adjusted_ne_zero {a b : ℂ} (hne : b ≠ a) {p : Polynomial ℂ}
    (hp : p ≠ 0) (d : ℕ) : (adjust a b)^[d] p ≠ 0 := by
  induction d with
  | zero => exact hp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have h := adjust_top a b ((adjust a b)^[d] p)
    intro hz
    rw [hz, coeff_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr hne) (leadingCoeff_ne_zero.mpr ih)) h.symm

theorem adjusted_self (a : ℂ) (d : ℕ) (p : Polynomial ℂ) (hp : p.natDegree < d ∨ p = 0) :
    (adjust a a)^[d] p = 0 := by
  induction d generalizing p with
  | zero => exact hp.resolve_left (Nat.not_lt_zero _)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hp with hp | rfl
    · by_cases hz : adjust a a p = 0
      · exact Or.inr hz
      left
      have hlt := lt_of_le_of_ne (adjust_degree a a p) (by
        intro he
        have h := adjust_top a a p
        rw [← he, coeff_natDegree, sub_self, zero_mul] at h
        exact leadingCoeff_ne_zero.mpr hz h)
      omega
    · right
      simp [adjust]

theorem modes_step (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) (b : ℂ) :
    step b (modes s a p) = modes s a (fun i => adjust b (a i) (p i)) := by
  funext n
  simp only [step, modes, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_add₀ (ha i), zpow_one, adjust, eval_sub, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, eval_C, eval_mul, eval_C, Int.cast_add, Int.cast_one]
  ring

theorem modes_iterate (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) (b : ℂ) (d : ℕ) :
    (step b)^[d] (modes s a p) = modes s a (fun i => (adjust b (a i))^[d] (p i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, modes_step _ ha]
    simp only [Function.iterate_succ_apply']

theorem remove_mode {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s)
    {a : Fin m → ℂ} (ha : ∀ j, a j ≠ 0) (p : Fin m → Polynomial ℂ) :
    (step (a i))^[(p i).natDegree+1] (modes (insert i s) a p) =
      modes s a (fun j => (adjust (a i) (a j))^[(p i).natDegree+1] (p j)) := by
  rw [modes_iterate _ ha]
  funext n
  unfold modes
  rw [Finset.sum_insert hi]
  simp [adjusted_self (a i) ((p i).natDegree+1) (p i) (Or.inl (Nat.lt_succ_self _))]

/-- Distinct nonzero bases give independent modes, even for polynomial multipliers. -/
theorem modes_independent (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (hi : Function.Injective a) (p : Fin m → Polynomial ℂ) (h : modes s a p = 0) :
    ∀ i ∈ s, p i = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s his ih =>
    have h₀ (d : ℕ) : (step (a i))^[d] 0 = 0 := by
      induction d with
      | zero => rfl
      | succ d hd =>
        rw [Function.iterate_succ_apply', hd]
        funext n
        simp [step]
    have hz := remove_mode his ha p
    rw [h, h₀] at hz
    have hrest (j : Fin m) (hj : j ∈ s) : p j = 0 := by
      by_contra hne
      exact adjusted_ne_zero (hi.ne (ne_of_mem_of_not_mem hj his)) hne _ (ih _ hz.symm j hj)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono
      rintro _ ⟨n, rfl⟩
      have hx := congrFun h n
      have he : modes s a p n = 0 := Finset.sum_eq_zero (fun k hk => by simp [hrest k hk])
      unfold modes at hx he
      rw [Finset.sum_insert his, he, add_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_right (zpow_ne_zero _ (ha _))
    · exact hrest j hj

/-- The order is at most the sum of degree plus one over all the modes. -/
theorem modes_recurrence (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) :
    ∃ l : List ℂ, l.length ≤ ∑ i ∈ s, ((p i).natDegree + 1) ∧
      (∀ b ∈ l, ∃ i, b = a i) ∧ factors l (modes s a p) = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨[], by simp, by simp, ?_⟩
    funext n
    simp [modes, factors]
  | @insert i s his ih =>
    let d := (p i).natDegree + 1
    obtain ⟨l, hl, hm, hz⟩ := ih (fun j => (adjust (a i) (a j))^[d] (p j))
    refine ⟨List.replicate d (a i) ++ l, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, Finset.sum_insert his]
      exact Nat.add_le_add_left (hl.trans (Finset.sum_le_sum
        (fun j _ => Nat.add_le_add_right (adjusted_degree _ _ _ _) _))) d
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨i, (List.mem_replicate.mp hb).2⟩
      · exact hm _ hb
    · rw [factors_replicate, show d = (p i).natDegree + 1 from rfl, remove_mode his ha]
      exact hz

/-- General polynomial multipliers are allowed, including repeated characteristic roots. -/
def exponentialPolynomial (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (x : ℝ) : ℂ :=
  ∑ i, (p i).eval (x : ℂ) * wave (a i) x

def gridBase (a : ℂ) (t : ℝ) := Complex.exp (a * (t : ℂ))

def gridPoly (a : ℂ) (p : Polynomial ℂ) (b t : ℝ) : Polynomial ℂ :=
  C (wave a b) * p.comp (C (b : ℂ) + C (t : ℂ) * X)

def sampled (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (b t : ℝ) (n : ℤ) : ℂ :=
  exponentialPolynomial a p (b + (n : ℝ) * t)

theorem sampled_eq (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (b t : ℝ) :
    sampled a p b t = modes Finset.univ (fun i => gridBase (a i) t)
      (fun i => gridPoly (a i) (p i) b t) := by
  funext n
  unfold sampled exponentialPolynomial modes
  apply Finset.sum_congr rfl
  intro i _
  simp only [gridBase, gridPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    wave, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul]
  rw [show a i * ((b : ℂ) + n * t) = a i * b + (n : ℂ) * (a i * t) by ring,
      Complex.exp_add, mul_comm (n : ℂ) (t : ℂ)]
  ring

theorem gridPoly_degree (a : ℂ) (p : Polynomial ℂ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    (gridPoly a p b t).natDegree = p.natDegree := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [gridPoly, natDegree_C_mul (show wave a b ≠ 0 from Complex.exp_ne_zero _),
      natDegree_comp, natDegree_C_add, natDegree_C_mul_X _ ht', mul_one]

theorem gridPoly_ne_zero (a : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0)
    (b : ℝ) {t : ℝ} (ht : 0 < t) : gridPoly a p b t ≠ 0 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold gridPoly
  apply mul_ne_zero
  · exact fun hz => Complex.exp_ne_zero _ (C_eq_zero.mp hz)
  · intro hz
    have he := ((comp_eq_zero_iff.mp hz).resolve_left hp).2
    have hh := congrArg natDegree he
    rw [natDegree_C_add, natDegree_C_mul_X _ ht', natDegree_C] at hh
    contradiction

theorem gridBase_norm_injective {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun i => ‖gridBase (a i) t‖) := by
  intro i j h
  simp only [gridBase, Complex.norm_exp_eq_iff_re_eq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h
  exact hr (mul_right_cancel₀ ht.ne' h)

theorem gridBase_injective {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun i => gridBase (a i) t) :=
  fun _ _ h => gridBase_norm_injective hr ht (congrArg norm h)

theorem gridBase_no_torsion {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t)
    {i j : Fin m} (hij : i ≠ j) (d : ℕ) (hd : 0 < d) :
    (gridBase (a i) t / gridBase (a j) t)^d ≠ 1 := by
  intro he
  have h := Complex.norm_eq_one_of_pow_eq_one he hd.ne'
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (show gridBase (a j) t ≠ 0 from
    Complex.exp_ne_zero _))] at h
  exact hij (gridBase_norm_injective hr ht h)

def Nondegenerate (l : List ℂ) : Prop :=
  (∀ z ∈ l, z ≠ 0) ∧ ∀ z ∈ l, ∀ w ∈ l, z ≠ w → ∀ d : ℕ, 0 < d → (z / w)^d ≠ 1

/-- The full reduction to a nonzero, nondegenerate bilateral recurrence.
The polynomial coefficients of the original function need not be constant. -/
theorem sampling_recurrence {a : Fin m → ℂ} {p : Fin m → Polynomial ℂ}
    (hr : Function.Injective (fun i => (a i).re)) (hp : ∃ i, p i ≠ 0)
    (b : ℝ) {t : ℝ} (ht : 0 < t) :
    sampled a p b t ≠ 0 ∧ ∃ l : List ℂ, l.length ≤ ∑ i, ((p i).natDegree + 1) ∧
      Nondegenerate l ∧ factors l (sampled a p b t) = 0 := by
  rw [sampled_eq]
  have hn (i : Fin m) : gridBase (a i) t ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hp
    exact gridPoly_ne_zero (a i) hi b ht
      (modes_independent _ hn (gridBase_injective hr ht) _ h i (Finset.mem_univ i))
  · obtain ⟨l, hl, hm, hz⟩ := modes_recurrence Finset.univ hn
      (fun i => gridPoly (a i) (p i) b t)
    refine ⟨l, ?_, ⟨?_, ?_⟩, hz⟩
    · simpa only [gridPoly_degree _ _ _ ht] using hl
    · intro z h
      obtain ⟨i, rfl⟩ := hm z h
      exact hn i
    · intro z h w h' hne
      obtain ⟨i, rfl⟩ := hm z h
      obtain ⟨j, rfl⟩ := hm w h'
      exact gridBase_no_torsion hr ht (i := i) (j := j) (fun he => hne (by rw [he]))

/-- The order-only zero bound for nondegenerate recurrence sequences.
This is the form of Schmidt's external result used below. -/
def SchmidtBound : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ l : List ℂ, l.length ≤ k → Nondegenerate l →
    ∀ u : ℤ → ℂ, u ≠ 0 → factors l u = 0 →
      {n : ℤ | u n = 0}.Finite ∧ {n : ℤ | u n = 0}.ncard ≤ M

/-- Uniformity in the offset and the positive spacing of the progression. -/
theorem grid_zero_bound (hSchmidt : SchmidtBound) (k : ℕ) :
    ∃ M : ℕ, ∀ (r : ℕ) (a : Fin r → ℂ) (p : Fin r → Polynomial ℂ),
      Function.Injective (fun i => (a i).re) → (∃ i, p i ≠ 0) →
      (∑ i, ((p i).natDegree + 1)) ≤ k → ∀ b t : ℝ, 0 < t →
      let J := Set.range (fun n : ℤ => b + (n : ℝ) * t)
      {x ∈ J | exponentialPolynomial a p x = 0}.Finite ∧
        {x ∈ J | exponentialPolynomial a p x = 0}.ncard ≤ M := by
  obtain ⟨M, hM⟩ := hSchmidt k
  refine ⟨M, ?_⟩
  intro r a p hr hp hk b t ht
  obtain ⟨hn, l, hl, hnd, hz⟩ := sampling_recurrence hr hp b ht
  obtain ⟨hf, hle⟩ := hM l (hl.trans hk) hnd _ hn hz
  let φ := fun n : ℤ => b + (n : ℝ) * t
  have he : {x ∈ Set.range φ | exponentialPolynomial a p x = 0} =
      φ '' {n : ℤ | sampled a p b t n = 0} := by
    ext x
    constructor
    · rintro ⟨⟨n, rfl⟩, hx⟩
      exact ⟨n, hx, rfl⟩
    · rintro ⟨n, hn', rfl⟩
      exact ⟨⟨n, rfl⟩, hn'⟩
  dsimp only
  rw [he]
  exact ⟨hf.image φ, (Set.ncard_image_le hf).trans hle⟩

end Shapiro.Lattice

end

/- Shapiro/SmallOrder.lean -/

/-!
# Two active characteristic roots and the third-order example

The explicit example and the two-term zero bound are taken from the
We-Solve contribution by gavenren (issue 35) cited in the paper.
-/

noncomputable section

namespace Shapiro
open Polynomial Real Set
open scoped ContDiff ComplexConjugate

namespace ThirdOrder

def z : ℂ := (Real.log 2 : ℂ) + (π : ℂ) * Complex.I

def rate : ℂ := 2/3 * z

def exponential (x : ℝ) : ℂ := Complex.exp (rate * ((x : ℂ) - 1))

def y (x : ℝ) : ℂ := (x : ℂ) - exponential x

def p : ℂ[X] := X^2 * (X - C rate)

theorem rate_re_pos : 0 < rate.re := by
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rw [rate, show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp only [z,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (by norm_num) h

theorem monic : p.Monic := (monic_X_pow _).mul (monic_X_sub_C _)

theorem degree : p.natDegree = 3 := by
  unfold p
  rw [natDegree_mul (monic_X_pow _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_pow, natDegree_X_sub_C]

theorem adm : admissible p := by
  have hr (u : ℂ) : p.eval u = 0 ↔ u = 0 ∨ u = rate := by
    simp [p, mul_eq_zero, sub_eq_zero]
  intro u v hu hv huv
  rcases (hr u).mp hu with rfl | rfl <;> rcases (hr v).mp hv with rfl | rfl
  · rfl
  · exact (rate_re_pos.ne huv).elim
  · exact (rate_re_pos.ne' huv).elim
  · rfl

theorem smooth : ContDiff ℝ ∞ y := by
  have ho : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ho.sub (contDiff_const.mul (ho.sub contDiff_const)).cexp

theorem y_ne : y ≠ 0 := by
  intro h
  have hx := congrFun h 0
  simp [y, exponential, Complex.exp_ne_zero] at hx

theorem exp_deriv (x : ℝ) : HasDerivAt exponential (rate * exponential x) x := by
  rw [mul_comm]
  simpa only [exponential, mul_one]
    using (((hasDerivAt_id' (x : ℂ)).sub_const 1).const_mul rate).cexp.comp_ofReal

theorem first : deriv y = fun x => 1 - rate * exponential x := by
  funext x
  exact (((hasDerivAt_id' x).ofReal_comp.sub (exp_deriv x)).deriv.trans
    (by rw [Complex.ofReal_one]))

theorem second : deriv (deriv y) = fun x => -(rate * (rate * exponential x)) := by
  rw [first]
  funext x
  exact (((exp_deriv x).const_mul rate).const_sub 1).deriv

theorem third : deriv (deriv (deriv y)) = fun x => -(rate * (rate * (rate * exponential x))) := by
  rw [second]
  funext x
  exact (((exp_deriv x).const_mul rate).const_mul rate).neg.deriv

theorem solves (x : ℝ) : ode p y x = 0 := by
  have hp : p = X^3 - C rate * X^2 := by unfold p; ring
  rw [ode, degree, hp]
  norm_num [Finset.sum_range_succ, coeff_sub, coeff_X_pow, coeff_C_mul,
    iteratedDeriv_succ, iteratedDeriv_one, second, third]
  rw [(exp_deriv x).deriv]
  ring

theorem exp_z : Complex.exp z = -2 := by
  rw [z, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

theorem left_zero : y (-1/2) = 0 := by
  unfold y exponential rate
  push_cast
  rw [show 2/3 * z * (-1/2-1) = -z by ring, Complex.exp_neg, exp_z]
  norm_num

theorem middle_zero : y 1 = 0 := by simp [y,exponential]

theorem right_zero : y 4 = 0 := by
  unfold y exponential rate
  push_cast
  rw [show 2/3 * z * (4-1) = z + z by ring, Complex.exp_add, exp_z]
  norm_num

end ThirdOrder

/-- A third-order equation with three explicit distinct real zeros. -/
theorem third_order_example :
    ThirdOrder.p.Monic ∧ ThirdOrder.p.natDegree = 3 ∧ admissible ThirdOrder.p ∧
    ContDiff ℝ ∞ ThirdOrder.y ∧ ThirdOrder.y ≠ 0 ∧ (∀ x, ode ThirdOrder.p ThirdOrder.y x = 0) ∧
    ThirdOrder.y (-1/2) = 0 ∧ ThirdOrder.y 1 = 0 ∧ ThirdOrder.y 4 = 0 :=
  ⟨ThirdOrder.monic, ThirdOrder.degree, ThirdOrder.adm, ThirdOrder.smooth,
    ThirdOrder.y_ne, ThirdOrder.solves, ThirdOrder.left_zero,
    ThirdOrder.middle_zero, ThirdOrder.right_zero⟩

namespace TwoTermAux

/-- Multiplying a complex polynomial by its coefficientwise conjugate
represents the squared modulus at each real argument. -/
def sqpoly (q : ℂ[X]) : ℂ[X] := q * q.map (starRingEnd ℂ)

theorem sqpoly_eval (q : ℂ[X]) (x : ℝ) :
    (sqpoly q).eval (x : ℂ) = ((‖q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have he := eval₂_at_apply (p := q) (starRingEnd ℂ) (x : ℂ)
  rw [Complex.conj_ofReal] at he
  rw [sqpoly, eval_mul, eval_map, he, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sqpoly_ne {q : ℂ[X]} (hq : q ≠ 0) : sqpoly q ≠ 0 :=
  mul_ne_zero hq ((Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hq)

theorem sqpoly_degree (q : ℂ[X]) : (sqpoly q).natDegree ≤ 2 * q.natDegree := by
  rw [sqpoly, two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_map_le _)

def realValued (q : ℂ[X]) : Prop :=
  ∀ x : ℝ, (((q.eval (x : ℂ)).re : ℝ) : ℂ) = q.eval (x : ℂ)

theorem sqpoly_real (q : ℂ[X]) : realValued (sqpoly q) := by
  intro x
  rw [sqpoly_eval, Complex.ofReal_re]

theorem real_derivative {q : ℂ[X]} (hq : realValued q) : realValued q.derivative := by
  intro x
  have he := ((q.hasDerivAt (x : ℂ)).real_of_complex).ofReal_comp
  rw [show (fun t : ℝ => (((q.eval (t : ℂ)).re : ℝ) : ℂ)) = fun t : ℝ => q.eval (t : ℂ) from funext hq] at he
  exact he.unique (q.hasDerivAt (x : ℂ)).comp_ofReal

def step (c : ℝ) (q : ℂ[X]) : ℂ[X] := q.derivative + C (c : ℂ) * q

theorem step_eval (c : ℝ) (q : ℂ[X]) (x : ℝ) :
    ((step c q).eval (x : ℂ)).re = (q.derivative.eval (x : ℂ)).re + c * (q.eval (x : ℂ)).re := by
  rw [step, eval_add, eval_mul, eval_C, Complex.add_re, Complex.re_ofReal_mul]

theorem step_real {q : ℂ[X]} (c : ℝ) (hq : realValued q) : realValued (step c q) := by
  intro x
  rw [step_eval, Complex.ofReal_add, Complex.ofReal_mul, real_derivative hq x, hq x]
  rw [step, eval_add, eval_mul, eval_C]

theorem step_ne {c : ℝ} {q : ℂ[X]} (hc : c ≠ 0) (hq : q ≠ 0) : step c q ≠ 0 := by
  intro he
  have ht := congrArg (fun p : ℂ[X] => p.coeff q.natDegree) he
  change (step c q).coeff q.natDegree = (0 : ℂ[X]).coeff q.natDegree at ht
  rw [step, coeff_add, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add,
    coeff_C_mul, coeff_natDegree, coeff_zero] at ht
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (leadingCoeff_ne_zero.mpr hq) ht

theorem step_degree (c : ℝ) (q : ℂ[X]) : (step c q).natDegree ≤ q.natDegree :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) (natDegree_C_mul_le _ _))

def aux (p q : ℂ[X]) (c x : ℝ) : ℝ :=
  (p.eval (x : ℂ)).re - (q.eval (x : ℂ)).re * exp (c*x)

theorem aux_deriv (p q : ℂ[X]) (c x : ℝ) :
    HasDerivAt (aux p q c) (aux p.derivative (step c q) c x) x := by
  have hd := (p.hasDerivAt (x : ℂ)).real_of_complex.sub
    ((q.hasDerivAt (x : ℂ)).real_of_complex.mul ((hasDerivAt_id' x).const_mul c).exp)
  convert hd using 1
  rw [aux, step_eval]
  ring

theorem of_finset_bound {S : Set ℝ} {k : ℕ}
    (h : ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ S → s.card ≤ k) :
    S.Finite ∧ S.ncard ≤ k := by
  have hf : S.Finite := by
    by_contra hn
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn (k+1)
    have hh := h s hs
    omega
  refine ⟨hf, ?_⟩
  rw [ncard_eq_toFinset_card _ hf]
  exact h _ (fun _ hx => hf.mem_toFinset.mp hx)

theorem aux_bound {c : ℝ} (hc : c ≠ 0) (n : ℕ) {p q : ℂ[X]}
    (hp : Polynomial.derivative^[n] p = 0) (hq : q ≠ 0) (hqr : realValued q) :
    {x | aux p q c x = 0}.Finite ∧ {x | aux p q c x = 0}.ncard ≤ q.natDegree + n := by
  classical
  induction n generalizing p q with
  | zero =>
    change p = 0 at hp
    subst p
    apply of_finset_bound
    intro s hs
    have hsub : s ⊆ q.roots.toFinset.image Complex.re := by
      intro x hx
      have hh : aux 0 q c x = 0 := hs hx
      rw [aux, eval_zero, Complex.zero_re, zero_sub, neg_eq_zero] at hh
      have hq0 := (mul_eq_zero.mp hh).resolve_right (Real.exp_pos _).ne'
      apply Finset.mem_image.mpr
      refine ⟨(x : ℂ), ?_, Complex.ofReal_re x⟩
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot, ← hqr x, hq0, Complex.ofReal_zero]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (card_roots' q)))
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hp
    obtain ⟨hf,hn⟩ := ih hp (step_ne hc hq) (step_real c hqr)
    apply of_finset_bound
    intro s hs
    have hle : s.card ≤ hf.toFinset.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hcont : Continuous (aux p q c) :=
        continuous_iff_continuousAt.mpr fun t => (aux_deriv p q c t).continuousAt
      have hx' : aux p q c x = 0 := hs hx
      have hy' : aux p q c y = 0 := hs hy
      obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hxy hcont.continuousOn (hx'.trans hy'.symm)
      rw [(aux_deriv p q c z).deriv] at he
      exact ⟨z,hf.mem_toFinset.mpr he,hz⟩
    rw [ncard_eq_toFinset_card _ hf] at hn
    have hd := step_degree c q
    omega

end TwoTermAux

/-- The two-term solution with arbitrary polynomial coefficients. -/
def twoExp (p q : ℂ[X]) (a b : ℂ) (x : ℝ) : ℂ :=
  p.eval (x : ℂ) * wave a x + q.eval (x : ℂ) * wave b x

/-- Taking the squared modulus removes all oscillation. -/
theorem two_term_modulus {p q : ℂ[X]} {a b : ℂ} {x : ℝ}
    (hx : twoExp p q a b x = 0) :
    ‖p.eval (x : ℂ)‖^2 - ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0 := by
  unfold twoExp wave at hx
  have he := congrArg norm (eq_neg_of_add_eq_zero_left hx)
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_zero, sub_zero, sub_zero] at he
  have h : ‖p.eval (x : ℂ)‖ = ‖q.eval (x : ℂ)‖ * exp ((b.re-a.re)*x) := by
    apply mul_right_cancel₀ (Real.exp_pos (a.re*x)).ne'
    rw [he, mul_assoc, ← Real.exp_add, show (b.re-a.re)*x + a.re*x = b.re*x by ring]
  rw [h, mul_pow, sq (exp _), ← Real.exp_add,
      show (b.re-a.re)*x + (b.re-a.re)*x = 2*(b.re-a.re)*x by ring, sub_self]

open TwoTermAux

/-- Section 6. The real modulus equation itself has at most 2k-3 zeros. -/
theorem modulus_bound {p q : ℂ[X]} {a b : ℂ} {k : ℕ} (hq : q ≠ 0)
    (hab : a.re ≠ b.re) (hk : (p.natDegree+1) + (q.natDegree+1) ≤ k) :
    let S := {x : ℝ | ‖p.eval (x : ℂ)‖^2 -
      ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0}
    S.Finite ∧ S.ncard ≤ 2*k-3 := by
  let c := 2 * (b.re-a.re)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm)
  have h := aux_bound (c := c) hc ((sqpoly p).natDegree+1)
    (p := sqpoly p) (iterate_derivative_eq_zero (Nat.lt_succ_self _))
    (sqpoly_ne hq) (sqpoly_real q)
  simp only [aux, sqpoly_eval, Complex.ofReal_re, c] at h
  exact ⟨h.1, h.2.trans (by have hp' := sqpoly_degree p; have hq' := sqpoly_degree q; omega)⟩

/-- Section 6. Every solution with two active exponents has at most 2k-3
distinct real zeros. The first polynomial is allowed to be zero as well. -/
theorem two_term_bound {p q : ℂ[X]} {a b : ℂ} {k : ℕ} (hq : q ≠ 0)
    (hab : a.re ≠ b.re) (hk : (p.natDegree+1) + (q.natDegree+1) ≤ k) :
    {x | twoExp p q a b x = 0}.Finite ∧ {x | twoExp p q a b x = 0}.ncard ≤ 2*k-3 := by
  have h := modulus_bound hq hab hk
  have hsub : {x | twoExp p q a b x = 0} ⊆
      {x : ℝ | ‖p.eval (x : ℂ)‖^2 - ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0} :=
    fun _ hx => two_term_modulus hx
  exact ⟨h.1.subset hsub, (Set.ncard_le_ncard hsub h.1).trans h.2⟩

/-- With one active exponent only the polynomial can vanish. -/
theorem one_term_bound {p : ℂ[X]} (a : ℂ) {k : ℕ} (hp : p ≠ 0)
    (hk : p.natDegree+1 ≤ k) :
    let S := {x : ℝ | p.eval (x : ℂ) * wave a x = 0}
    S.Finite ∧ S.ncard ≤ k-1 := by
  classical
  apply of_finset_bound
  intro s hs
  have hsub : s ⊆ p.roots.toFinset.image Complex.re := by
    intro x hx
    have he : p.eval (x : ℂ) * wave a x = 0 := hs hx
    apply Finset.mem_image.mpr
    refine ⟨(x : ℂ), ?_, Complex.ofReal_re x⟩
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans (by omega))))

/-- The displayed third-order example attains the two-term bound. -/
theorem third_order_exact :
    {x | ThirdOrder.y x = 0}.Finite ∧ {x | ThirdOrder.y x = 0}.ncard = 3 := by
  classical
  let q : ℂ[X] := C (-(Complex.exp (-ThirdOrder.rate)))
  have hq : q ≠ 0 := by simp [q, Complex.exp_ne_zero]
  have hab : (0 : ℂ).re ≠ ThirdOrder.rate.re := ThirdOrder.rate_re_pos.ne
  have he : ThirdOrder.y = twoExp X q 0 ThirdOrder.rate := by
    funext x
    unfold ThirdOrder.y ThirdOrder.exponential twoExp q wave
    rw [eval_X,eval_C,zero_mul, Complex.exp_zero, mul_one, neg_mul, ← Complex.exp_add,
      show -ThirdOrder.rate + ThirdOrder.rate * (x : ℂ) = ThirdOrder.rate * ((x : ℂ) - 1) by ring,
      sub_eq_add_neg]
  have h := two_term_bound (p := X) (k := 3) hq hab (by simp [q])
  rw [← he] at h
  refine ⟨h.1, le_antisymm h.2 ?_⟩
  let s : Finset ℝ := {-1/2, 1, 4}
  have hs : (↑s : Set ℝ) ⊆ {x | ThirdOrder.y x = 0} := by
    intro x hx
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ThirdOrder.left_zero
    · exact ThirdOrder.middle_zero
    · exact ThirdOrder.right_zero
  have hc : s.card = 3 := by norm_num [s]
  have hle := Set.ncard_le_ncard hs h.1
  simpa only [Set.ncard_coe_finset, hc] using hle

end Shapiro

end

/- Shapiro/LowOrders.lean -/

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

end

/-!
Inspect the mathematical propositions and reject every non-standard axiom in the
transitive dependencies of public Shapiro declarations. External mathematical
inputs to conditional results are arguments in their types, not new axioms.
-/

#print Shapiro.UniformBound
#check Shapiro.formula
#check Shapiro.explicit_counterexample
#check Shapiro.five_term_counterexample
#check Shapiro.no_uniform_bound
#check Shapiro.shapiro_conjecture_false
#check Shapiro.exactly_s_terms
#check Shapiro.interval_estimate_f
#check Shapiro.interval_estimate_mult
#check Shapiro.sharp_error
#check Shapiro.zero_spectral_limit
#print Shapiro.StripBoundFive
#print Shapiro.LindemannWeierstrass
#print Shapiro.GelfondSchneider
#print Shapiro.Lattice.SchmidtBound
#check Shapiro.extremal_limits
#check Shapiro.arithmetic_f
#check Shapiro.many_arithmetic
#check Shapiro.Lattice.grid_zero_bound

#print axioms Shapiro.explicit_counterexample
#print axioms Shapiro.five_term_counterexample
#print axioms Shapiro.no_uniform_bound
#print axioms Shapiro.shapiro_conjecture_false
#print axioms Shapiro.exactly_s_terms
#print axioms Shapiro.interval_estimate_f
#print axioms Shapiro.interval_estimate_mult
#print axioms Shapiro.rootOrder_spec
#print axioms Shapiro.sharp_error_closed
#print axioms Shapiro.distribution_limit
#print axioms Shapiro.distribution_limit_mult
#print axioms Shapiro.zero_spectral_limit
#print axioms Shapiro.zero_spectral_limit_mult
#print axioms Shapiro.extremal_limits
#print axioms Shapiro.arithmetic_f
#print axioms Shapiro.many_arithmetic
#print axioms Shapiro.Lattice.sampling_recurrence
#print axioms Shapiro.Lattice.grid_zero_bound
#print axioms Shapiro.third_order_example
#print axioms Shapiro.third_order_exact
#print axioms Shapiro.two_term_bound
#print axioms Shapiro.M_one
#print axioms Shapiro.M_two

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`Shapiro).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No Shapiro declarations found"
  let visit : CollectAxioms.M Unit := do
    for n in names do
      CollectAxioms.collect n
  let (_, state) := (visit.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom: {ax}"
  logInfo m!"AUDIT PASS. Checked {names.size} declarations in Shapiro. Axioms: {state.axioms}."
