/-
Shapiro real-zero problem. Lean 4.24.0 and Mathlib v4.24.0.
Standalone source. Only Lean and Mathlib are imported. The main theorem is
Shapiro.no_uniform_bound. See Shapiro.explicit_counterexample for the full statement.
This file proves the main counterexample without any auxiliary mathematical premises.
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

#print Shapiro.UniformBound
#check Shapiro.formula
#check Shapiro.explicit_counterexample
#check Shapiro.five_term_counterexample
#check Shapiro.no_uniform_bound
#check Shapiro.shapiro_conjecture_false
#print axioms Shapiro.explicit_counterexample
#print axioms Shapiro.five_term_counterexample
#print axioms Shapiro.no_uniform_bound
#print axioms Shapiro.shapiro_conjecture_false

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
