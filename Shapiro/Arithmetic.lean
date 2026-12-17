import Shapiro.Exact
import Shapiro.Factor
import Mathlib.RingTheory.Algebraic.Integral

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
