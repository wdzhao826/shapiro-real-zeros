import Shapiro.Arithmetic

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
