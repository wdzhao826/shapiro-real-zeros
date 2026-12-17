import Shapiro.Many
import Shapiro.Regular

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

