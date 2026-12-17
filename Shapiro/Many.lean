import Shapiro.Seeds
import Shapiro.Oscillation
import Shapiro.Main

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
