import Shapiro.Terms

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
