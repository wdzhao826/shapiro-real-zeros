import Shapiro.ODE
import Shapiro.Factor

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
