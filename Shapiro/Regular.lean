import Shapiro.Terms
import Shapiro.Envelope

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
