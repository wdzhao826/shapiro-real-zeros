import Shapiro.Main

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
