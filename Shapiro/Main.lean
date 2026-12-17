import Shapiro.Factor
import Shapiro.Exact
import Shapiro.ODE
import Mathlib.Data.Set.Card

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
