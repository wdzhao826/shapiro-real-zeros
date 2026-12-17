import Shapiro.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots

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
