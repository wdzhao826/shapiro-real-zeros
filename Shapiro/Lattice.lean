import Shapiro.ODE
import Mathlib.Data.Set.Card

/-!
# Sampling on an arithmetic progression

The sequence is indexed by all integers. A list of characteristic roots
acts by successive applications of (E - a), where E shifts the index by one.
Schmidt's theorem is an explicit premise only in the final reduction.
-/

noncomputable section
open Polynomial
namespace Shapiro.Lattice

variable {m : ℕ}

/-- The first-order factor E − a. -/
def step (a : ℂ) (u : ℤ → ℂ) (n : ℤ) : ℂ := u (n+1) - a * u n

/-- A monic constant-coefficient recurrence in factored form. -/
def factors (l : List ℂ) (u : ℤ → ℂ) : ℤ → ℂ := l.foldl (fun v a => step a v) u

theorem factors_replicate (a : ℂ) (d : ℕ) (l : List ℂ) (u : ℤ → ℂ) :
    factors (List.replicate d a ++ l) u = factors l ((step a)^[d] u) := by
  induction d generalizing u with
  | zero => simp [factors]
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply]
    exact ih (step a u)

def modes (s : Finset (Fin m)) (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ s, (p i).eval (n : ℂ) * (a i)^n

/-- Acting by E − a on a term p(n)bⁿ replaces p by this polynomial. -/
def adjust (a b : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  C b * p.comp (X + C 1) - C a * p

theorem adjust_degree (a b : ℂ) (p : Polynomial ℂ) :
    (adjust a b p).natDegree ≤ p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le _ (natDegree_C_mul_le _ _)
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp, natDegree_X_add_C, mul_one])

theorem adjust_top (a b : ℂ) (p : Polynomial ℂ) :
    (adjust a b p).coeff p.natDegree = (b - a) * p.leadingCoeff := by
  have hd : (p.comp (X + C 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hc : (p.comp (X + C 1)).coeff p.natDegree = p.leadingCoeff := by
    rw [← hd, coeff_natDegree, leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_X_add_C]
    simp
  rw [adjust, coeff_sub, coeff_C_mul, hc, coeff_C_mul, coeff_natDegree, sub_mul]

theorem adjusted_degree (a b : ℂ) (p : Polynomial ℂ) (d : ℕ) :
    ((adjust a b)^[d] p).natDegree ≤ p.natDegree := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact (adjust_degree _ _ _).trans ih

theorem adjusted_ne_zero {a b : ℂ} (hne : b ≠ a) {p : Polynomial ℂ}
    (hp : p ≠ 0) (d : ℕ) : (adjust a b)^[d] p ≠ 0 := by
  induction d with
  | zero => exact hp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have h := adjust_top a b ((adjust a b)^[d] p)
    intro hz
    rw [hz, coeff_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr hne) (leadingCoeff_ne_zero.mpr ih)) h.symm

theorem adjusted_self (a : ℂ) (d : ℕ) (p : Polynomial ℂ) (hp : p.natDegree < d ∨ p = 0) :
    (adjust a a)^[d] p = 0 := by
  induction d generalizing p with
  | zero => exact hp.resolve_left (Nat.not_lt_zero _)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hp with hp | rfl
    · by_cases hz : adjust a a p = 0
      · exact Or.inr hz
      left
      have hlt := lt_of_le_of_ne (adjust_degree a a p) (by
        intro he
        have h := adjust_top a a p
        rw [← he, coeff_natDegree, sub_self, zero_mul] at h
        exact leadingCoeff_ne_zero.mpr hz h)
      omega
    · right
      simp [adjust]

theorem modes_step (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) (b : ℂ) :
    step b (modes s a p) = modes s a (fun i => adjust b (a i) (p i)) := by
  funext n
  simp only [step, modes, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [zpow_add₀ (ha i), zpow_one, adjust, eval_sub, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, eval_C, eval_mul, eval_C, Int.cast_add, Int.cast_one]
  ring

theorem modes_iterate (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) (b : ℂ) (d : ℕ) :
    (step b)^[d] (modes s a p) = modes s a (fun i => (adjust b (a i))^[d] (p i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, modes_step _ ha]
    simp only [Function.iterate_succ_apply']

theorem remove_mode {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s)
    {a : Fin m → ℂ} (ha : ∀ j, a j ≠ 0) (p : Fin m → Polynomial ℂ) :
    (step (a i))^[(p i).natDegree+1] (modes (insert i s) a p) =
      modes s a (fun j => (adjust (a i) (a j))^[(p i).natDegree+1] (p j)) := by
  rw [modes_iterate _ ha]
  funext n
  unfold modes
  rw [Finset.sum_insert hi]
  simp [adjusted_self (a i) ((p i).natDegree+1) (p i) (Or.inl (Nat.lt_succ_self _))]

/-- Distinct nonzero bases give independent modes, even for polynomial multipliers. -/
theorem modes_independent (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (hi : Function.Injective a) (p : Fin m → Polynomial ℂ) (h : modes s a p = 0) :
    ∀ i ∈ s, p i = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s his ih =>
    have h₀ (d : ℕ) : (step (a i))^[d] 0 = 0 := by
      induction d with
      | zero => rfl
      | succ d hd =>
        rw [Function.iterate_succ_apply', hd]
        funext n
        simp [step]
    have hz := remove_mode his ha p
    rw [h, h₀] at hz
    have hrest (j : Fin m) (hj : j ∈ s) : p j = 0 := by
      by_contra hne
      exact adjusted_ne_zero (hi.ne (ne_of_mem_of_not_mem hj his)) hne _ (ih _ hz.symm j hj)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono
      rintro _ ⟨n, rfl⟩
      have hx := congrFun h n
      have he : modes s a p n = 0 := Finset.sum_eq_zero (fun k hk => by simp [hrest k hk])
      unfold modes at hx he
      rw [Finset.sum_insert his, he, add_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_right (zpow_ne_zero _ (ha _))
    · exact hrest j hj

/-- The order is at most the sum of degree plus one over all the modes. -/
theorem modes_recurrence (s : Finset (Fin m)) {a : Fin m → ℂ} (ha : ∀ i, a i ≠ 0)
    (p : Fin m → Polynomial ℂ) :
    ∃ l : List ℂ, l.length ≤ ∑ i ∈ s, ((p i).natDegree + 1) ∧
      (∀ b ∈ l, ∃ i, b = a i) ∧ factors l (modes s a p) = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨[], by simp, by simp, ?_⟩
    funext n
    simp [modes, factors]
  | @insert i s his ih =>
    let d := (p i).natDegree + 1
    obtain ⟨l, hl, hm, hz⟩ := ih (fun j => (adjust (a i) (a j))^[d] (p j))
    refine ⟨List.replicate d (a i) ++ l, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, Finset.sum_insert his]
      exact Nat.add_le_add_left (hl.trans (Finset.sum_le_sum
        (fun j _ => Nat.add_le_add_right (adjusted_degree _ _ _ _) _))) d
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨i, (List.mem_replicate.mp hb).2⟩
      · exact hm _ hb
    · rw [factors_replicate, show d = (p i).natDegree + 1 from rfl, remove_mode his ha]
      exact hz

/-- General polynomial multipliers are allowed, including repeated characteristic roots. -/
def exponentialPolynomial (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (x : ℝ) : ℂ :=
  ∑ i, (p i).eval (x : ℂ) * wave (a i) x

def gridBase (a : ℂ) (t : ℝ) := Complex.exp (a * (t : ℂ))

def gridPoly (a : ℂ) (p : Polynomial ℂ) (b t : ℝ) : Polynomial ℂ :=
  C (wave a b) * p.comp (C (b : ℂ) + C (t : ℂ) * X)

def sampled (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (b t : ℝ) (n : ℤ) : ℂ :=
  exponentialPolynomial a p (b + (n : ℝ) * t)

theorem sampled_eq (a : Fin m → ℂ) (p : Fin m → Polynomial ℂ) (b t : ℝ) :
    sampled a p b t = modes Finset.univ (fun i => gridBase (a i) t)
      (fun i => gridPoly (a i) (p i) b t) := by
  funext n
  unfold sampled exponentialPolynomial modes
  apply Finset.sum_congr rfl
  intro i _
  simp only [gridBase, gridPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    wave, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul]
  rw [show a i * ((b : ℂ) + n * t) = a i * b + (n : ℂ) * (a i * t) by ring,
      Complex.exp_add, mul_comm (n : ℂ) (t : ℂ)]
  ring

theorem gridPoly_degree (a : ℂ) (p : Polynomial ℂ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    (gridPoly a p b t).natDegree = p.natDegree := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [gridPoly, natDegree_C_mul (show wave a b ≠ 0 from Complex.exp_ne_zero _),
      natDegree_comp, natDegree_C_add, natDegree_C_mul_X _ ht', mul_one]

theorem gridPoly_ne_zero (a : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0)
    (b : ℝ) {t : ℝ} (ht : 0 < t) : gridPoly a p b t ≠ 0 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold gridPoly
  apply mul_ne_zero
  · exact fun hz => Complex.exp_ne_zero _ (C_eq_zero.mp hz)
  · intro hz
    have he := ((comp_eq_zero_iff.mp hz).resolve_left hp).2
    have hh := congrArg natDegree he
    rw [natDegree_C_add, natDegree_C_mul_X _ ht', natDegree_C] at hh
    contradiction

theorem gridBase_norm_injective {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun i => ‖gridBase (a i) t‖) := by
  intro i j h
  simp only [gridBase, Complex.norm_exp_eq_iff_re_eq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h
  exact hr (mul_right_cancel₀ ht.ne' h)

theorem gridBase_injective {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun i => gridBase (a i) t) :=
  fun _ _ h => gridBase_norm_injective hr ht (congrArg norm h)

theorem gridBase_no_torsion {a : Fin m → ℂ}
    (hr : Function.Injective (fun i => (a i).re)) {t : ℝ} (ht : 0 < t)
    {i j : Fin m} (hij : i ≠ j) (d : ℕ) (hd : 0 < d) :
    (gridBase (a i) t / gridBase (a j) t)^d ≠ 1 := by
  intro he
  have h := Complex.norm_eq_one_of_pow_eq_one he hd.ne'
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (show gridBase (a j) t ≠ 0 from
    Complex.exp_ne_zero _))] at h
  exact hij (gridBase_norm_injective hr ht h)

def Nondegenerate (l : List ℂ) : Prop :=
  (∀ z ∈ l, z ≠ 0) ∧ ∀ z ∈ l, ∀ w ∈ l, z ≠ w → ∀ d : ℕ, 0 < d → (z / w)^d ≠ 1

/-- The full reduction to a nonzero, nondegenerate bilateral recurrence.
The polynomial coefficients of the original function need not be constant. -/
theorem sampling_recurrence {a : Fin m → ℂ} {p : Fin m → Polynomial ℂ}
    (hr : Function.Injective (fun i => (a i).re)) (hp : ∃ i, p i ≠ 0)
    (b : ℝ) {t : ℝ} (ht : 0 < t) :
    sampled a p b t ≠ 0 ∧ ∃ l : List ℂ, l.length ≤ ∑ i, ((p i).natDegree + 1) ∧
      Nondegenerate l ∧ factors l (sampled a p b t) = 0 := by
  rw [sampled_eq]
  have hn (i : Fin m) : gridBase (a i) t ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hp
    exact gridPoly_ne_zero (a i) hi b ht
      (modes_independent _ hn (gridBase_injective hr ht) _ h i (Finset.mem_univ i))
  · obtain ⟨l, hl, hm, hz⟩ := modes_recurrence Finset.univ hn
      (fun i => gridPoly (a i) (p i) b t)
    refine ⟨l, ?_, ⟨?_, ?_⟩, hz⟩
    · simpa only [gridPoly_degree _ _ _ ht] using hl
    · intro z h
      obtain ⟨i, rfl⟩ := hm z h
      exact hn i
    · intro z h w h' hne
      obtain ⟨i, rfl⟩ := hm z h
      obtain ⟨j, rfl⟩ := hm w h'
      exact gridBase_no_torsion hr ht (i := i) (j := j) (fun he => hne (by rw [he]))

/-- The order-only zero bound for nondegenerate recurrence sequences.
This is the form of Schmidt's external result used below. -/
def SchmidtBound : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ l : List ℂ, l.length ≤ k → Nondegenerate l →
    ∀ u : ℤ → ℂ, u ≠ 0 → factors l u = 0 →
      {n : ℤ | u n = 0}.Finite ∧ {n : ℤ | u n = 0}.ncard ≤ M

/-- Uniformity in the offset and the positive spacing of the progression. -/
theorem grid_zero_bound (hSchmidt : SchmidtBound) (k : ℕ) :
    ∃ M : ℕ, ∀ (r : ℕ) (a : Fin r → ℂ) (p : Fin r → Polynomial ℂ),
      Function.Injective (fun i => (a i).re) → (∃ i, p i ≠ 0) →
      (∑ i, ((p i).natDegree + 1)) ≤ k → ∀ b t : ℝ, 0 < t →
      let J := Set.range (fun n : ℤ => b + (n : ℝ) * t)
      {x ∈ J | exponentialPolynomial a p x = 0}.Finite ∧
        {x ∈ J | exponentialPolynomial a p x = 0}.ncard ≤ M := by
  obtain ⟨M, hM⟩ := hSchmidt k
  refine ⟨M, ?_⟩
  intro r a p hr hp hk b t ht
  obtain ⟨hn, l, hl, hnd, hz⟩ := sampling_recurrence hr hp b ht
  obtain ⟨hf, hle⟩ := hM l (hl.trans hk) hnd _ hn hz
  let φ := fun n : ℤ => b + (n : ℝ) * t
  have he : {x ∈ Set.range φ | exponentialPolynomial a p x = 0} =
      φ '' {n : ℤ | sampled a p b t n = 0} := by
    ext x
    constructor
    · rintro ⟨⟨n, rfl⟩, hx⟩
      exact ⟨n, hx, rfl⟩
    · rintro ⟨n, hn', rfl⟩
      exact ⟨⟨n, rfl⟩, hn'⟩
  dsimp only
  rw [he]
  exact ⟨hf.image φ, (Set.ncard_image_le hf).trans hle⟩

end Shapiro.Lattice
