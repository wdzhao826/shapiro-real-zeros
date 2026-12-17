import Shapiro.Main
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Two active characteristic roots and the third-order example

The explicit example and the two-term zero bound are taken from the
We-Solve contribution by gavenren (issue 35) cited in the paper.
-/

noncomputable section

namespace Shapiro
open Polynomial Real Set
open scoped ContDiff ComplexConjugate

namespace ThirdOrder

def z : ℂ := (Real.log 2 : ℂ) + (π : ℂ) * Complex.I

def rate : ℂ := 2/3 * z

def exponential (x : ℝ) : ℂ := Complex.exp (rate * ((x : ℂ) - 1))

def y (x : ℝ) : ℂ := (x : ℂ) - exponential x

def p : ℂ[X] := X^2 * (X - C rate)

theorem rate_re_pos : 0 < rate.re := by
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rw [rate, show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp only [z,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (by norm_num) h

theorem monic : p.Monic := (monic_X_pow _).mul (monic_X_sub_C _)

theorem degree : p.natDegree = 3 := by
  unfold p
  rw [natDegree_mul (monic_X_pow _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_pow, natDegree_X_sub_C]

theorem adm : admissible p := by
  have hr (u : ℂ) : p.eval u = 0 ↔ u = 0 ∨ u = rate := by
    simp [p, mul_eq_zero, sub_eq_zero]
  intro u v hu hv huv
  rcases (hr u).mp hu with rfl | rfl <;> rcases (hr v).mp hv with rfl | rfl
  · rfl
  · exact (rate_re_pos.ne huv).elim
  · exact (rate_re_pos.ne' huv).elim
  · rfl

theorem smooth : ContDiff ℝ ∞ y := by
  have ho : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ho.sub (contDiff_const.mul (ho.sub contDiff_const)).cexp

theorem y_ne : y ≠ 0 := by
  intro h
  have hx := congrFun h 0
  simp [y, exponential, Complex.exp_ne_zero] at hx

theorem exp_deriv (x : ℝ) : HasDerivAt exponential (rate * exponential x) x := by
  rw [mul_comm]
  simpa only [exponential, mul_one]
    using (((hasDerivAt_id' (x : ℂ)).sub_const 1).const_mul rate).cexp.comp_ofReal

theorem first : deriv y = fun x => 1 - rate * exponential x := by
  funext x
  exact (((hasDerivAt_id' x).ofReal_comp.sub (exp_deriv x)).deriv.trans
    (by rw [Complex.ofReal_one]))

theorem second : deriv (deriv y) = fun x => -(rate * (rate * exponential x)) := by
  rw [first]
  funext x
  exact (((exp_deriv x).const_mul rate).const_sub 1).deriv

theorem third : deriv (deriv (deriv y)) = fun x => -(rate * (rate * (rate * exponential x))) := by
  rw [second]
  funext x
  exact (((exp_deriv x).const_mul rate).const_mul rate).neg.deriv

theorem solves (x : ℝ) : ode p y x = 0 := by
  have hp : p = X^3 - C rate * X^2 := by unfold p; ring
  rw [ode, degree, hp]
  norm_num [Finset.sum_range_succ, coeff_sub, coeff_X_pow, coeff_C_mul,
    iteratedDeriv_succ, iteratedDeriv_one, second, third]
  rw [(exp_deriv x).deriv]
  ring

theorem exp_z : Complex.exp z = -2 := by
  rw [z, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

theorem left_zero : y (-1/2) = 0 := by
  unfold y exponential rate
  push_cast
  rw [show 2/3 * z * (-1/2-1) = -z by ring, Complex.exp_neg, exp_z]
  norm_num

theorem middle_zero : y 1 = 0 := by simp [y,exponential]

theorem right_zero : y 4 = 0 := by
  unfold y exponential rate
  push_cast
  rw [show 2/3 * z * (4-1) = z + z by ring, Complex.exp_add, exp_z]
  norm_num

end ThirdOrder

/-- A third-order equation with three explicit distinct real zeros. -/
theorem third_order_example :
    ThirdOrder.p.Monic ∧ ThirdOrder.p.natDegree = 3 ∧ admissible ThirdOrder.p ∧
    ContDiff ℝ ∞ ThirdOrder.y ∧ ThirdOrder.y ≠ 0 ∧ (∀ x, ode ThirdOrder.p ThirdOrder.y x = 0) ∧
    ThirdOrder.y (-1/2) = 0 ∧ ThirdOrder.y 1 = 0 ∧ ThirdOrder.y 4 = 0 :=
  ⟨ThirdOrder.monic, ThirdOrder.degree, ThirdOrder.adm, ThirdOrder.smooth,
    ThirdOrder.y_ne, ThirdOrder.solves, ThirdOrder.left_zero,
    ThirdOrder.middle_zero, ThirdOrder.right_zero⟩

namespace TwoTermAux

/-- Multiplying a complex polynomial by its coefficientwise conjugate
represents the squared modulus at each real argument. -/
def sqpoly (q : ℂ[X]) : ℂ[X] := q * q.map (starRingEnd ℂ)

theorem sqpoly_eval (q : ℂ[X]) (x : ℝ) :
    (sqpoly q).eval (x : ℂ) = ((‖q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have he := eval₂_at_apply (p := q) (starRingEnd ℂ) (x : ℂ)
  rw [Complex.conj_ofReal] at he
  rw [sqpoly, eval_mul, eval_map, he, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sqpoly_ne {q : ℂ[X]} (hq : q ≠ 0) : sqpoly q ≠ 0 :=
  mul_ne_zero hq ((Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hq)

theorem sqpoly_degree (q : ℂ[X]) : (sqpoly q).natDegree ≤ 2 * q.natDegree := by
  rw [sqpoly, two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_map_le _)

def realValued (q : ℂ[X]) : Prop :=
  ∀ x : ℝ, (((q.eval (x : ℂ)).re : ℝ) : ℂ) = q.eval (x : ℂ)

theorem sqpoly_real (q : ℂ[X]) : realValued (sqpoly q) := by
  intro x
  rw [sqpoly_eval, Complex.ofReal_re]

theorem real_derivative {q : ℂ[X]} (hq : realValued q) : realValued q.derivative := by
  intro x
  have he := ((q.hasDerivAt (x : ℂ)).real_of_complex).ofReal_comp
  rw [show (fun t : ℝ => (((q.eval (t : ℂ)).re : ℝ) : ℂ)) = fun t : ℝ => q.eval (t : ℂ) from funext hq] at he
  exact he.unique (q.hasDerivAt (x : ℂ)).comp_ofReal

def step (c : ℝ) (q : ℂ[X]) : ℂ[X] := q.derivative + C (c : ℂ) * q

theorem step_eval (c : ℝ) (q : ℂ[X]) (x : ℝ) :
    ((step c q).eval (x : ℂ)).re = (q.derivative.eval (x : ℂ)).re + c * (q.eval (x : ℂ)).re := by
  rw [step, eval_add, eval_mul, eval_C, Complex.add_re, Complex.re_ofReal_mul]

theorem step_real {q : ℂ[X]} (c : ℝ) (hq : realValued q) : realValued (step c q) := by
  intro x
  rw [step_eval, Complex.ofReal_add, Complex.ofReal_mul, real_derivative hq x, hq x]
  rw [step, eval_add, eval_mul, eval_C]

theorem step_ne {c : ℝ} {q : ℂ[X]} (hc : c ≠ 0) (hq : q ≠ 0) : step c q ≠ 0 := by
  intro he
  have ht := congrArg (fun p : ℂ[X] => p.coeff q.natDegree) he
  change (step c q).coeff q.natDegree = (0 : ℂ[X]).coeff q.natDegree at ht
  rw [step, coeff_add, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add,
    coeff_C_mul, coeff_natDegree, coeff_zero] at ht
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (leadingCoeff_ne_zero.mpr hq) ht

theorem step_degree (c : ℝ) (q : ℂ[X]) : (step c q).natDegree ≤ q.natDegree :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) (natDegree_C_mul_le _ _))

def aux (p q : ℂ[X]) (c x : ℝ) : ℝ :=
  (p.eval (x : ℂ)).re - (q.eval (x : ℂ)).re * exp (c*x)

theorem aux_deriv (p q : ℂ[X]) (c x : ℝ) :
    HasDerivAt (aux p q c) (aux p.derivative (step c q) c x) x := by
  have hd := (p.hasDerivAt (x : ℂ)).real_of_complex.sub
    ((q.hasDerivAt (x : ℂ)).real_of_complex.mul ((hasDerivAt_id' x).const_mul c).exp)
  convert hd using 1
  rw [aux, step_eval]
  ring

theorem of_finset_bound {S : Set ℝ} {k : ℕ}
    (h : ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ S → s.card ≤ k) :
    S.Finite ∧ S.ncard ≤ k := by
  have hf : S.Finite := by
    by_contra hn
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn (k+1)
    have hh := h s hs
    omega
  refine ⟨hf, ?_⟩
  rw [ncard_eq_toFinset_card _ hf]
  exact h _ (fun _ hx => hf.mem_toFinset.mp hx)

theorem aux_bound {c : ℝ} (hc : c ≠ 0) (n : ℕ) {p q : ℂ[X]}
    (hp : Polynomial.derivative^[n] p = 0) (hq : q ≠ 0) (hqr : realValued q) :
    {x | aux p q c x = 0}.Finite ∧ {x | aux p q c x = 0}.ncard ≤ q.natDegree + n := by
  classical
  induction n generalizing p q with
  | zero =>
    change p = 0 at hp
    subst p
    apply of_finset_bound
    intro s hs
    have hsub : s ⊆ q.roots.toFinset.image Complex.re := by
      intro x hx
      have hh : aux 0 q c x = 0 := hs hx
      rw [aux, eval_zero, Complex.zero_re, zero_sub, neg_eq_zero] at hh
      have hq0 := (mul_eq_zero.mp hh).resolve_right (Real.exp_pos _).ne'
      apply Finset.mem_image.mpr
      refine ⟨(x : ℂ), ?_, Complex.ofReal_re x⟩
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot, ← hqr x, hq0, Complex.ofReal_zero]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (card_roots' q)))
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hp
    obtain ⟨hf,hn⟩ := ih hp (step_ne hc hq) (step_real c hqr)
    apply of_finset_bound
    intro s hs
    have hle : s.card ≤ hf.toFinset.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro x hx y hy hxy _
      have hcont : Continuous (aux p q c) :=
        continuous_iff_continuousAt.mpr fun t => (aux_deriv p q c t).continuousAt
      have hx' : aux p q c x = 0 := hs hx
      have hy' : aux p q c y = 0 := hs hy
      obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hxy hcont.continuousOn (hx'.trans hy'.symm)
      rw [(aux_deriv p q c z).deriv] at he
      exact ⟨z,hf.mem_toFinset.mpr he,hz⟩
    rw [ncard_eq_toFinset_card _ hf] at hn
    have hd := step_degree c q
    omega

end TwoTermAux

/-- The two-term solution with arbitrary polynomial coefficients. -/
def twoExp (p q : ℂ[X]) (a b : ℂ) (x : ℝ) : ℂ :=
  p.eval (x : ℂ) * wave a x + q.eval (x : ℂ) * wave b x

/-- Taking the squared modulus removes all oscillation. -/
theorem two_term_modulus {p q : ℂ[X]} {a b : ℂ} {x : ℝ}
    (hx : twoExp p q a b x = 0) :
    ‖p.eval (x : ℂ)‖^2 - ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0 := by
  unfold twoExp wave at hx
  have he := congrArg norm (eq_neg_of_add_eq_zero_left hx)
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_zero, sub_zero, sub_zero] at he
  have h : ‖p.eval (x : ℂ)‖ = ‖q.eval (x : ℂ)‖ * exp ((b.re-a.re)*x) := by
    apply mul_right_cancel₀ (Real.exp_pos (a.re*x)).ne'
    rw [he, mul_assoc, ← Real.exp_add, show (b.re-a.re)*x + a.re*x = b.re*x by ring]
  rw [h, mul_pow, sq (exp _), ← Real.exp_add,
      show (b.re-a.re)*x + (b.re-a.re)*x = 2*(b.re-a.re)*x by ring, sub_self]

open TwoTermAux

/-- Section 6. The real modulus equation itself has at most 2k-3 zeros. -/
theorem modulus_bound {p q : ℂ[X]} {a b : ℂ} {k : ℕ} (hq : q ≠ 0)
    (hab : a.re ≠ b.re) (hk : (p.natDegree+1) + (q.natDegree+1) ≤ k) :
    let S := {x : ℝ | ‖p.eval (x : ℂ)‖^2 -
      ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0}
    S.Finite ∧ S.ncard ≤ 2*k-3 := by
  let c := 2 * (b.re-a.re)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm)
  have h := aux_bound (c := c) hc ((sqpoly p).natDegree+1)
    (p := sqpoly p) (iterate_derivative_eq_zero (Nat.lt_succ_self _))
    (sqpoly_ne hq) (sqpoly_real q)
  simp only [aux, sqpoly_eval, Complex.ofReal_re, c] at h
  exact ⟨h.1, h.2.trans (by have hp' := sqpoly_degree p; have hq' := sqpoly_degree q; omega)⟩

/-- Section 6. Every solution with two active exponents has at most 2k-3
distinct real zeros. The first polynomial is allowed to be zero as well. -/
theorem two_term_bound {p q : ℂ[X]} {a b : ℂ} {k : ℕ} (hq : q ≠ 0)
    (hab : a.re ≠ b.re) (hk : (p.natDegree+1) + (q.natDegree+1) ≤ k) :
    {x | twoExp p q a b x = 0}.Finite ∧ {x | twoExp p q a b x = 0}.ncard ≤ 2*k-3 := by
  have h := modulus_bound hq hab hk
  have hsub : {x | twoExp p q a b x = 0} ⊆
      {x : ℝ | ‖p.eval (x : ℂ)‖^2 - ‖q.eval (x : ℂ)‖^2 * exp (2 * (b.re-a.re) * x) = 0} :=
    fun _ hx => two_term_modulus hx
  exact ⟨h.1.subset hsub, (Set.ncard_le_ncard hsub h.1).trans h.2⟩

/-- With one active exponent only the polynomial can vanish. -/
theorem one_term_bound {p : ℂ[X]} (a : ℂ) {k : ℕ} (hp : p ≠ 0)
    (hk : p.natDegree+1 ≤ k) :
    let S := {x : ℝ | p.eval (x : ℂ) * wave a x = 0}
    S.Finite ∧ S.ncard ≤ k-1 := by
  classical
  apply of_finset_bound
  intro s hs
  have hsub : s ⊆ p.roots.toFinset.image Complex.re := by
    intro x hx
    have he : p.eval (x : ℂ) * wave a x = 0 := hs hx
    apply Finset.mem_image.mpr
    refine ⟨(x : ℂ), ?_, Complex.ofReal_re x⟩
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
    exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans (by omega))))

/-- The displayed third-order example attains the two-term bound. -/
theorem third_order_exact :
    {x | ThirdOrder.y x = 0}.Finite ∧ {x | ThirdOrder.y x = 0}.ncard = 3 := by
  classical
  let q : ℂ[X] := C (-(Complex.exp (-ThirdOrder.rate)))
  have hq : q ≠ 0 := by simp [q, Complex.exp_ne_zero]
  have hab : (0 : ℂ).re ≠ ThirdOrder.rate.re := ThirdOrder.rate_re_pos.ne
  have he : ThirdOrder.y = twoExp X q 0 ThirdOrder.rate := by
    funext x
    unfold ThirdOrder.y ThirdOrder.exponential twoExp q wave
    rw [eval_X,eval_C,zero_mul, Complex.exp_zero, mul_one, neg_mul, ← Complex.exp_add,
      show -ThirdOrder.rate + ThirdOrder.rate * (x : ℂ) = ThirdOrder.rate * ((x : ℂ) - 1) by ring,
      sub_eq_add_neg]
  have h := two_term_bound (p := X) (k := 3) hq hab (by simp [q])
  rw [← he] at h
  refine ⟨h.1, le_antisymm h.2 ?_⟩
  let s : Finset ℝ := {-1/2, 1, 4}
  have hs : (↑s : Set ℝ) ⊆ {x | ThirdOrder.y x = 0} := by
    intro x hx
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ThirdOrder.left_zero
    · exact ThirdOrder.middle_zero
    · exact ThirdOrder.right_zero
  have hc : s.card = 3 := by norm_num [s]
  have hle := Set.ncard_le_ncard hs h.1
  simpa only [Set.ncard_coe_finset, hc] using hle

end Shapiro


