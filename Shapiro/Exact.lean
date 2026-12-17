import Shapiro.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact zero count on a fixed interval

On each half-period the endpoints have opposite signs. Between any two
hypothetical zeros in that half-period, monotonicity up to a sign forces
the cosine into a band where the derivative of the entire real function
cannot vanish. This contradicts Rolle's theorem and proves simplicity too.
-/

noncomputable section

open Set Real

namespace Shapiro

namespace ExactAux

/-- The interval under consideration lies in the range where
    1 ≤ exp x ≤ 2. Multiplication by exp x gives the desired quadratic. -/
theorem T_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (π / 5)) :
    0 < T x ∧ T x ≤ 3 / 2 := by
  have he : 1 ≤ exp x := Real.one_le_exp hx.1
  have he' : exp x ≤ 2 := by
    have h : x ≤ Real.log 2 := by
      linarith only [hx.2, Real.pi_lt_d2, Real.log_two_gt_d9]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
  have hprod : exp (-x) * exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold T
  constructor
  · linarith only [Real.exp_pos (-x), he]
  · apply (mul_le_mul_iff_left₀ (Real.exp_pos x)).mp
    have hq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr he')
    linarith only [hprod, hq]

theorem g_deriv_at (B x : ℝ) :
    HasDerivAt (g B)
      (2 * (-sin (B * x) * (B * 1)) - (exp (-x) * (-1) + 1 / 2 * exp x)) x := by
  exact (((hasDerivAt_id' x).const_mul B).cos.const_mul 2).sub
    ((hasDerivAt_id' x).neg.exp.add ((Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)))

theorem g_cont (B : ℝ) : Continuous (g B) :=
  continuous_iff_continuousAt.mpr fun x => (g_deriv_at B x).continuousAt

theorem root_band {x B : ℝ} (hx : x ∈ Icc (0 : ℝ) (π / 5)) (h : g B x = 0) :
    |cos (B * x)| ≤ 3 / 4 := by
  obtain ⟨hp, ht⟩ := T_bounds hx
  unfold g at h
  exact abs_le.mpr ⟨by linarith only [hp, h], by linarith only [ht, h]⟩

/-- Throughout the cosine band containing all roots the derivative is nonzero. -/
theorem regular {x B : ℝ} (hB : 5 ≤ B) (hx : x ∈ Icc (0 : ℝ) (π / 5))
    (hc : |cos (B * x)| ≤ 3 / 4) : deriv (g B) x ≠ 0 := by
  intro hd
  rw [(g_deriv_at B x).deriv] at hd
  have ht := (T_bounds hx).2
  unfold T at ht
  have hb : 0 < B := by linarith only [hB]
  have hs : |sin (B * x)| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_left₀ hb).mp
      linarith only [hd, ht, hB, Real.exp_pos (-x)]
    · apply (mul_le_mul_iff_left₀ hb).mp
      linarith only [hd, ht, hB, Real.exp_pos x]
  have hs2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have hc2 := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
  linarith only [Real.sin_sq_add_cos_sq (B * x), hs2, hc2]

/-- Half-period endpoints, with the frequency held fixed. -/
def cut (B : ℝ) (j : ℕ) : ℝ := (j : ℝ) * π / B

theorem cut_strict {B : ℝ} (hB : 0 < B) : StrictMono (cut B) := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hB

theorem cut_zero (B : ℝ) : cut B 0 = 0 := by simp [cut]

theorem cut_mul {B : ℝ} (hB : 0 < B) (j : ℕ) :
    B * cut B j = (j : ℝ) * π := by
  unfold cut
  rw [mul_comm, div_mul_cancel₀ _ hB.ne']

theorem cut_value {B : ℝ} (hB : 0 < B) (j : ℕ) :
    g B (cut B j) = 2 * (-1 : ℝ) ^ j - T (cut B j) := by
  unfold g
  rw [cut_mul hB]
  have hc : cos ((j : ℝ) * π) = (-1 : ℝ) ^ j := by
    simpa using Real.cos_add_nat_mul_pi 0 j
  rw [hc]

theorem cell_exists {B : ℝ} (hB : 0 < B) {j : ℕ}
    (hl : 0 ≤ cut B j) (hr : cut B (j + 1) ≤ π / 5) :
    ∃ x ∈ Ioo (cut B j) (cut B (j + 1)), g B x = 0 := by
  have hlt := cut_strict hB (Nat.lt_succ_self j)
  obtain ⟨hlp, hlt'⟩ := T_bounds ⟨hl, hlt.le.trans hr⟩
  obtain ⟨hrp, hrt'⟩ := T_bounds ⟨hl.trans hlt.le, hr⟩
  have ha := cut_value hB j
  have hb := cut_value hB (j + 1)
  rw [pow_succ] at hb
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [h] at ha hb
    have hsign : (0 : ℝ) ∈ Ioo (g B (cut B (j + 1))) (g B (cut B j)) :=
      ⟨by linarith only [hb, hrp], by linarith only [ha, hlt']⟩
    exact intermediate_value_Ioo' hlt.le (g_cont B).continuousOn hsign
  · rw [h] at ha hb
    have hsign : (0 : ℝ) ∈ Ioo (g B (cut B j)) (g B (cut B (j + 1))) :=
      ⟨by linarith only [ha, hlp], by linarith only [hb, hrt']⟩
    exact intermediate_value_Ioo hlt.le (g_cont B).continuousOn hsign

theorem phase_mem {B x : ℝ} {j : ℕ} (hB : 0 < B)
    (hx : x ∈ Icc (cut B j) (cut B (j + 1))) :
    B * x - (j : ℝ) * π ∈ Icc (0 : ℝ) π := by
  have hl := mul_le_mul_of_nonneg_left hx.1 hB.le
  have hr := mul_le_mul_of_nonneg_left hx.2 hB.le
  rw [cut_mul hB] at hl hr
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hr
  exact ⟨sub_nonneg.mpr hl, by linarith only [hr]⟩

theorem shift_abs (t : ℝ) (j : ℕ) : |cos (t - (j : ℝ) * π)| = |cos t| := by
  simp [Real.cos_sub_nat_mul_pi, abs_mul, abs_pow]

theorem cell_no_pair {B x y : ℝ} {j : ℕ} (hB : 5 ≤ B)
    (hx0 : 0 ≤ x) (hyπ : y ≤ π / 5)
    (hxj : cut B j ≤ x) (hyj : y ≤ cut B (j + 1))
    (hx : g B x = 0) (hy : g B y = 0) (hxy : x < y) : False := by
  have hb : 0 < B := by linarith only [hB]
  obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy (g_cont B).continuousOn (hx.trans hy.symm)
  have hcx := root_band ⟨hx0, hxy.le.trans hyπ⟩ hx
  have hcy := root_band ⟨hx0.trans hxy.le, hyπ⟩ hy
  rw [← shift_abs _ j] at hcx hcy
  have hphx := phase_mem hb ⟨hxj, hxy.le.trans hyj⟩
  have hphy := phase_mem hb ⟨hxj.trans hxy.le, hyj⟩
  have hphz := phase_mem hb ⟨hxj.trans hz.1.le, hz.2.le.trans hyj⟩
  have hzx := Real.antitoneOn_cos hphx hphz
    (sub_le_sub (mul_le_mul_of_nonneg_left hz.1.le hb.le) le_rfl)
  have hyz := Real.antitoneOn_cos hphz hphy
    (sub_le_sub (mul_le_mul_of_nonneg_left hz.2.le hb.le) le_rfl)
  have hcz : |cos (B * z)| ≤ 3 / 4 := by
    rw [← shift_abs _ j]
    exact abs_le.mpr ⟨(abs_le.mp hcy).1.trans hyz, hzx.trans (abs_le.mp hcx).2⟩
  exact regular hB ⟨hx0.trans hz.1.le, hz.2.le.trans hyπ⟩ hcz hdz

theorem cover {B x : ℝ} {N : ℕ} (hlo : cut B 0 ≤ x)
    (hhi : x ≤ cut B N) (hN : 0 < N) :
    ∃ i : Fin N, x ∈ Icc (cut B i.val) (cut B (i.val + 1)) := by
  induction N with
  | zero => exact False.elim (Nat.lt_irrefl _ hN)
  | succ n ih =>
    by_cases hem : cut B n ≤ x
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hem, hhi⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hem hlo)
      obtain ⟨i, hi⟩ := ih (le_of_not_ge hem) hn
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

end ExactAux

open ExactAux in
/-- Exactly N distinct zeros on the stipulated closed interval. The final conjunct
    states simplicity by a nonvanishing derivative at every listed zero. -/
theorem exact_count (N : ℕ) (hN : 0 < N) :
    ∃ z : Fin N → ℝ, Function.Injective z ∧
      (∀ x : ℝ, (x ∈ Set.Icc (0 : ℝ) (Real.pi / 5) ∧ g (5 * (N : ℝ)) x = 0) ↔
        ∃ j, z j = x) ∧
      (∀ j, deriv (g (5 * (N : ℝ))) (z j) ≠ 0) := by
  let B := 5 * (N : ℝ)
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hB : 5 ≤ B := by unfold B; linarith only [hn]
  have hb : 0 < B := by linarith only [hB]
  have htop : cut B N = π / 5 := by
    have hn' : (N : ℝ) ≠ 0 := by linarith only [hn]
    unfold cut B
    field_simp
  have hleft : ∀ i : Fin N, 0 ≤ cut B i.val := by
    intro i
    rw [← cut_zero B]
    exact (cut_strict hb).monotone (Nat.zero_le i.val)
  have hright : ∀ i : Fin N, cut B (i.val + 1) ≤ π / 5 := by
    intro i
    rw [← htop]
    exact (cut_strict hb).monotone i.isLt
  have hcell := fun i : Fin N => cell_exists hb (hleft i) (hright i)
  let z : Fin N → ℝ := fun i => Classical.choose (hcell i)
  have hspec (i : Fin N) :
      z i ∈ Ioo (cut B i.val) (cut B (i.val + 1)) ∧ g B (z i) = 0 :=
    Classical.choose_spec (hcell i)
  have hmem (i : Fin N) : z i ∈ Icc (0 : ℝ) (π / 5) :=
    ⟨(hleft i).trans (hspec i).1.1.le, (hspec i).1.2.le.trans (hright i)⟩
  have hstrict : StrictMono z := by
    intro i j hij
    exact (hspec i).1.2.trans_le
      (((cut_strict hb).monotone (show i.val + 1 ≤ j.val from hij)).trans (hspec j).1.1.le)
  refine ⟨z, hstrict.injective, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hxm, hx⟩
      obtain ⟨i, hi⟩ := cover (B := B) (x := x) (by rw [cut_zero]; exact hxm.1)
        (by rw [htop]; exact hxm.2) hN
      refine ⟨i, ?_⟩
      rcases lt_trichotomy (z i) x with h | h | h
      · exact False.elim (cell_no_pair hB (hmem i).1 hxm.2 (hspec i).1.1.le hi.2
          (hspec i).2 hx h)
      · exact h
      · exact False.elim (cell_no_pair hB hxm.1 (hmem i).2 hi.1 (hspec i).1.2.le
          hx (hspec i).2 h)
    · rintro ⟨i, rfl⟩
      exact ⟨hmem i, (hspec i).2⟩
  · intro i
    exact regular hB (hmem i) (root_band (hmem i) (hspec i).2)

end Shapiro
