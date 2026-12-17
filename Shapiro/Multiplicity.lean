import Shapiro.Distribution

/-!
# The interval estimate with multiplicities

A root order is characterized as the least index of a nonzero derivative.
For this family the only possible orders are one and two. A double root
occupies an entire peak by Rolle's theorem applied twice.
-/

noncomputable section

namespace Shapiro
open Real Set
open scoped ContDiff

namespace MultiplicityAux

theorem second_at (B x : ℝ) :
    HasDerivAt (deriv (g B)) (-2 * B^2 * cos (B*x) - T x) x := by
  have h : deriv (g B) = fun t =>
      2 * (-sin (B*t) * (B*1)) - (exp (-t) * (-1) + 1/2 * exp t) :=
    funext fun t => (ExactAux.g_deriv_at B t).deriv
  rw [h]
  have hd := (((((hasDerivAt_id' x).const_mul B).sin.neg).mul_const (B * 1)).const_mul 2).sub
    ((((hasDerivAt_id' x).neg.exp).mul_const (-1)).add
      ((Real.hasDerivAt_exp x).const_mul (1/2 : ℝ)))
  convert hd using 1
  unfold T
  simp only [Pi.neg_apply]
  ring

private theorem second_neg {B x : ℝ} (hc : 0 ≤ cos (B*x)) :
    deriv (deriv (g B)) x < 0 := by
  rw [(second_at B x).deriv]
  nlinarith [one_lt_T x, mul_nonneg (sq_nonneg B) hc]

private theorem smooth_multiplier (B : ℝ) : ContDiff ℝ ∞ (multiplier B) := by
  have ho : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hp : ContDiff ℝ ∞ (fun t : ℝ => B*t) := by fun_prop
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  exact ((ho.comp hp).mul contDiff_const).cexp.add (ho.comp ht)

theorem second_f {B x : ℝ} (hx : g B x = 0) (hd : deriv (g B) x = 0) :
    deriv (deriv (f B)) x ≠ 0 := by
  have hcn : 0 ≤ cos (B*x) := by
    unfold g at hx
    linarith [one_lt_T x]
  have hne := (second_neg hcn).ne
  have hm := contDiff_infty_iff_deriv.mp (smooth_multiplier B)
  have hm' := (contDiff_infty_iff_deriv.mp hm.2).1
  have hg : Differentiable ℝ (g B) := fun t => (ExactAux.g_deriv_at B t).differentiableAt
  have hgd : DifferentiableAt ℝ (deriv (g B)) x := (second_at B x).differentiableAt
  have he : deriv (f B) =
      ((fun t : ℝ => ((deriv (g B) t : ℝ) : ℂ)) * multiplier B) +
      ((fun t : ℝ => (g B t : ℂ)) * deriv (multiplier B)) := by
    rw [show f B = (fun t => (g B t : ℂ)) * multiplier B from funext (factor B)]
    exact funext fun t => ((hg t).hasDerivAt.ofReal_comp.mul (hm.1 t).hasDerivAt).deriv
  have hs := ((hgd.hasDerivAt.ofReal_comp.mul (hm.1 x).hasDerivAt).add
    ((hg x).hasDerivAt.ofReal_comp.mul (hm' x).hasDerivAt)).deriv
  rw [he, hs]
  simpa only [hx, hd, Complex.ofReal_zero, zero_mul, add_zero] using
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) (multiplier_ne_zero B x)

open Peaks

private theorem phase_interval {B x y t : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hy : g B y = 0) (hm : idx B x = idx B y) (ht : t ∈ Icc x y) :
    0 ≤ cos (B*t) := by
  have hl := close hx
  have hr := close hy
  rw [hm, abs_le] at hl
  rw [abs_le] at hr
  have hν := ν_pos hB
  have h₁ : -(1/8) ≤ ν B * t - idx B y := by
    linarith [mul_le_mul_of_nonneg_left ht.1 hν.le]
  have h₂ : ν B * t - idx B y ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_left ht.2 hν.le]
  have hc : (ν B * t - idx B y) * (2 * π) ∈ Icc (-(π/2)) (π/2) := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h₁ pi_pos.le, pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_right h₂ pi_pos.le, pi_pos]
  have he : (ν B * t - idx B y) * (2 * π) = B*t - idx B y * (2 * π) := by
    unfold ν
    have hp := pi_pos
    field_simp
  rw [he] at hc
  rw [← cos_sub_int_mul_two_pi (B*t) (idx B y)]
  exact cos_nonneg_of_mem_Icc hc

theorem two_simple {B x y : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hy : g B y = 0) (hm : idx B x = idx B y) (hxy : x < y) :
    deriv (g B) x ≠ 0 ∧ deriv (g B) y ≠ 0 := by
  have hd : Continuous (deriv (g B)) :=
    continuous_iff_continuousAt.mpr fun t => (second_at B t).continuousAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hxy (continuous_g B).continuousOn (hx.trans hy.symm)
  constructor
  · intro hex
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero hz.1 hd.continuousOn (hex.trans he.symm)
    exact (second_neg (phase_interval hB hx hy hm ⟨ht.1.le, (ht.2.trans hz.2).le⟩)).ne ht'
  · intro hey
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero hz.2 hd.continuousOn (he.trans hey.symm)
    exact (second_neg (phase_interval hB hx hy hm ⟨(hz.1.trans ht.1).le, ht.2.le⟩)).ne ht'

end MultiplicityAux

/-- Weight used only at a root. Its interpretation by the first nonzero
derivative is proved in `rootOrder_spec`. -/
def rootOrder (B x : ℝ) : ℕ := if deriv (f B) x = 0 then 2 else 1

/-- Every root has order one or two, and `rootOrder` is its exact order. -/
theorem rootOrder_spec {B x : ℝ} (hx : f B x = 0) :
    IsLeast {n : ℕ | iteratedDeriv n (f B) x ≠ 0} (rootOrder B x) := by
  unfold rootOrder
  split_ifs with hd
  · have hg := (zero_iff B x).mp hx
    have hdg : deriv (g B) x = 0 := by
      by_contra h
      exact ((simple_iff B x hg).mpr h) hd
    constructor
    · change iteratedDeriv (1+1) (f B) x ≠ 0
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact MultiplicityAux.second_f hg hdg
    · intro n hn
      change iteratedDeriv n (f B) x ≠ 0 at hn
      by_contra h
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · exact hn (by rw [iteratedDeriv_zero, hx])
      · exact hn (by rw [iteratedDeriv_one, hd])
  · constructor
    · change iteratedDeriv 1 (f B) x ≠ 0
      rw [iteratedDeriv_one]
      exact hd
    · intro n hn
      by_contra h
      have : n = 0 := by omega
      subst n
      exact hn (by rw [iteratedDeriv_zero, hx])

/-- Number of roots counted with multiplicity. The fallback for an infinite
set is irrelevant by `interval_estimate_f` for all intervals and B > 0. -/
def Zstar (B : ℝ) (J : Set ℝ) : ℕ := by
  classical
  exact if h : (zerosOn (f B) J).Finite then ∑ x ∈ h.toFinset, rootOrder B x else 0

namespace MultiplicityAux
open Peaks

/-- A peak contributes either at most two simple zeros or one double zero. -/
theorem local_mult {B : ℝ} (hB : 0 < B) {s : Finset ℝ} {m : ℤ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ idx B x = m) :
    (∑ x ∈ s, rootOrder B x) ≤ 2 := by
  classical
  by_cases h : ∀ x ∈ s, deriv (f B) x ≠ 0
  · have hw : ∀ x ∈ s, rootOrder B x = 1 := fun x hx => if_neg (h x hx)
    rw [Finset.sum_const_nat hw, mul_one]
    exact local_upper hB hs
  push Not at h
  obtain ⟨x,hx,hd⟩ := h
  obtain ⟨hg,hix⟩ := hs x hx
  have he : s = {x} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩
    intro y hy
    obtain ⟨hg',hiy⟩ := hs y hy
    by_contra hne
    apply ((simple_iff B x hg).mpr ?_) hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (two_simple hB hg' hg (hiy.trans hix.symm) hlt).2
    · exact (two_simple hB hg hg' (hix.trans hiy.symm) hgt).1
  rw [he, Finset.sum_singleton, rootOrder, if_pos hd]

theorem sum_bound {B u v : ℝ} (hB : 0 < B) (huv : u ≤ v) {s : Finset ℝ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ x ∈ Icc u v) :
    ((∑ x ∈ s, rootOrder B x : ℕ) : ℝ) ≤ B/π * (v-u) + 5/2 := by
  let τ := outer (ν B * u) (ν B * v)
  have h : ∀ x ∈ s, idx B x ∈ τ := by
    intro x hx
    obtain ⟨he,hl,hr⟩ := hs x hx
    exact idx_outer hB he hl hr
  have hupper : (∑ x ∈ s, rootOrder B x) ≤ τ.card * 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to h]
    calc
      _ ≤ ∑ _m ∈ τ, 2 := by
        apply Finset.sum_le_sum
        intro m _
        apply local_mult (B := B) (m := m) hB
        intro x hx
        obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
        exact ⟨(hs x hx).1,he⟩
      _ = τ.card * 2 := by simp
  have hu := Nat.cast_le (α := ℝ) |>.mpr hupper
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  have hmid : B/π * (v-u) = 2 * (ν B * v - ν B * u) := by
    unfold ν
    have hp := Real.pi_pos
    field_simp
  unfold τ at hu
  linarith only [hmid, hu, card_outer (mul_le_mul_of_nonneg_left huv (ν_pos hB).le)]

end MultiplicityAux

/-- The full interval estimate, including multiplicities. -/
theorem interval_estimate_mult {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    (zerosOn (f B) J).ncard ≤ Zstar B J ∧ |(Zstar B J : ℝ) - B/π * clippedLength J| ≤ 5/2 := by
  classical
  obtain ⟨hf,hcount⟩ := interval_estimate_f hB hJ
  have hlo : (zerosOn (f B) J).ncard ≤ Zstar B J := by
    rw [ncard_eq_toFinset_card _ hf, Zstar, dif_pos hf, Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro x _
    unfold rootOrder
    split <;> decide
  have hl : ((zerosOn (f B) J).ncard : ℝ) ≤ (Zstar B J : ℝ) := by exact_mod_cast hlo
  refine ⟨hlo, abs_le.mpr ⟨by linarith only [hl,(abs_le.mp hcount).1], ?_⟩⟩
  have hlow : BddBelow (J ∩ window) :=
    ⟨log (2 - √2), fun _ hx => hx.2.1⟩
  have hhigh : BddAbove (J ∩ window) :=
    ⟨log (2 + √2), fun _ hx => hx.2.2⟩
  have hle : sInf (J ∩ window) ≤ sSup (J ∩ window) := by
    rcases (J ∩ window).eq_empty_or_nonempty with hempty | hne
    · rw [hempty,Real.sInf_empty, Real.sSup_empty]
    · exact csInf_le_csSup hlow hhigh hne
  rw [Zstar, dif_pos hf, clippedLength, sub_le_iff_le_add']
  apply MultiplicityAux.sum_bound hB hle
  intro x hx
  have ht := hf.mem_toFinset.mp hx
  have hg := (zero_iff B x).mp ht.2
  have hmem : x ∈ J ∩ window := ⟨ht.1,root_in_window hg⟩
  exact ⟨hg, csInf_le hlow hmem, le_csSup hhigh hmem⟩

open Filter
open scoped Topology

/-- The total count with multiplicity grows linearly with frequency. -/
theorem total_zero_limit_mult :
    Tendsto (fun B : ℝ => (Zstar B univ : ℝ) / B)
      atTop (𝓝 (2 * log (1 + √2) / π)) := by
  apply tendsto_of_abs_sub_le_div (C := 5/2)
  intro B hB
  have h := (interval_estimate_mult hB (J := univ) ordConnected_univ).2
  rw [clippedLength_univ, show B/π * (2 * log (1 + √2)) = B * (2 * log (1 + √2) / π) by ring] at h
  rw [div_sub' hB.ne', abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right h hB.le

theorem distribution_bound_mult {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    |(Zstar B J : ℝ) / Zstar B univ - clippedLength J / (2 * log (1 + √2))|
      ≤ (5 * π / (2 * log (1 + √2))) / B := by
  classical
  have hU := interval_estimate_mult hB (J := univ) ordConnected_univ
  rw [clippedLength_univ] at hU
  have hm : Zstar B J ≤ Zstar B univ := by
    have hf J hJ := (interval_estimate_f hB (J := J) hJ).1
    rw [Zstar, dif_pos (hf J hJ), Zstar, dif_pos (hf univ ordConnected_univ)]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    have hx' := (hf J hJ).mem_toFinset.mp hx
    exact (hf univ ordConnected_univ).mem_toFinset.mpr ⟨mem_univ _, hx'.2⟩
  have hp := (total_zero_pos hB).trans_le ((Nat.cast_le (α := ℝ)).mpr hU.1)
  apply (normalize_discrepancy (Nat.cast_nonneg _) hp ((Nat.cast_le (α := ℝ)).mpr hm)
    (div_pos hB Real.pi_pos) window_width_pos (interval_estimate_mult hB hJ).2 hU.2).trans_eq
  have hπ := Real.pi_pos
  have hw := window_width_pos
  field_simp

theorem distribution_limit_mult {J : Set ℝ} (hJ : J.OrdConnected) :
    Tendsto (fun B : ℝ => (Zstar B J : ℝ) / Zstar B univ)
      atTop (𝓝 (clippedLength J / (2 * log (1 + √2)))) :=
  tendsto_of_abs_sub_le_div (C := 5 * π / (2 * log (1 + √2)))
    (fun _ hB => distribution_bound_mult hB hJ)

theorem zero_spectral_limit_mult :
    Tendsto (fun B : ℝ => (Zstar B univ : ℝ) / (spectralLength B * (leastRealGap B)⁻¹))
      atTop (𝓝 (2 * log (1 + √2) / (3 * π))) := by
  have h := total_zero_limit_mult.div spectralLength_limit (by norm_num)
  rw [show 2 * log (1 + √2) / π / 3 = 2 * log (1 + √2) / (3 * π) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Pi.div_apply, leastRealGap_eq_one, inv_one, mul_one, div_div_div_cancel_right₀ hB.ne']

end Shapiro


