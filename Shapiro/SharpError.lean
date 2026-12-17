import Shapiro.Distribution

/-!
# Lower bound for the absolute error constant

Fix a small phase q > 0. Just inside the right endpoint of the window
the envelope lies strictly between 2 cos q and 2. Put a peak there and
increase its integer index, keeping its location t fixed. The signs of g
at t−q/B, t, t+q/B are then −, +, −, so two roots fit in length 2q/B.
-/

noncomputable section
namespace Shapiro
open Real Set Filter Topology

namespace ErrorAux

/-- A nonempty interval inside the window on which the envelope exceeds
    2 cos q. This uses continuity at the right endpoint only. -/
theorem near_endpoint {q : ℝ} (h0 : 0 < q) (hq : q ≤ π) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ x ∈ Ioo u v, 2 * cos q < T x ∧ T x < 2 := by
  let l := log (2 - √2)
  let v := log (2 + √2)
  have hw : l < v := by
    unfold l v
    linarith only [window_length, window_width_pos]
  have hv : 0 < v := by
    apply Real.log_pos
    linarith only [Real.sqrt_nonneg 2]
  have hbound : T v = 2 := by
    refine le_antisymm ((T_le_two_iff v).mpr ⟨hw.le, le_rfl⟩) (le_of_not_gt ?_)
    intro h
    exact (lt_irrefl v) (((T_lt_two_iff v).mp h).2)
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hq h0
  rw [Real.cos_zero] at hcos
  have hlow : 2 * cos q < T v := by linarith only [hbound, hcos]
  have hev : ∀ᶠ x in 𝓝 v, 2 * cos q < T x :=
    continuous_T.continuousAt.eventually (lt_mem_nhds hlow)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨max (v/2) (max l (v-δ)), v, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < v/2) (le_max_left _ _)
  · exact max_lt (by linarith only [hv]) (max_lt hw (sub_lt_self _ hδ))
  · intro x hx
    obtain ⟨hl, hn⟩ := max_lt_iff.mp (max_lt_iff.mp hx.1).2
    refine ⟨hδ' ?_, (T_lt_two_iff x).mpr ⟨hl, hx.2⟩⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith only [hn]

/-- A peak of arbitrarily large frequency with both nearby test points
    strictly inside the chosen interval. -/
theorem tune_peak {u v q : ℝ} (hu : 0 < u) (huv : u < v) (hq : 0 < q) (M : ℝ) :
    ∃ (B t : ℝ) (m : ℕ), 0 < B ∧ M < B ∧ B * t = m * (2 * π) ∧
      u < t - q / B ∧ t + q / B < v := by
  obtain ⟨t, hut, htv⟩ := exists_between huv
  have ht := hu.trans hut
  let d := min (t-u) (v-t)
  have hd : 0 < d := lt_min (sub_pos.mpr hut) (sub_pos.mpr htv)
  obtain ⟨m, hm⟩ := exists_nat_gt (max M (q/d) * t / (2 * π))
  let B := m * (2 * π) / t
  have h : max M (q/d) < B :=
    (lt_div_iff₀ ht).mpr ((div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hm)
  obtain ⟨hM, hb⟩ := max_lt_iff.mp h
  have hB := (div_pos hq hd).trans hb
  have he : q / B < d := by
    rw [div_lt_iff₀ hB, mul_comm d]
    exact (div_lt_iff₀ hd).mp hb
  refine ⟨B, t, m, hB, hM, div_mul_cancel₀ _ ht.ne', ?_, ?_⟩
  · linarith only [(lt_min_iff.mp he).1]
  · linarith only [(lt_min_iff.mp he).2]

theorem two_roots {B a b t : ℝ} (hB : 0 < B)
    (ha : a < t) (hb : t < b)
    (hs : g B a < 0) (ht : 0 < g B t) (he : g B b < 0) :
    (2 : ℝ) ≤ ((zerosOn (f B) (Icc a b)).ncard : ℝ) := by
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo ha.le (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Ioo (g B a) (g B t) from ⟨hs, ht⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo' hb.le (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Ioo (g B b) (g B t) from ⟨he, ht⟩)
  have hfin := (interval_estimate_f hB (J := Icc a b) ordConnected_Icc).1
  have hcard : 2 ≤ (zerosOn (f B) (Icc a b)).ncard := by
    apply (Set.one_lt_ncard hfin).mpr
    refine ⟨x, ⟨⟨hx.1.le, (hx.2.trans hb).le⟩, (zero_iff B x).mpr hx'⟩,
      y, ⟨⟨(ha.trans hy.1).le, hy.2.le⟩, (zero_iff B y).mpr hy'⟩, (hx.2.trans hy.1).ne⟩
  exact_mod_cast hcard

end ErrorAux

/-- No constant below two can bound the discrepancy, even for arbitrarily
    large frequencies and closed bounded intervals. -/
theorem sharp_error_closed (C M : ℝ) (hC : C < 2) :
    ∃ B : ℝ, 0 < B ∧ M < B ∧ ∃ a b : ℝ, a < b ∧ Icc a b ⊆ window ∧
      C < ((zerosOn (f B) (Icc a b)).ncard : ℝ) - B/π * clippedLength (Icc a b) := by
  have hp := Real.pi_pos
  have hq0 : 0 < min π ((2 - C) * π / 2) :=
    lt_min hp (div_pos (mul_pos (sub_pos.mpr hC) hp) (by norm_num))
  obtain ⟨q, hq, hm⟩ := exists_between hq0
  obtain ⟨hπ, hc⟩ := lt_min_iff.mp hm
  obtain ⟨u, v, hu, huv, henv⟩ := ErrorAux.near_endpoint hq hπ.le
  obtain ⟨B, t, m, hB, hM, ht, hl, hr⟩ := ErrorAux.tune_peak hu huv hq M
  let a := t - q / B
  let b := t + q / B
  have ha : a < t := sub_lt_self _ (div_pos hq hB)
  have hb : t < b := lt_add_of_pos_right _ (div_pos hq hB)
  have hab := ha.trans hb
  have hsub : Icc a b ⊆ Ioo u v := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hs : g B a < 0 := by
    have h' := (henv a (hsub (left_mem_Icc.mpr hab.le))).1
    unfold g a
    rw [mul_sub, ht, mul_div_cancel₀ _ hB.ne', Real.cos_nat_mul_two_pi_sub]
    exact sub_neg.mpr h'
  have hmid : 0 < g B t := by
    have h' := (henv t (hsub ⟨ha.le, hb.le⟩)).2
    unfold g
    rw [ht, Real.cos_nat_mul_two_pi, mul_one]
    exact sub_pos.mpr h'
  have he : g B b < 0 := by
    have h' := (henv b (hsub (right_mem_Icc.mpr hab.le))).1
    unfold g b
    rw [mul_add, ht, mul_div_cancel₀ _ hB.ne', add_comm, Real.cos_add_nat_mul_two_pi]
    exact sub_neg.mpr h'
  have hcard := ErrorAux.two_roots hB ha hb hs hmid he
  have hwin : Icc a b ⊆ window :=
    fun x hx => (T_le_two_iff x).mp (henv x (hsub hx)).2.le
  have hlength : B/π * clippedLength (Icc a b) = 2*q/π := by
    rw [clippedLength, inter_eq_self_of_subset_left hwin, csSup_Icc hab.le, csInf_Icc hab.le]
    unfold a b
    field_simp
    ring
  have hsmall : 2*q/π < 2-C := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [hc]
  refine ⟨B, hB, hM, a, b, hab, hwin, ?_⟩
  rw [hlength]
  linarith only [hsmall, hcard]

theorem sharp_error (C M : ℝ) (hC : C < 2) :
    ∃ B : ℝ, 0 < B ∧ M < B ∧ ∃ J : Set ℝ, J.OrdConnected ∧
      C < ((zerosOn (f B) J).ncard : ℝ) - B/π * clippedLength J := by
  obtain ⟨B, hB, hM, a, b, _, _, h⟩ := sharp_error_closed C M hC
  exact ⟨B, hB, hM, Icc a b, ordConnected_Icc, h⟩

end Shapiro
