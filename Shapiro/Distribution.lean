import Shapiro.Interval
import Shapiro.Length
import Shapiro.Main

/-!
# Limiting distribution and spectral growth

The counting results in this module count distinct real zeros. The estimate
for normalized counts has a constant independent of both interval endpoints.
-/

noncomputable section
open Real Set Filter
open scoped Topology

namespace Shapiro

/-- The length of the intersection with the fixed window. The real supremum
and infimum of the empty set are both zero. -/
def clippedLength (J : Set ℝ) : ℝ :=
  sSup (J ∩ window) - sInf (J ∩ window)

theorem window_width_pos : 0 < 2 * log (1 + √2) := by
  have h : 0 < log (1 + √2) := log_pos (by linarith [Real.sqrt_pos.mpr (show 0 < (2 : ℝ) by norm_num)])
  positivity

theorem clippedLength_univ : clippedLength univ = 2 * log (1 + √2) := by
  have h : log (2 - √2) ≤ log (2 + √2) := by
    linarith [window_length, window_width_pos]
  rw [clippedLength, univ_inter, window, csSup_Icc h, csInf_Icc h, window_length]

theorem interval_estimate_f {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    (zerosOn (f B) J).Finite ∧
      |((zerosOn (f B) J).ncard : ℝ) - B/π * clippedLength J| ≤ 5/2 := by
  have he : zerosOn (f B) J = {x ∈ J | g B x = 0} := by
    ext x
    exact and_congr_right (fun _ => zero_iff B x)
  rw [he]
  exact interval_estimate hB hJ

theorem total_zero_estimate {B : ℝ} (hB : 0 < B) :
    (zerosOn (f B) univ).Finite ∧
      |((zerosOn (f B) univ).ncard : ℝ) - (2 * log (1 + √2) / π) * B| ≤ 5/2 := by
  have h := interval_estimate_f hB (J := univ) ordConnected_univ
  rw [clippedLength_univ, show B/π * (2 * log (1 + √2)) = 2 * log (1 + √2) / π * B by ring] at h
  exact h

/-- The denominator of the normalized count is genuinely positive for every B > 0. -/
theorem total_zero_pos {B : ℝ} (hB : 0 < B) :
    0 < ((zerosOn (f B) univ).ncard : ℝ) := by
  obtain ⟨x, _, _, hx, _⟩ := Peaks.local_lower hB (m := 0) (by norm_num [T])
  exact Nat.cast_pos.mpr ((Set.ncard_pos (total_zero_estimate hB).1).mpr
    ⟨x, Set.mem_univ _, (zero_iff B x).mpr hx⟩)

theorem tendsto_of_abs_sub_le_div {u : ℝ → ℝ} {a C : ℝ}
    (h : ∀ B : ℝ, 0 < B → |u B - a| ≤ C/B) : Tendsto u atTop (𝓝 a) := by
  have ht : Tendsto (fun B : ℝ => C/B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Real.dist_eq]
  exact h B hB

theorem total_zero_limit :
    Tendsto (fun B : ℝ => ((zerosOn (f B) univ).ncard : ℝ) / B)
      atTop (𝓝 (2 * log (1 + √2) / π)) := by
  apply tendsto_of_abs_sub_le_div (C := 5/2)
  intro B hB
  rw [div_sub' hB.ne', mul_comm B, abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right (total_zero_estimate hB).2 hB.le

/-- Combining the two counting errors uses only that the observed mass lies in [0,1]. -/
theorem normalize_discrepancy {m n b l w : ℝ}
    (hm : 0 ≤ m) (hn : 0 < n) (hmn : m ≤ n) (hb : 0 < b) (hw : 0 < w)
    (h : |m - b*l| ≤ 5/2) (ht : |n - b*w| ≤ 5/2) :
    |m/n - l/w| ≤ 5/(b*w) := by
  have hrat : |m/n| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hm hn.le), div_le_iff₀ hn, one_mul]
    exact hmn
  have h₂ : |(m/n) * (n - b*w)| ≤ 5/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hrat (abs_nonneg _)).trans (by simpa using ht)
  rw [le_div_iff₀ (mul_pos hb hw)]
  calc
    _ = |(m/n - l/w) * (b*w)| := by rw [abs_mul, abs_of_pos (mul_pos hb hw)]
    _ = |(m - b*l) - (m/n) * (n - b*w)| := by
      congr 1
      field_simp
      ring
    _ ≤ |m - b*l| + |(m/n) * (n - b*w)| := abs_sub _ _
    _ ≤ 5 := by linarith

/-- Uniform quantitative form of the convergence on all intervals. -/
theorem distribution_bound {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    |((zerosOn (f B) J).ncard : ℝ) / (zerosOn (f B) univ).ncard -
      clippedLength J / (2 * log (1 + √2))| ≤ (5 * π / (2 * log (1 + √2))) / B := by
  have hU := interval_estimate_f hB (J := univ) ordConnected_univ
  rw [clippedLength_univ] at hU
  have hs : zerosOn (f B) J ⊆ zerosOn (f B) univ := fun _ hx => ⟨mem_univ _, hx.2⟩
  have hm := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard hs hU.1)
  apply (normalize_discrepancy (Nat.cast_nonneg _) (total_zero_pos hB) hm
    (div_pos hB Real.pi_pos) window_width_pos (interval_estimate_f hB hJ).2 hU.2).trans_eq
  have hp := Real.pi_pos
  have hw := window_width_pos
  field_simp

theorem distribution_limit {J : Set ℝ} (hJ : J.OrdConnected) :
    Tendsto (fun B : ℝ => ((zerosOn (f B) J).ncard : ℝ) / (zerosOn (f B) univ).ncard)
      atTop (𝓝 (clippedLength J / (2 * log (1 + √2)))) :=
  tendsto_of_abs_sub_le_div (C := 5 * π / (2 * log (1 + √2)))
    (fun _ hB => distribution_bound hB hJ)

/-- Proposition 4.1. The factor multiplying the spectral length is the inverse
of the least gap between the real parts. -/
theorem zero_spectral_limit :
    Tendsto (fun B : ℝ => ((zerosOn (f B) univ).ncard : ℝ) /
      (spectralLength B * (leastRealGap B)⁻¹))
      atTop (𝓝 (2 * log (1 + √2) / (3 * π))) := by
  have h := total_zero_limit.div spectralLength_limit (by norm_num)
  rw [show 2 * log (1 + √2) / π / 3 = 2 * log (1 + √2) / (3 * π) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  rw [Pi.div_apply, leastRealGap_eq_one, inv_one, mul_one, div_div_div_cancel_right₀ hB.ne']

end Shapiro
