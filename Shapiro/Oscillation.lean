import Shapiro.Exact

/-! # Arbitrarily many zeros for a continuous envelope near the origin -/

noncomputable section
namespace Shapiro

open Set Real Filter Topology ExactAux

/-- A continuous real envelope R with |R(0)| < 2 admits arbitrarily many
    intersections with the cosine of a suitable positive integer frequency.
    Each intersection is chosen in a different open half-period. -/
theorem oscillation (R : ℝ → ℝ) (hR : Continuous R) (h0 : |R 0| < 2) (N : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∃ z : Fin N → ℝ, Function.Injective z ∧
      ∀ i, z i ∈ Set.Icc (0 : ℝ) (Real.pi / 5) ∧
        2 * Real.cos ((B : ℝ) * z i) - R (z i) = 0 := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |R x| < 2 :=
    hR.abs.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨B, hb⟩ := exists_nat_gt (max (5 * (N : ℝ)) ((N : ℝ) * π / δ))
  obtain ⟨hB₁, hB₂⟩ := max_lt_iff.mp hb
  have hB : (0 : ℝ) < B := lt_of_le_of_lt (by positivity) hB₁
  have hcutδ : cut B N < δ := by
    apply (div_lt_iff₀ hB).mpr
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hB₂
  have htop : cut B N ≤ π / 5 := by
    apply (div_le_iff₀ hB).mpr
    linarith only [mul_lt_mul_of_pos_right hB₁ Real.pi_pos]
  have lower (j : ℕ) : 0 ≤ cut B j := by
    rw [← cut_zero (B : ℝ)]
    exact (cut_strict hB).monotone (Nat.zero_le _)
  have bounds (j : ℕ) (hj : j ≤ N) : -2 < R (cut B j) ∧ R (cut B j) < 2 := by
    apply abs_lt.mp
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lower j)]
    exact ((cut_strict hB).monotone hj).trans_lt hcutδ
  let F := fun x : ℝ => 2 * cos ((B : ℝ) * x) - R x
  have hc : Continuous F := by unfold F; fun_prop
  have hv (j : ℕ) : F (cut B j) = 2 * (-1 : ℝ) ^ j - R (cut B j) := by
    unfold F
    rw [cut_mul hB]
    have he : cos ((j : ℝ) * π) = (-1 : ℝ) ^ j := by
      simpa using Real.cos_add_nat_mul_pi 0 j
    rw [he]
  have cell (i : Fin N) :
      ∃ x ∈ Ioo (cut B i.val) (cut B (i.val + 1)), F x = 0 := by
    have hlt := cut_strict hB (Nat.lt_succ_self i.val)
    obtain ⟨hl, hl'⟩ := bounds i.val i.isLt.le
    obtain ⟨hu, hu'⟩ := bounds (i.val + 1) i.isLt
    have ha := hv i.val
    have hb' := hv (i.val + 1)
    rw [pow_succ] at hb'
    rcases neg_one_pow_eq_or ℝ i.val with h | h
    · rw [h] at ha hb'
      have hs : (0 : ℝ) ∈ Ioo (F (cut B (i.val + 1))) (F (cut B i.val)) :=
        ⟨by linarith only [hb', hu], by linarith only [ha, hl']⟩
      exact intermediate_value_Ioo' hlt.le hc.continuousOn hs
    · rw [h] at ha hb'
      have hs : (0 : ℝ) ∈ Ioo (F (cut B i.val)) (F (cut B (i.val + 1))) :=
        ⟨by linarith only [ha, hl], by linarith only [hb', hu']⟩
      exact intermediate_value_Ioo hlt.le hc.continuousOn hs
  let z : Fin N → ℝ := fun i => Classical.choose (cell i)
  have spec (i : Fin N) :
      z i ∈ Ioo (cut B i.val) (cut B (i.val + 1)) ∧ F (z i) = 0 :=
    Classical.choose_spec (cell i)
  have hs : StrictMono z := by
    intro i j hij
    exact (spec i).1.2.trans_le
      (((cut_strict hB).monotone (show i.val + 1 ≤ j.val from hij)).trans (spec j).1.1.le)
  refine ⟨B, Nat.cast_pos.mp hB, z, hs.injective, ?_⟩
  intro i
  exact ⟨⟨(lower i.val).trans (spec i).1.1.le,
    (spec i).1.2.le.trans (((cut_strict hB).monotone i.isLt).trans htop)⟩, (spec i).2⟩

end Shapiro
