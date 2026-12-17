import Shapiro.Window
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval

/-!
# Counting distinct zeros on every real interval

We measure positions in units of one period. At a root the distance to the
nearest peak is at most one eighth of a period. Each peak has at most two
roots and each peak interior to the window has two. We count integer peak
indices in the enlarged and contracted intervals, including the boundary
uncertainty in both estimates.
-/

noncomputable section

namespace Shapiro
open Real Set

namespace Peaks

/-- Number of periods per unit length. -/
def ν (B : ℝ) := B / (2 * π)

/-- Index of the nearest cosine maximum. -/
def idx (B x : ℝ) : ℤ := round (ν B * x)

theorem ν_pos {B : ℝ} (hB : 0 < B) : 0 < ν B := by
  unfold ν
  positivity

theorem T_lower (x : ℝ) : √2 ≤ T x := by
  have ht := one_lt_T x
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith, by rw [T_square]; exact le_add_of_nonneg_right (sq_nonneg _)⟩

private theorem phase_eq (B x : ℝ) (m : ℤ) :
    (ν B * x - m) * (2 * π) = B * x - m * (2 * π) := by
  unfold ν
  have hp := pi_pos
  field_simp

private theorem phase_cos (B x : ℝ) (m : ℤ) :
    cos ((ν B * x - m) * (2 * π)) = cos (B * x) := by
  rw [phase_eq, cos_sub_int_mul_two_pi]

/-- At a root, the nearest cosine maximum is at most 1/8 of a period away. -/
theorem close {B x : ℝ} (hx : g B x = 0) :
    |ν B * x - idx B x| ≤ 1/8 := by
  let r := ν B * x - idx B x
  have hr : |r| ≤ 1/2 := abs_sub_round (ν B * x)
  have hp := pi_pos
  have hb : |r| * (2 * π) ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right hr hp.le]
  by_contra! h
  have hd : 1/8 < |r| := h
  have ha : π / 4 < |r| * (2 * π) := by
    nlinarith [mul_lt_mul_of_pos_right hd hp]
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hb ha
  have he : |r| * (2 * π) = |r * (2 * π)| := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  rw [he, Real.cos_abs, Real.cos_pi_div_four] at hcos
  change cos ((ν B * x - idx B x) * (2 * π)) < √2 / 2 at hcos
  rw [phase_cos] at hcos
  unfold g at hx
  linarith [T_lower x]

private theorem phase_mem {B x : ℝ} {m : ℤ}
    (hx : g B x = 0) (hm : idx B x = m) :
    B * x - m * (2 * π) ∈ Icc (-(π/2)) (π/2) := by
  have h := close hx
  rw [hm, abs_le] at h
  rw [← phase_eq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h.1 pi_pos.le, pi_pos]
  · nlinarith [mul_le_mul_of_nonneg_right h.2 pi_pos.le, pi_pos]

private theorem T_convex {x z a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1) :
    T (a * x + b * z) ≤ a * T x + b * T z := by
  have h₁ := convexOn_exp.2 (mem_univ x) (mem_univ z) ha.le hb.le hs
  have h₂ := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-z)) ha.le hb.le hs
  simp only [smul_eq_mul] at h₁ h₂
  rw [show a * -x + b * -z = -(a * x + b * z) by ring] at h₂
  unfold T
  linarith

set_option maxHeartbeats 800000 in
private theorem no_three_aux {B x y z : ℝ} {m : ℤ} (hB : 0 < B)
    (hx : g B x = 0 ∧ idx B x = m) (hy : g B y = 0 ∧ idx B y = m)
    (hz : g B z = 0 ∧ idx B z = m) (hxy : x < y) (hyz : y < z) : False := by
  have hxz := hxy.trans hyz
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 < a := div_pos (sub_pos.mpr hyz) (sub_pos.mpr hxz)
  have hb : 0 < b := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hxz)
  have hz' := sub_pos.mpr hxz
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have he : a*x+b*z = y := by unfold a b; field_simp; ring
  have hne : B*x-m*(2*π) ≠ B*z-m*(2*π) :=
    by linarith [mul_lt_mul_of_pos_left hxz hB]
  have hc := strictConcaveOn_cos_Icc.2 (phase_mem hx.1 hx.2) (phase_mem hz.1 hz.2)
    hne ha hb hs
  simp only [smul_eq_mul] at hc
  have hw : a * (B*x-m*(2*π)) + b * (B*z-m*(2*π)) = B*y-m*(2*π) := by
    linear_combination B * he - (m * (2 * π)) * hs
  rw [hw, cos_sub_int_mul_two_pi, cos_sub_int_mul_two_pi, cos_sub_int_mul_two_pi] at hc
  have ht := T_convex (x := x) (z := z) ha hb hs
  rw [he] at ht
  have hx' := hx.1
  have hy' := hy.1
  have hz'' := hz.1
  unfold g at hx' hy' hz''
  linarith only [hc, ht, congrArg (fun t => a * t) hx',
    congrArg (fun t => b * t) hz'', hy']

/-- No three distinct roots have the same nearest peak. -/
theorem local_upper {B : ℝ} (hB : 0 < B) {s : Finset ℝ} {m : ℤ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ idx B x = m) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp h
  have ha := hs x hx
  have hb := hs y hy
  have hc := hs z hz
  rcases lt_or_gt_of_ne xy with hxy | hyx
  · rcases lt_or_gt_of_ne yz with hyz | hzy
    · exact no_three_aux hB ha hb hc hxy hyz
    rcases lt_or_gt_of_ne xz with hxz | hzx
    · exact no_three_aux hB ha hc hb hxz hzy
    · exact no_three_aux hB hc ha hb hzx hxy
  · rcases lt_or_gt_of_ne xz with hxz | hzx
    · exact no_three_aux hB hb ha hc hyx hxz
    rcases lt_or_gt_of_ne yz with hyz | hzy
    · exact no_three_aux hB hb hc ha hyz hzx
    · exact no_three_aux hB hc hb ha hzy hyx

private theorem at_band_end {B x : ℝ} (m : ℤ)
    (he : |ν B * x - m| = 1/8) : g B x ≤ 0 := by
  have hc := phase_cos B x m
  rw [← Real.cos_abs, abs_mul, he, abs_of_pos (show 0 < 2 * π by positivity),
    show (1 : ℝ)/8 * (2 * π) = π/4 by ring, cos_pi_div_four] at hc
  unfold g
  linarith [T_lower x]

private theorem idx_of_band {B x : ℝ} {m : ℤ}
    (h₁ : (m : ℝ) - 1/8 ≤ ν B * x) (h₂ : ν B * x ≤ m + 1/8) :
    idx B x = m := by
  unfold idx
  rw [← sub_eq_zero, ← round_sub_intCast, round_eq_zero_iff]
  exact ⟨by linarith, by linarith⟩

/-- Each interior peak contributes two distinct roots of its own. -/
theorem local_lower {B : ℝ} (hB : 0 < B) {m : ℤ} (ht : T (m / ν B) < 2) :
    ∃ x y : ℝ, x < y ∧ g B x = 0 ∧ g B y = 0 ∧ idx B x = m ∧ idx B y = m := by
  let l := (m - 1/8) / ν B
  let c := (m : ℝ) / ν B
  let r := (m + 1/8) / ν B
  have hν := ν_pos hB
  have hl : ν B * l = m - 1/8 := mul_div_cancel₀ _ hν.ne'
  have hc : ν B * c = m := mul_div_cancel₀ _ hν.ne'
  have hr : ν B * r = m + 1/8 := mul_div_cancel₀ _ hν.ne'
  have hlc : l ≤ c := (mul_le_mul_iff_right₀ hν).mp (by linarith)
  have hcr : c ≤ r := (mul_le_mul_iff_right₀ hν).mp (by linarith)
  have hgl : g B l ≤ 0 := at_band_end m (by rw [hl, abs_of_neg (by linarith)]; ring)
  have hgr : g B r ≤ 0 := at_band_end m (by rw [hr, abs_of_pos (by linarith)]; ring)
  have hgc : 0 < g B c := by
    unfold g
    rw [← phase_cos B c m, hc, sub_self, zero_mul, cos_zero]
    change T c < 2 at ht
    linarith
  obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc hlc (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Icc (g B l) (g B c) from ⟨hgl,hgc.le⟩)
  obtain ⟨y,hy,hgy⟩ := intermediate_value_Icc' hcr (continuous_g B).continuousOn
    (show (0 : ℝ) ∈ Icc (g B r) (g B c) from ⟨hgr,hgc.le⟩)
  have hxc : x < c := lt_of_le_of_ne hx.2 (fun h => by rw [h] at hgx; exact hgc.ne' hgx)
  refine ⟨x, y, hxc.trans_le hy.1, hgx, hgy, ?_, ?_⟩
  · apply idx_of_band
    · rw [← hl]
      exact mul_le_mul_of_nonneg_left hx.1 hν.le
    · rw [← hr]
      exact mul_le_mul_of_nonneg_left (hx.2.trans hcr) hν.le
  · apply idx_of_band
    · rw [← hl]
      exact mul_le_mul_of_nonneg_left (hlc.trans hy.1) hν.le
    · rw [← hr]
      exact mul_le_mul_of_nonneg_left hy.2 hν.le

/-- Integer peak indices in the interval dilated by one eighth at each end. -/
def outer (a b : ℝ) := Finset.Icc ⌈a - 1/8⌉ ⌊b + 1/8⌋

/-- Integer peak indices strictly inside the contracted interval. -/
def inner (a b : ℝ) := Finset.Ioo ⌊a + 1/8⌋ ⌈b - 1/8⌉

theorem card_outer {a b : ℝ} (hab : a ≤ b) :
    ((outer a b).card : ℝ) ≤ (b - a) + 5/4 := by
  rw [outer, Int.card_Icc]
  by_cases hz : 0 ≤ ⌊b + 1/8⌋ + 1 - ⌈a - 1/8⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    push_cast
    linarith [Int.floor_le (b + 1/8), Int.le_ceil (a - 1/8)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hz), Nat.cast_zero]
    linarith

private theorem card_inner (a b : ℝ) :
    (b - a) - 5/4 ≤ ((inner a b).card : ℝ) := by
  rw [inner, Int.card_Ioo]
  have h : ((⌈b - 1/8⌉ - ⌊a + 1/8⌋ - 1 : ℤ) : ℝ) ≤
           (((⌈b - 1/8⌉ - ⌊a + 1/8⌋ - 1 : ℤ).toNat) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  push_cast at h
  linarith [Int.floor_le (a + 1/8), Int.le_ceil (b - 1/8)]

theorem idx_outer {B u v x : ℝ} (hB : 0 < B) (hx : g B x = 0)
    (hxu : u ≤ x) (hxv : x ≤ v) : idx B x ∈ outer (ν B * u) (ν B * v) := by
  have hr := abs_le.mp (close hx)
  rw [outer, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hν := ν_pos hB
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hxu hν.le],
         by linarith [mul_le_mul_of_nonneg_left hxv hν.le]⟩

private theorem upper_aux {B u v : ℝ} (hB : 0 < B) {s : Finset ℝ}
    (hs : ∀ x ∈ s, g B x = 0 ∧ x ∈ Icc u v) :
    s.card ≤ (outer (ν B * u) (ν B * v)).card * 2 := by
  let τ := outer (ν B * u) (ν B * v)
  have h : MapsTo (idx B) (↑s) (↑τ) := by
    intro x hx
    obtain ⟨he,hl,hr⟩ := hs x hx
    exact idx_outer hB he hl hr
  rw [Finset.card_eq_sum_card_fiberwise h]
  calc
    _ ≤ ∑ _m ∈ τ, 2 := by
      apply Finset.sum_le_sum
      intro m _
      apply local_upper (B := B) (m := m) hB
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact ⟨(hs x hx).1,he⟩
    _ = τ.card * 2 := by simp

private theorem lower_aux {B u v : ℝ} (hB : 0 < B) {s : Finset ℝ}
    (hi : ∀ x ∈ Ioo u v, T x < 2 ∧ (g B x = 0 → x ∈ s)) :
    (inner (ν B * u) (ν B * v)).card * 2 ≤ s.card := by
  let τ := inner (ν B * u) (ν B * v)
  have hν := ν_pos hB
  calc
    τ.card * 2 = ∑ _m ∈ τ, 2 := by simp
    _ ≤ ∑ m ∈ τ, (s.filter (fun x => idx B x = m)).card := by
      apply Finset.sum_le_sum
      intro m hm
      change m ∈ inner (ν B * u) (ν B * v) at hm
      rw [inner, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil] at hm
      have hc : (m : ℝ) / ν B ∈ Ioo u v := by
        rw [mem_Ioo, lt_div_iff₀ hν, div_lt_iff₀ hν]
        constructor <;> linarith
      obtain ⟨x,y,hxy,hx,hy,hix,hiy⟩ := local_lower hB (hi _ hc).1
      have hs : ∀ z, g B z = 0 → idx B z = m → z ∈ s := by
        intro z hz he
        have hclose := close hz
        rw [he, abs_le] at hclose
        have hmem : z ∈ Ioo u v := by
          constructor
          · apply (mul_lt_mul_iff_right₀ hν).mp
            linarith
          · apply (mul_lt_mul_iff_right₀ hν).mp
            linarith
        exact (hi z hmem).2 hz
      change 1 < (s.filter (fun x => idx B x = m)).card
      exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hs x hx hix,hix⟩,
        y, Finset.mem_filter.mpr ⟨hs y hy hiy,hiy⟩, hxy.ne⟩
    _ ≤ s.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _

/-- The clipped interval is specified just by its endpoints. Endpoints may
or may not be included. -/
theorem estimate {B u v : ℝ} (hB : 0 < B) (huv : u ≤ v) {S : Set ℝ}
    (h₁ : ∀ x ∈ S, g B x = 0 ∧ x ∈ Icc u v)
    (h₂ : ∀ x ∈ Ioo u v, T x < 2 ∧ (g B x = 0 → x ∈ S)) :
    S.Finite ∧ |(S.ncard : ℝ) - B/π * (v-u)| ≤ 5/2 := by
  have hf : S.Finite := by
    by_contra h
    have h' : S.Infinite := h
    obtain ⟨s,hs,hc⟩ := h'.exists_subset_card_eq
      ((outer (ν B * u) (ν B * v)).card * 2 + 1)
    have hupper := upper_aux (u := u) (v := v) (s := s) hB (fun x hx => h₁ x (hs hx))
    omega
  refine ⟨hf, ?_⟩
  have hupper := upper_aux (u := u) (v := v) (s := hf.toFinset) hB
    (fun x hx => h₁ x (hf.mem_toFinset.mp hx))
  have hlower := lower_aux (u := u) (v := v) (s := hf.toFinset) hB
    (fun x hx => ⟨(h₂ x hx).1, fun hg => hf.mem_toFinset.mpr ((h₂ x hx).2 hg)⟩)
  have hu := Nat.cast_le (α := ℝ) |>.mpr hupper
  have hl := Nat.cast_le (α := ℝ) |>.mpr hlower
  push_cast at hu hl
  have hmid : B/π * (v-u) = 2 * (ν B * v - ν B * u) := by
    unfold ν
    have hp := Real.pi_pos
    field_simp
  rw [ncard_eq_toFinset_card _ hf, hmid, abs_le]
  constructor
  · linarith only [hl, card_inner (ν B * u) (ν B * v)]
  · linarith only [hu, card_outer (mul_le_mul_of_nonneg_left huv (ν_pos hB).le)]

end Peaks

/-- Real zeros lie in the fixed window, including its endpoints. -/
theorem root_in_window {B x : ℝ} (hx : g B x = 0) : x ∈ window := by
  apply (T_le_two_iff x).mp
  unfold g at hx
  linarith [Real.cos_le_one (B*x)]

/-- The discrepancy estimate for distinct real zeros. The interval J may be
open, closed, half open, unbounded, empty or a singleton. The clipped length
is zero for empty intersection, since real sSup and sInf of ∅ are zero. -/
theorem interval_estimate {B : ℝ} (hB : 0 < B) {J : Set ℝ} (hJ : J.OrdConnected) :
    {x ∈ J | g B x = 0}.Finite ∧
      |({x ∈ J | g B x = 0}.ncard : ℝ) - B/π * (sSup (J ∩ window) - sInf (J ∩ window))|
        ≤ 5/2 := by
  rcases (J ∩ window).eq_empty_or_nonempty with hempty | hne
  · have hz : {x ∈ J | g B x = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : x ∈ J ∩ window := ⟨hx.1, root_in_window hx.2⟩
      rw [hempty] at hx'
      exact hx'
    rw [hz, hempty]
    norm_num
  have hlow : BddBelow (J ∩ window) :=
    ⟨log (2 - √2), fun _ hx => hx.2.1⟩
  have hhigh : BddAbove (J ∩ window) :=
    ⟨log (2 + √2), fun _ hx => hx.2.2⟩
  apply Peaks.estimate hB (csInf_le_csSup hlow hhigh hne)
  · intro x hx
    have hx' : x ∈ J ∩ window := ⟨hx.1, root_in_window hx.2⟩
    exact ⟨hx.2, csInf_le hlow hx', le_csSup hhigh hx'⟩
  · intro x hx
    obtain ⟨l,hl,hxl⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨r,hr,hxr⟩ := exists_lt_of_lt_csSup hne hx.2
    refine ⟨(T_lt_two_iff x).mpr ⟨hl.2.1.trans_lt hxl, hxr.trans_le hr.2.2⟩,
            fun he => ⟨hJ.out hl.1 hr.1 ⟨hxl.le,hxr.le⟩,he⟩⟩

end Shapiro


