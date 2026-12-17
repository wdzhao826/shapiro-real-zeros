import Shapiro.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Spectral length for the five characteristic roots

The path is open. Each permutation gives four actual Euclidean line segments.
The infimum over these permutations is attained.
-/

noncomputable section
open Filter
open scoped Topology
namespace Shapiro

def leastRealGap (B : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ i j : Fin 5, i ≠ j ∧ d = |(spectrum B i).re - (spectrum B j).re|}

theorem leastRealGap_eq_one (B : ℝ) : leastRealGap B = 1 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, 1, by decide, by norm_num [spectrum_re]⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [spectrum_re, spectrum_re]
    fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim | norm_num)

/-- Length of the open polygonal path through the spectrum in the prescribed order. -/
def pathLength (B : ℝ) (σ : Equiv.Perm (Fin 5)) : ℝ :=
  let z := fun i => spectrum B (σ i)
  dist (z 0) (z 1) + dist (z 1) (z 2) + dist (z 2) (z 3) + dist (z 3) (z 4)

def spectralLength (B : ℝ) : ℝ := sInf (Set.range (pathLength B))

theorem spectralLength_attained (B : ℝ) :
    ∃ σ, pathLength B σ = spectralLength B :=
  (Set.range_nonempty (pathLength B)).csInf_mem (Set.finite_range (pathLength B))

theorem spectralLength_le_pathLength (B : ℝ) (σ : Equiv.Perm (Fin 5)) :
    spectralLength B ≤ pathLength B σ :=
  csInf_le (Set.finite_range (pathLength B)).bddBelow (Set.mem_range_self σ)

/-- The projected displacement between any two visited points is at most the path length. -/
private theorem im_sub_le_length (z : Fin 5 → ℂ) (i j : Fin 5) :
    (z i).im - (z j).im ≤
      dist (z 0) (z 1) + dist (z 1) (z 2) + dist (z 2) (z 3) + dist (z 3) (z 4) := by
  have step (a b : Fin 5) : (z a).im - (z b).im ≤ dist (z a) (z b) ∧
      (z b).im - (z a).im ≤ dist (z a) (z b) := by
    constructor
    · rw [dist_eq_norm, ← Complex.sub_im]
      exact Complex.im_le_norm _
    · rw [dist_comm, dist_eq_norm, ← Complex.sub_im]
      exact Complex.im_le_norm _
  obtain ⟨h01, h10⟩ := step 0 1
  obtain ⟨h12, h21⟩ := step 1 2
  obtain ⟨h23, h32⟩ := step 2 3
  obtain ⟨h34, h43⟩ := step 3 4
  have ids : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases ids i with rfl | rfl | rfl | rfl | rfl <;>
    rcases ids j with rfl | rfl | rfl | rfl | rfl <;>
    linarith only [h01, h10, h12, h21, h23, h32, h34, h43]

theorem pathLength_lower (B : ℝ) (σ : Equiv.Perm (Fin 5)) :
    3 * B ≤ pathLength B σ := by
  have h := im_sub_le_length (fun i => spectrum B (σ i)) (σ.symm 0) (σ.symm 1)
  simp only [Equiv.apply_symm_apply] at h
  have d : (spectrum B 0).im - (spectrum B 1).im = 3 * B := by
    norm_num [spectrum, Complex.mul_im, Complex.mul_re]
    ring
  rw [d] at h
  exact h

/-- This permutation visits -1-iB, 1-iB, 2, -2, 2iB in order. -/
def explicitPath : Equiv.Perm (Fin 5) :=
  (Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 4))

private theorem dist_formula (z w : ℂ) :
    dist z w = Real.sqrt ((z.re - w.re)^2 + (z.im - w.im)^2) := by
  rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      sq, sq]

theorem explicitPath_length (B : ℝ) :
    pathLength B explicitPath = 6 + 3 * Real.sqrt (1 + B^2) := by
  have p2 : spectrum B 2 = 1 - Complex.I * (B : ℂ) := rfl
  have p3 : spectrum B 3 = -2 := rfl
  have p4 : spectrum B 4 = 2 := rfl
  have h12 : dist (spectrum B 1) (spectrum B 2) = 2 := by
    rw [p2, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num [spectrum, Complex.mul_re, Complex.mul_im]
  have h24 : dist (spectrum B 2) (spectrum B 4) = Real.sqrt (1 + B^2) := by
    rw [p2, p4, dist_formula]
    congr 1
    norm_num [Complex.mul_re, Complex.mul_im]
  have h43 : dist (spectrum B 4) (spectrum B 3) = 4 := by
    rw [p4, p3, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  have h30 : dist (spectrum B 3) (spectrum B 0) = 2 * Real.sqrt (1 + B^2) := by
    rw [p3, dist_formula, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    norm_num [spectrum, Complex.mul_re, Complex.mul_im]
    ring
  unfold pathLength
  dsimp only
  rw [show explicitPath 0 = 1 by decide, show explicitPath 1 = 2 by decide,
      show explicitPath 2 = 4 by decide, show explicitPath 3 = 3 by decide,
      show explicitPath 4 = 0 by decide, h12, h24, h43, h30]
  ring

theorem spectralLength_bounds (B : ℝ) :
    3 * B ≤ spectralLength B ∧ spectralLength B ≤ 6 + 3 * Real.sqrt (1 + B^2) := by
  constructor
  · obtain ⟨σ, h⟩ := spectralLength_attained B
    exact h ▸ pathLength_lower B σ
  · exact (spectralLength_le_pathLength B explicitPath).trans_eq (explicitPath_length B)

theorem spectralLength_le_linear (B : ℝ) (hB : 0 ≤ B) :
    spectralLength B ≤ 3 * B + 9 := by
  have h : Real.sqrt (1 + B^2) ≤ B + 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  linarith [(spectralLength_bounds B).2]

theorem spectralLength_limit :
    Tendsto (fun B : ℝ => spectralLength B / B) atTop (𝓝 3) := by
  have h : Tendsto (fun B : ℝ => 3 + 9 / B) atTop (𝓝 3) := by
    have h₀ : Tendsto (fun B : ℝ => 9 / B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact (le_div_iff₀ hB).mpr (spectralLength_bounds B).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [div_le_iff₀ hB, add_mul, div_mul_cancel₀ _ hB.ne']
    exact spectralLength_le_linear B hB.le

end Shapiro
