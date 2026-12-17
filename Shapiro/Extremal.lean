import Shapiro.Distribution
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The extremal question for five prescribed real parts

The lower-bound witnesses require no external strip estimate. In the
liminf and limsup statement the needed specialization of the external
strip estimate is a named hypothesis of the theorem.
-/

noncomputable section
open Real Set Filter
open scoped Topology
namespace Shapiro

/-- Exponents are indexed by their real parts in the same order as the
five-term counterexample. All five coefficients must be nonzero. -/
def PrescribedFive (a c : Fin 5 → ℂ) : Prop :=
  (∀ i, (a i).re = (![0, -1, 1, -2, 2] : Fin 5 → ℝ) i) ∧ (∀ i, c i ≠ 0)

def spectralLengthOf (a : Fin 5 → ℂ) : ℝ :=
  sInf (Set.range (fun σ : Equiv.Perm (Fin 5) =>
    dist (a (σ 0)) (a (σ 1)) + dist (a (σ 1)) (a (σ 2)) +
    dist (a (σ 2)) (a (σ 3)) + dist (a (σ 3)) (a (σ 4))))

theorem spectralLengthOf_spectrum (B : ℝ) :
    spectralLengthOf (spectrum B) = spectralLength B := rfl

def fiveCounts (L : ℝ) : Set ℝ :=
  {z | ∃ a c : Fin 5 → ℂ, PrescribedFive a c ∧ spectralLengthOf a ≤ L ∧
    (zerosOn (waveSum a c) univ).Finite ∧ z = ((zerosOn (waveSum a c) univ).ncard : ℝ)}

/-- The real supremum is used only where nonemptiness and boundedness are proved. -/
def extremalCount (L : ℝ) : ℝ := sSup (fiveCounts L)

/-- The explicit choice B = (L − 9) / 3 works at every length L > 9. -/
theorem length_budget_witness (L : ℝ) (hL : 9 < L) :
    ∃ B : ℝ, 0 < B ∧ spectralLength B ≤ L ∧
      ((zerosOn (f B) univ).ncard : ℝ) ∈ fiveCounts L ∧
      2 * log (1 + √2) / (3 * π) * L - (5/2 + 6 * log (1 + √2) / π)
        ≤ ((zerosOn (f B) univ).ncard : ℝ) := by
  let B := (L - 9) / 3
  have hB : 0 < B := div_pos (sub_pos.mpr hL) (by norm_num)
  have hb : spectralLength B ≤ L := by
    apply (spectralLength_le_linear B hB.le).trans_eq
    dsimp [B]
    ring
  obtain ⟨hfin, hcount⟩ := total_zero_estimate hB
  refine ⟨B, hB, hb, ⟨spectrum B, coeff, ⟨spectrum_re B, coeff_ne_zero⟩, hb, hfin, rfl⟩, ?_⟩
  calc
    _ = (2 * log (1 + √2) / π) * B - 5/2 := by
      dsimp [B]
      have hp := Real.pi_pos
      field_simp
      ring
    _ ≤ _ := by linarith only [(abs_le.mp hcount).1]

/-- The k = 5 and Θ = 1 strip bound for distinct zeros, treated as a hypothesis. -/
def StripBoundFive : Prop :=
  ∀ a c : Fin 5 → ℂ, PrescribedFive a c →
    (zerosOn (waveSum a c) univ).Finite ∧
    ((zerosOn (waveSum a c) univ).ncard : ℝ) ≤ 16 + 8 * log 3 / π * spectralLengthOf a

theorem extremalCount_lower {L : ℝ} (hL : 9 < L) (hb : BddAbove (fiveCounts L)) :
    2 * log (1 + √2) / (3 * π) * L - (5/2 + 6 * log (1 + √2) / π)
      ≤ extremalCount L := by
  obtain ⟨_, _, _, hmem, h⟩ := length_budget_witness L hL
  exact h.trans (le_csSup hb hmem)

theorem extremalCount_upper (hStrip : StripBoundFive) {L : ℝ} (hL : 9 < L) :
    BddAbove (fiveCounts L) ∧ extremalCount L ≤ 16 + 8 * log 3 / π * L := by
  have hpos : 0 ≤ 8 * log 3 / π := by
    have := Real.log_pos (show 1 < (3 : ℝ) by norm_num)
    positivity
  have hu : ∀ z ∈ fiveCounts L, z ≤ 16 + 8 * log 3 / π * L := by
    rintro _ ⟨a, c, hac, hlen, _, rfl⟩
    exact (hStrip a c hac).2.trans (by gcongr)
  obtain ⟨_, _, _, hmem, _⟩ := length_budget_witness L hL
  exact ⟨⟨_, hu⟩, csSup_le ⟨_, hmem⟩ hu⟩

/-- Corollary 4.2, conditional on the external upper bound for five terms. -/
theorem extremal_limits (hStrip : StripBoundFive) :
    2 * log (1 + √2) / (3 * π) ≤ liminf (fun L => extremalCount L / L) atTop ∧
    liminf (fun L => extremalCount L / L) atTop ≤ limsup (fun L => extremalCount L / L) atTop ∧
    limsup (fun L => extremalCount L / L) atTop ≤ 8 * log 3 / π := by
  let c := 2 * log (1 + √2) / (3 * π)
  let d := 8 * log 3 / π
  let e := 5/2 + 6 * log (1 + √2) / π
  have hl : Tendsto (fun L : ℝ => c - e/L) atTop (𝓝 c) := by
    have hz : Tendsto (fun L : ℝ => e/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := c)).sub hz
  have hu : Tendsto (fun L : ℝ => 16/L + d) atTop (𝓝 d) := by
    have hz : Tendsto (fun L : ℝ => 16/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using hz.add (tendsto_const_nhds (x := d))
  have h₁ : (fun L => c - e/L) ≤ᶠ[atTop] (fun L => extremalCount L / L) := by
    filter_upwards [eventually_gt_atTop (9 : ℝ)] with L hL
    have hp : 0 < L := by linarith
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    exact extremalCount_lower hL (extremalCount_upper hStrip hL).1
  have h₂ : (fun L => extremalCount L / L) ≤ᶠ[atTop] (fun L => 16/L + d) := by
    filter_upwards [eventually_gt_atTop (9 : ℝ)] with L hL
    have hp : 0 < L := by linarith
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    exact (extremalCount_upper hStrip hL).2
  have hge := hl.isBoundedUnder_ge.mono_ge h₁
  have hle := hu.isBoundedUnder_le.mono_le h₂
  exact ⟨hl.liminf_eq.symm.le.trans
      (liminf_le_liminf h₁ hl.isBoundedUnder_ge hle.isCoboundedUnder_ge),
    liminf_le_limsup hle hge,
    (limsup_le_limsup h₂ hge.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le⟩

end Shapiro
