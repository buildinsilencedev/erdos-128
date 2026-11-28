import CutContinuity
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter Topology

namespace Erdos128Strip
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ordered measurable-rectangle cut norm of a bounded kernel. -/
def cutNorm (μ : Measure Ω) (K : Ω × Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ S T : Set Ω, MeasurableSet S ∧ MeasurableSet T ∧
    |∫ p in S ×ˢ T, K p ∂(μ.prod μ)| = r}

theorem rectangleBound_cutNorm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω × Ω → ℝ) (hb : ∀ p, |K p| ≤ 1) :
    RectangleBound μ K (cutNorm μ K) := by
  intro A B hA hB
  unfold cutNorm
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨S,T,hS,hT,rfl⟩
    rw [← integral_indicator (hS.prod hT)]
    have htest : ∀ p, |(S ×ˢ T).indicator K p| ≤ 1 := by
      intro p
      by_cases hp : p ∈ S ×ˢ T <;> simp [hp,hb p]
    have h := norm_integral_le_of_norm_le (μ := μ.prod μ) (integrable_const (1 : ℝ))
      (Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact htest p))
    simpa [Real.norm_eq_abs] using h
  · exact ⟨A,B,hA,hB,rfl⟩

theorem half_inf_cutNorm_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W U : Ω × Ω → ℝ) (hW : Measurable W) (hU : Measurable U)
    (hbW : ∀ p, 0 ≤ W p ∧ W p ≤ 1) (hbU : ∀ p, 0 ≤ U p ∧ U p ≤ 1) :
    |halfInf μ W-halfInf μ U| ≤ cutNorm μ (fun p => W p-U p)/2 := by
  apply cut_half_inf_continuity μ W U hW hU hbW hbU
  apply rectangleBound_cutNorm
  intro p
  rw [abs_le]
  constructor <;> linarith [(hbW p).1,(hbW p).2,(hbU p).1,(hbU p).2]

/-- Same-space cut convergence suffices for convergence of the half infima. -/
theorem half_inf_tendsto_of_cutNorm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℕ → Ω × Ω → ℝ) (U : Ω × Ω → ℝ)
    (hW : ∀ j, Measurable (W j)) (hU : Measurable U)
    (hbW : ∀ j p, 0 ≤ W j p ∧ W j p ≤ 1) (hbU : ∀ p, 0 ≤ U p ∧ U p ≤ 1)
    (hcut : Tendsto (fun j => cutNorm μ (fun p => W j p-U p)) atTop (𝓝 0)) :
    Tendsto (fun j => halfInf μ (W j)) atTop (𝓝 (halfInf μ U)) := by
  have hsmall : Tendsto (fun j => cutNorm μ (fun p => W j p-U p)/2) atTop (𝓝 0) := by
    simpa only [zero_div] using hcut.div_const (2 : ℝ)
  have hLo : Tendsto (fun j => halfInf μ U-cutNorm μ (fun p => W j p-U p)/2)
      atTop (𝓝 (halfInf μ U)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  have hHi : Tendsto (fun j => halfInf μ U+cutNorm μ (fun p => W j p-U p)/2)
      atTop (𝓝 (halfInf μ U)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi ?_ ?_
  · intro j
    have h := (abs_le.mp (half_inf_cutNorm_bound μ (W j) U (hW j) hU (hbW j) hbU)).1
    linarith only [h]
  · intro j
    have h := (abs_le.mp (half_inf_cutNorm_bound μ (W j) U (hW j) hU (hbW j) hbU)).2
    linarith only [h]

end
end Erdos128Strip
