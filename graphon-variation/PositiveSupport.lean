import KernelSemantics

open MeasureTheory Filter

namespace Erdos128StripCompactness

open Erdos128Strip

/-- A zero-energy bounded density gives an independent support of at least its mass. -/
theorem independent_support_of_zero_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω × Ω → ℝ) (hW : Measurable W)
    (hw : ∀ p, 0 ≤ W p ∧ W p ≤ 1) (f : Ω → ℝ) (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hz : kernelEnergy μ W f = 0) :
    ∃ S : Set Ω, MeasurableSet S ∧
      W =ᵐ[(μ.prod μ).restrict (S ×ˢ S)] 0 ∧ (∫ x, f x ∂μ) ≤ μ.real S := by
  let S := {x | 0 < f x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hi : Integrable (fun p : Ω × Ω => W p * f p.1 * f p.2) (μ.prod μ) := by
    apply Integrable.of_bound ((hW.mul (hf.comp measurable_fst)).mul
      (hf.comp measurable_snd)).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change |W p * f p.1 * f p.2| ≤ 1
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hw p).1 (hb _).1) (hb _).1)]
      calc W p * f p.1 * f p.2 ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul (hw p).2 (hb _).2 (hb _).1 zero_le_one)
              (hb _).2 (hb _).1 (by norm_num)
        _ = 1 := by norm_num
  have h0 : ∫ p : Ω × Ω, W p * f p.1 * f p.2 ∂(μ.prod μ) = 0 := by
    unfold kernelEnergy at hz
    linarith only [hz]
  have hp := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p => mul_nonneg (mul_nonneg (hw p).1 (hb _).1) (hb _).1) hi).mp h0
  have hprod : MeasurableSet (S ×ˢ S) := hS.prod hS
  have hr : W =ᵐ[(μ.prod μ).restrict (S ×ˢ S)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' hprod]
    filter_upwards [hp] with p hzero hpS
    have h₁ : 0 < f p.1 := hpS.1
    have h₂ : 0 < f p.2 := hpS.2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right h₂.ne')).resolve_right h₁.ne'
  refine ⟨S, hS, hr, ?_⟩
  have hInd : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
    simpa using (integral_indicator_const (μ := μ) (1 : ℝ) hS)
  rw [← hInd]
  apply integral_mono (integrable_profile μ f hf hb) ((integrable_const (1 : ℝ)).indicator hS)
  intro x
  by_cases hx : x ∈ S
  · simpa [Set.indicator_of_mem hx] using (hb x).2
  · simpa [Set.indicator_of_notMem hx] using
      (le_of_not_gt (show ¬ 0 < f x from hx))

end Erdos128StripCompactness
