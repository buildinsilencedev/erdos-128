import Graphon.CutDistance
import RectangleNorm

open MeasureTheory Filter

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Strip

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def boundedRep (W : Graphon Ω μ) (p : Ω × Ω) : ℝ :=
  max 0 (min 1 (W.toAEEqFun p))

private theorem boundedRep_ae (W : Graphon Ω μ) :
    boundedRep W =ᵐ[μ.prod μ] W.toAEEqFun := by
  filter_upwards [W.ae_mem_Icc] with p hp
  exact (congrArg (max 0) (min_eq_right hp.2)).trans (max_eq_right hp.1)

theorem kernel_energy_congr_ae {U W : Ω × Ω → ℝ} (h : U =ᵐ[μ.prod μ] W) (f : Ω → ℝ) :
    kernelEnergy μ U f = kernelEnergy μ W f := by
  unfold kernelEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with p hp using by rw [hp]

/-- Unordered half energy has the half-cut-norm modulus in Freer's representation. -/
theorem graphon_half_cut_bound (U W : Graphon Ω μ) :
    |halfInf μ U.toAEEqFun - halfInf μ W.toAEEqFun| ≤ Graphon.cutNormDiff U W / 2 := by
  have hm (V : Graphon Ω μ) : Measurable (boundedRep V) :=
    measurable_const.max (measurable_const.min V.toAEEqFun.measurable)
  have hb (V : Graphon Ω μ) (p : Ω × Ω) : 0 ≤ boundedRep V p ∧ boundedRep V p ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hE (V : Graphon Ω μ) : halfInf μ (boundedRep V) = halfInf μ V.toAEEqFun := by
    unfold halfInf
    simp_rw [kernel_energy_congr_ae (boundedRep_ae V)]
  rw [← hE U, ← hE W]
  apply cut_half_inf_continuity μ _ _ (hm U) (hm W) (hb U) (hb W)
  intro S T hS hT
  have he : (∫ p in S ×ˢ T, (boundedRep U p - boundedRep W p) ∂(μ.prod μ)) =
      Graphon.rectIntegralDiff U W S T := by
    apply integral_congr_ae
    exact ae_restrict_of_ae ((boundedRep_ae U).sub (boundedRep_ae W))
  rw [he]
  exact Graphon.abs_rectIntegralDiff_le U W hS hT

private theorem pull_profile (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    {f : Ω → ℝ} (hf : kernelHalf μ f) : kernelHalf μ (f ∘ e) := by
  refine ⟨hf.1.comp e.measurable, fun x => hf.2.1 (e x), ?_⟩
  rw [show (∫ x, (f ∘ e) x ∂μ) = ∫ x, f x ∂μ from he.integral_comp' f, hf.2.2]

theorem graphon_energy_pullback (W : Graphon Ω μ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ μ) (f : Ω → ℝ) :
    kernelEnergy μ (W.pullback e he).toAEEqFun (f ∘ e) = kernelEnergy μ W.toAEEqFun f := by
  rw [kernel_energy_congr_ae (Graphon.pullback_ae W e he)]
  unfold kernelEnergy
  congr 1
  let E : Ω × Ω ≃ᵐ Ω × Ω := e.prodCongr e
  have hE : MeasurePreserving E (μ.prod μ) (μ.prod μ) := he.prod he
  exact hE.integral_comp' (fun p => W.toAEEqFun p * f p.1 * f p.2)

/-- Relabeling by a measure-preserving equivalence preserves the half infimum exactly. -/
theorem graphon_half_pullback (W : Graphon Ω μ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ μ) :
    halfInf μ (W.pullback e he).toAEEqFun = halfInf μ W.toAEEqFun := by
  unfold halfInf
  congr 1
  ext q
  constructor
  · rintro ⟨f, hf, hq⟩
    let g := f ∘ e.symm
    have hgf : g ∘ e = f := by funext x; simp [g]
    refine ⟨g, pull_profile e.symm (he.symm e) hf, ?_⟩
    rw [← graphon_energy_pullback W e he g, hgf, hq]
  · rintro ⟨f, hf, hq⟩
    exact ⟨f ∘ e, pull_profile e he hf, (graphon_energy_pullback W e he f).trans hq⟩

end Erdos128StripCompactness
