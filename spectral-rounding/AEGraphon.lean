import SpectralRounding

open MeasureTheory Filter Set

noncomputable section

namespace Erdos128Spectral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A bounded symmetric representative with a pointwise floor, obtained by
symmetrizing the clipped kernel and setting exceptional null rows and columns to one. -/
theorem exists_positive_representative {W : X × X → ℝ} (hW : Measurable W)
    (hr : ∀ᵐ p ∂(μ.prod μ), W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂μ, a ≤ degree μ W x) :
    ∃ G : PositiveGraphon μ, G.weight =ᵐ[μ.prod μ] W := by
  classical
  let T (p : X × X) := max 0 (min 1 (W p))
  have hT : Measurable T := measurable_const.max (measurable_const.min hW)
  have hTr (p : X × X) : T p ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hTe : T =ᵐ[μ.prod μ] W := by
    filter_upwards [hr] with p hp
    exact (congrArg (max 0) (min_eq_right hp.2)).trans (max_eq_right hp.1)
  let U (p : X × X) := (T p+T p.swap)/2
  have hUm : Measurable U := (hT.add (hT.comp measurable_swap)).div_const _
  have hUa (p : X × X) : U p ∈ Icc (0:ℝ) 1 := by
    have h₁ := hTr p
    have h₂ := hTr p.swap
    exact ⟨by dsimp [U]; linarith only [h₁.1,h₂.1],by dsimp [U]; linarith only [h₁.2,h₂.2]⟩
  have hUe : U =ᵐ[μ.prod μ] W := by
    have hz := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hTe
    filter_upwards [hTe,hz,hs] with p hp hq ht
    change T p.swap = W p.swap at hq
    dsimp [U]
    rw [hp,hq,← ht]
    ring
  have hdegree : degree μ U =ᵐ[μ] degree μ W :=
    (Measure.ae_ae_of_ae_prod hUe).mono (fun _ hx => integral_congr_ae hx)
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  let S : Set X := {x | c ≤ degree μ U x}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const hUm.stronglyMeasurable.integral_prod_right'.measurable
  have hmost : ∀ᵐ x ∂μ, x ∈ S := by
    filter_upwards [hf,hdegree] with x hx he
    change c ≤ degree μ U x
    rw [he]
    exact (min_le_left _ _).trans hx
  let good : Set (X × X) := S ×ˢ S
  let V : X × X → ℝ := good.piecewise U (fun _ => 1)
  have hV : V =ᵐ[μ.prod μ] W := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmost,
      Measure.quasiMeasurePreserving_snd.ae hmost,hUe] with p hp hq he
    exact (piecewise_eq_of_mem good U (fun _ => 1) ⟨hp,hq⟩).trans he
  refine ⟨⟨V,hUm.piecewise (hS.prod hS) measurable_const,?_,?_,c,hc,?_⟩,hV⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [V,good,hx,hy,U,add_comm]
  · intro p
    by_cases hp : p ∈ good
    · rw [show V p = U p from piecewise_eq_of_mem good U (fun _ => 1) hp]
      exact hUa p
    · rw [show V p = 1 from piecewise_eq_of_notMem good U (fun _ => 1) hp]
      exact ⟨zero_le_one,le_rfl⟩
  · intro x
    by_cases hx : x ∈ S
    · have he : degree μ V x = degree μ U x := by
        apply integral_congr_ae
        filter_upwards [hmost] with y hy
        exact piecewise_eq_of_mem good U (fun _ => 1) ⟨hx,hy⟩
      rw [he]
      exact hx
    · have he : degree μ V x = 1 := by
        unfold degree
        have h (y : X) : V (x,y) = 1 :=
          piecewise_eq_of_notMem good U (fun _ => 1) (fun h => hx h.1)
        simp_rw [h]
        simp
      rw [he]
      exact hc1

/-- A chosen positive representative for the original product-a.e. kernel. -/
def positiveRepresentative {W : X × X → ℝ} (hW : Measurable W)
    (hr : ∀ᵐ p ∂(μ.prod μ), W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂μ, a ≤ degree μ W x) : PositiveGraphon μ :=
  Classical.choose (exists_positive_representative hW hr hs ha hf)

theorem positiveRepresentative_ae {W : X × X → ℝ} (hW : Measurable W)
    (hr : ∀ᵐ p ∂(μ.prod μ), W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂μ, a ≤ degree μ W x) :
    (positiveRepresentative hW hr hs ha hf).weight =ᵐ[μ.prod μ] W :=
  Classical.choose_spec (exists_positive_representative hW hr hs ha hf)

/-- Product-a.e. replacement preserves the original density and stationary
measure. The normalized kernel agrees almost everywhere for the stationary product. -/
theorem walk_data_congr {W : X × X → ℝ} (G : PositiveGraphon μ)
    (h : G.weight =ᵐ[μ.prod μ] W) :
    G.density = (∫ x, degree μ W x ∂μ) ∧
      G.stationaryMeasure = μ.withDensity
        (fun x => ENNReal.ofReal (degree μ W x / (∫ z, degree μ W z ∂μ))) ∧
      G.normalized =ᵐ[G.stationaryMeasure.prod G.stationaryMeasure]
        (fun p => (∫ z, degree μ W z ∂μ) * W p /
          (degree μ W p.1 * degree μ W p.2)) := by
  have hd : G.d =ᵐ[μ] degree μ W :=
    (Measure.ae_ae_of_ae_prod h).mono (fun _ hx => integral_congr_ae hx)
  have hρ : G.density = (∫ x, degree μ W x ∂μ) := integral_congr_ae hd
  refine ⟨hρ,?_,?_⟩
  · unfold PositiveGraphon.stationaryMeasure
    rw [hρ]
    apply withDensity_congr_ae
    filter_upwards [hd] with x hx using by rw [hx]
  · have hc : G.stationaryMeasure ≪ μ := withDensity_absolutelyContinuous _ _
    apply (hc.prod hc).ae_le
    filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_snd.ae hd] with p hp hx hy
    unfold PositiveGraphon.normalized
    rw [hρ,hp,hx,hy]

/-- The bottom, gap, and stationary variation computed using the positive
representative give the bound for the original almost-everywhere kernel. -/
theorem spectral_half_ae {W : X × X → ℝ} (hW : Measurable W)
    (hr : ∀ᵐ p ∂(μ.prod μ), W p ∈ Icc (0:ℝ) 1)
    (hs : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {a : ℝ} (ha : 0 < a) (hf : ∀ᵐ x ∂μ, a ≤ degree μ W x)
    (hγ : 0 < (positiveRepresentative hW hr hs ha hf).gamma)
    (ht : (positiveRepresentative hW hr hs ha hf).parameter ≤ 1/4) :
    Erdos128Strip.halfInf μ W ≤ (positiveRepresentative hW hr hs ha hf).roundingBound := by
  let G := positiveRepresentative hW hr hs ha hf
  have hK := positiveRepresentative_ae hW hr hs ha hf
  have hE (f : X → ℝ) : Erdos128Strip.kernelEnergy μ G.weight f =
      Erdos128Strip.kernelEnergy μ W f := by
    unfold Erdos128Strip.kernelEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hK] with p hp
    change G.weight p = W p at hp
    rw [hp]
  have h : Erdos128Strip.halfInf μ G.weight ≤ G.roundingBound := G.spectral_half hγ ht
  change Erdos128Strip.halfInf μ W ≤ G.roundingBound
  unfold Erdos128Strip.halfInf at *
  simpa only [hE] using h

end Erdos128Spectral
