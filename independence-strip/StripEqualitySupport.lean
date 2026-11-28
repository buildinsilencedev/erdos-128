import StripUpperSampling

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip

/-- Positivity indicator of the chosen measurable representative. -/
def positiveIndicator {X : Type*} (W : X → ℝ) (x : X) : ℝ :=
  if 0 < W x then 1 else 0

theorem measurable_positiveIndicator {X : Type*} [MeasurableSpace X]
    {W : X → ℝ} (hW : Measurable W) : Measurable (positiveIndicator W) :=
  measurable_const.piecewise (measurableSet_lt measurable_const hW) measurable_const

theorem positiveIndicator_bounds {X : Type*} (W : X → ℝ) (x : X) :
    0 ≤ positiveIndicator W x ∧ positiveIndicator W x ≤ 1 := by
  unfold positiveIndicator
  split_ifs <;> norm_num

theorem positiveIndicator_eq_zero_iff {X : Type*} (W : X → ℝ) (x : X)
    (hx : 0 ≤ W x) : positiveIndicator W x = 0 ↔ W x = 0 := by
  unfold positiveIndicator
  split_ifs with h
  · simp [h.ne']
  · simp [le_antisymm (le_of_not_gt h) hx]

/-- The positivity support is a graphon, with symmetry interpreted a.e. -/
def binarySupport (W : GraphonI) : GraphonI where
  toSymmKernel := {
    toAEEqFun := AEEqFun.mk (positiveIndicator W.toAEEqFun)
      (measurable_positiveIndicator W.toAEEqFun.measurable).aestronglyMeasurable
    symm' := by
      have h := AEEqFun.coeFn_mk (μ := (volume : Measure I).prod volume) (positiveIndicator W.toAEEqFun)
        (measurable_positiveIndicator W.toAEEqFun.measurable).aestronglyMeasurable
      filter_upwards [h, ae_prod_swap h, W.toSymmKernel.symm_ae] with p hp hps hs
      rw [hps, hp]
      simp only [positiveIndicator, hs] }
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (μ := (volume : Measure I).prod volume) (positiveIndicator W.toAEEqFun)
      (measurable_positiveIndicator W.toAEEqFun.measurable).aestronglyMeasurable] with p hp
    exact hp ▸ positiveIndicator_bounds W.toAEEqFun p

theorem binarySupport_ae (W : GraphonI) :
    (binarySupport W).toAEEqFun =ᵐ[(volume : Measure I).prod volume]
      positiveIndicator W.toAEEqFun :=
  AEEqFun.coeFn_mk _ _

theorem binarySupport_values (W : GraphonI) :
    ∀ᵐ p ∂((volume : Measure I).prod volume),
      (binarySupport W).toAEEqFun p = 0 ∨ (binarySupport W).toAEEqFun p = 1 := by
  filter_upwards [binarySupport_ae W] with p hp
  rw [hp]
  unfold positiveIndicator
  split_ifs <;> simp

theorem ae_le_binarySupport (W : GraphonI) :
    ∀ᵐ p ∂((volume : Measure I).prod volume), W.toAEEqFun p ≤ (binarySupport W).toAEEqFun p := by
  filter_upwards [binarySupport_ae W, W.ae_mem_Icc] with p hp hb
  rw [hp]
  unfold positiveIndicator
  split_ifs with h
  · exact hb.2
  · exact le_of_not_gt h

theorem binarySupport_zero_iff (W : GraphonI) (A : Set I) :
    (binarySupport W).toAEEqFun =ᵐ[((volume : Measure I).prod volume).restrict (A ×ˢ A)] 0 ↔
      W.toAEEqFun =ᵐ[((volume : Measure I).prod volume).restrict (A ×ˢ A)] 0 := by
  have hre : ∀ᵐ p ∂((volume : Measure I).prod volume).restrict (A ×ˢ A),
      ((binarySupport W).toAEEqFun p = 0 ↔ W.toAEEqFun p = 0) := by
    filter_upwards [ae_restrict_of_ae (binarySupport_ae W), ae_restrict_of_ae W.ae_mem_Icc] with p hp hW
    rw [hp]
    exact positiveIndicator_eq_zero_iff W.toAEEqFun p hW.1
  exact Filter.eventually_congr hre

theorem graphon_indicator_energy_zero_iff (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    kernelEnergy volume W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) = 0 ↔
      W.toAEEqFun =ᵐ[((volume : Measure I).prod volume).restrict (A ×ˢ A)] 0 := by
  let V : I × I → ℝ := fun p => max 0 (min 1 (W.toAEEqFun p))
  have hrep : V =ᵐ[(volume : Measure I).prod volume] W.toAEEqFun := by
    filter_upwards [W.ae_mem_Icc] with p hp
    exact (congrArg (max 0) (min_eq_right hp.2)).trans (max_eq_right hp.1)
  rw [← kernel_energy_congr_ae hrep]
  refine (indicator_energy_zero_iff volume V
    (measurable_const.max (measurable_const.min W.toAEEqFun.measurable))
    (fun p => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) A hA).trans ?_
  rw [EventuallyEq, EventuallyEq]
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_of_ae hrep] with p hp using by rw [hp]

theorem binarySupport_independence (W : GraphonI) :
    independenceRatio (binarySupport W) = independenceRatio W := by
  unfold independenceRatio independentMasses
  congr 1
  ext m
  constructor <;> rintro ⟨A, hA, hz, hm⟩
  · exact ⟨A, hA, (graphon_indicator_energy_zero_iff W A hA).2
      ((binarySupport_zero_iff W A).1 ((graphon_indicator_energy_zero_iff _ A hA).1 hz)), hm⟩
  · exact ⟨A, hA, (graphon_indicator_energy_zero_iff _ A hA).2
      ((binarySupport_zero_iff W A).2 ((graphon_indicator_energy_zero_iff W A hA).1 hz)), hm⟩

theorem binarySupport_triangle_free (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) :
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) (binarySupport W) = 0 := by
  let T : SimpleGraph (Fin 3) := ⊤
  let μ := Measure.pi (fun _ : Fin 3 => (volume : Measure I))
  have hW := (integral_eq_zero_iff_of_nonneg_ae
    (Graphon.homDensityIntegrand_nonneg_ae T W)
    (Graphon.homDensityIntegrand_integrable T W)).1 ht
  have hpair (e : Sym2 (Fin 3)) (he : e ∈ T.edgeFinset) :
      ∀ᵐ x ∂μ, ((binarySupport W).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) = 0 ↔
      W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) = 0) := by
    apply Graphon.ae_pairMap_of_prod (μ := (volume : Measure I)) _ _
      (Graphon.edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))
      (Φ := fun p => (binarySupport W).toAEEqFun p = 0 ↔ W.toAEEqFun p = 0)
    filter_upwards [binarySupport_ae W, W.ae_mem_Icc] with p hp hb
    rw [hp]
    exact positiveIndicator_eq_zero_iff W.toAEEqFun p hb.1
  have hall := (eventually_all_finset T.edgeFinset).mpr hpair
  rw [Graphon.homDensity_eq_integral, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [hW, hall] with x hx h
  change (∏ e ∈ T.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)) = 0 at hx
  obtain ⟨e, he, hz⟩ := Finset.prod_eq_zero_iff.mp hx
  exact Finset.prod_eq_zero he ((h e he).2 hz)

theorem graphon_energy_integrable (W : GraphonI) {f : I → ℝ}
    (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun p : I × I => W.toAEEqFun p * f p.1 * f p.2) (volume.prod volume) := by
  apply Integrable.of_bound ((W.toAEEqFun.measurable.mul (hf.comp measurable_fst)).mul
    (hf.comp measurable_snd)).aestronglyMeasurable 1
  filter_upwards [W.ae_mem_Icc] with p hp
  change ‖W.toAEEqFun p * f p.1 * f p.2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp.1 (hb _).1) (hb _).1)]
  exact mul_le_one₀ (mul_le_one₀ hp.2 (hb _).1 (hb _).2) (hb _).1 (hb _).2

theorem graphon_halfInf_mono {W U : GraphonI}
    (hle : ∀ᵐ p ∂((volume : Measure I).prod volume), W.toAEEqFun p ≤ U.toAEEqFun p) :
    halfInf volume W.toAEEqFun ≤ halfInf volume U.toAEEqFun := by
  have hbb : BddBelow {q : ℝ | ∃ f, kernelHalf volume f ∧ kernelEnergy volume W.toAEEqFun f = q} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    apply div_nonneg _ (by norm_num)
    exact integral_nonneg_of_ae (by
      filter_upwards [W.ae_mem_Icc] with p hp using
        mul_nonneg (mul_nonneg hp.1 (hf.2.1 _).1) (hf.2.1 _).1)
  unfold halfInf
  refine le_csInf ⟨_, fun _ => 1/2, ⟨measurable_const, by norm_num, by simp⟩, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine (csInf_le hbb ⟨f,hf,rfl⟩).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact integral_mono_ae (graphon_energy_integrable W hf.1 hf.2.1)
    (graphon_energy_integrable U hf.1 hf.2.1) (by
      filter_upwards [hle] with p hp using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (hf.2.1 _).1) (hf.2.1 _).1)

/-- Binary support preserves both boundary equalities and triangle-freeness.
The inequality to the original kernel is a.e. and no rigidity is assumed. -/
theorem binarySupport_boundary (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (ha : independenceRatio W = 2/5)
    (hb : halfInf volume W.toAEEqFun = 1/50) :
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) (binarySupport W) = 0 ∧
      independenceRatio (binarySupport W) = 2/5 ∧
      halfInf volume (binarySupport W).toAEEqFun = 1/50 := by
  have ht' := binarySupport_triangle_free W ht
  have ha' := (binarySupport_independence W).trans ha
  have h₁ := (triangle_free_graphon_boundary_upper _ ht' ha'.ge).1
  have h₂ := graphon_halfInf_mono (ae_le_binarySupport W)
  rw [hb] at h₂
  exact ⟨ht', ha', le_antisymm h₁ h₂⟩

end Erdos128StripCompactness
