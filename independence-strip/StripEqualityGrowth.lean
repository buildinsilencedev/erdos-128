import StripEqualityProfiles

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip

private abbrev μ : Measure I := volume

/-- The unordered cost of an indicator coincides with half its square integral. -/
theorem sq_cost (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    kernelEnergy μ W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) =
      (∫ p in A ×ˢ A, W.toAEEqFun p ∂(μ.prod μ)) / 2 := by
  unfold kernelEnergy
  rw [← integral_indicator (hA.prod hA)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ A <;> simp [hx,hy,Set.mem_prod]

theorem rect_int (W : GraphonI) (A B : Set I) :
    Integrable W.toAEEqFun ((μ.prod μ).restrict (A ×ˢ B)) :=
  (SymmKernel.graphon_integrable W).integrableOn

theorem rect_symm (W : GraphonI) (A B : Set I) :
    (∫ p in A ×ˢ B, W.toAEEqFun p ∂(μ.prod μ)) =
      ∫ p in B ×ˢ A, W.toAEEqFun p ∂(μ.prod μ) := by
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, ← integral_prod_swap]
  apply integral_congr_ae
  rw [Measure.prod_restrict]
  exact ae_restrict_of_ae W.toSymmKernel.symm_ae

theorem sq_cost_union (W : GraphonI) {A D : Set I}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hd : Disjoint A D) :
    kernelEnergy μ W.toAEEqFun ((A∪D).indicator (fun _ => (1 : ℝ))) =
      kernelEnergy μ W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) +
      (∫ p in D ×ˢ A, W.toAEEqFun p ∂(μ.prod μ)) +
      kernelEnergy μ W.toAEEqFun (D.indicator (fun _ => (1 : ℝ))) := by
  rw [sq_cost W _ (hA.union hD), sq_cost W _ hA, sq_cost W _ hD]
  have hi (S T : Set I) : Integrable W.toAEEqFun ((μ.restrict S).prod (μ.restrict T)) := by
    rw [Measure.prod_restrict]
    exact rect_int W S T
  rw [← Measure.prod_restrict, Measure.restrict_union hd hD, Measure.add_prod, Measure.prod_add,
    Measure.prod_add, integral_add_measure ((hi A A).add_measure (hi A D))
      ((hi D A).add_measure (hi D D)), integral_add_measure (hi A A) (hi A D),
    integral_add_measure (hi D A) (hi D D)]
  simp only [Measure.prod_restrict]
  rw [rect_symm W A D]
  ring

theorem cross_cost_upper (W : GraphonI) {A D : Set I}
    (hD : MeasurableSet D) (c : ℝ) (hprice : ∀ x ∈ D, anchorDegree W A x ≤ c) :
    (∫ p in D ×ˢ A, W.toAEEqFun p ∂(μ.prod μ)) ≤ c * μ.real D := by
  let J := positiveIndicator W.toAEEqFun
  have hj : Integrable J ((μ.restrict D).prod (μ.restrict A)) := by
    apply Integrable.of_bound (measurable_positiveIndicator W.toAEEqFun.measurable).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (positiveIndicator_bounds W.toAEEqFun p).1]
      exact (positiveIndicator_bounds W.toAEEqFun p).2
  have hle : ∀ᵐ p ∂(μ.prod μ).restrict (D ×ˢ A), W.toAEEqFun p ≤ J p := by
    filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
    unfold J positiveIndicator
    split_ifs with h
    · exact hp.2
    · exact le_of_not_gt h
  rw [← Measure.prod_restrict] at hle ⊢
  have hw := rect_int W D A
  rw [← Measure.prod_restrict] at hw
  refine (integral_mono_ae hw hj hle).trans ?_
  rw [integral_prod _ hj]
  have hc : ∀ᵐ x ∂μ.restrict D, anchorDegree W A x ≤ c := by
    rw [ae_restrict_iff' hD]
    exact Eventually.of_forall hprice
  exact (integral_mono_ae hj.integral_prod_left (integrable_const c) hc).trans_eq (by
    simp [mul_comm])

theorem square_cost_upper (W : GraphonI) (D : Set I) (hD : MeasurableSet D) :
    kernelEnergy μ W.toAEEqFun (D.indicator (fun _ => (1 : ℝ))) ≤ (μ.real D)^2/2 := by
  rw [sq_cost W D hD]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (integral_mono_ae (rect_int W D D) (integrable_const (1 : ℝ))
    (ae_restrict_of_ae W.ae_le_one)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, measureReal_prod_prod]
  ring

/-- Positive mass below the first floor gives a legal, strictly cheap first
enlargement. The chosen set is measurable, with no pointwise choices of rows. -/
theorem cheap_initial_enlargement (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (hza : kernelEnergy μ W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) = 0)
    (hbad : 0 < μ.real (Aᶜ ∩ {x | anchorDegree W A x < 1/10})) :
    ∃ D : Set I, MeasurableSet D ∧ Disjoint A D ∧ 0 < μ.real D ∧ μ.real D ≤ 1/10 ∧
      (∀ x ∈ D, anchorDegree W A x ≤ 1/10 - μ.real D) ∧
      kernelEnergy μ W.toAEEqFun ((A ∪ D).indicator (fun _ => (1 : ℝ))) ≤
        μ.real D / 10 - (μ.real D)^2 / 2 := by
  let S (j : ℕ) := Aᶜ ∩ {x | anchorDegree W A x ≤ 1/10 - 1/((j : ℝ)+1)}
  have hS (j : ℕ) : MeasurableSet (S j) :=
    hA.compl.inter (measurableSet_le (measurable_anchorDegree W A) measurable_const)
  have hcover : Aᶜ ∩ {x | anchorDegree W A x < 1/10} ⊆ ⋃ j, S j := by
    intro x hx
    have hgap : 0 < 1/10 - anchorDegree W A x := sub_pos.mpr hx.2
    obtain ⟨j, hj⟩ := exists_nat_gt (1/(1/10-anchorDegree W A x))
    have hh : (1:ℝ)/((j:ℝ)+1) < 1/10-anchorDegree W A x := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+1)).2
      have hk := (div_lt_iff₀ hgap).1 hj
      nlinarith only [hk,hgap]
    exact mem_iUnion.mpr ⟨j,hx.1,by change anchorDegree W A x ≤ _; linarith only [hh]⟩
  have hsome : ∃ j, 0 < μ.real (S j) := by
    by_contra! hn
    have hz (j : ℕ) : μ (S j) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).1
      exact le_antisymm (hn j) measureReal_nonneg
    have hnull : μ (⋃ j, S j) = 0 := measure_iUnion_null hz
    have hh := measure_mono (μ := μ) hcover
    rw [hnull] at hh
    exact hbad.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).2 (le_antisymm hh zero_le))
  obtain ⟨j,hj⟩ := hsome
  let t : ℝ := min (μ.real (S j)) (min (1/10) (1/((j : ℝ)+1)))
  have ht : 0 < t := lt_min hj (lt_min (by norm_num) (by positivity))
  have htS : t ≤ μ.real (S j) := min_le_left _ _
  have ht1 : t ≤ 1/10 := (min_le_right _ _).trans (min_le_left _ _)
  have ht2 : t ≤ 1/((j : ℝ)+1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D,hD,hsub,hμD⟩ := Graphon.exists_measurable_subset_of_measure (hS j)
    (by simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (S j))] using ENNReal.ofReal_le_ofReal htS)
  have hm : μ.real D = t := by rw [measureReal_def, hμD, ENNReal.toReal_ofReal ht.le]
  have hd : Disjoint A D := Set.disjoint_left.mpr fun x hx hxD => (hsub hxD).1 hx
  have hprice (x : I) (hx : x ∈ D) : anchorDegree W A x ≤ 1/10-t := by
    have hh : anchorDegree W A x ≤ 1/10 - 1/((j : ℝ)+1) := (hsub hx).2
    linarith
  refine ⟨D,hD,hd,by rwa [hm], by rwa [hm], by simpa [hm] using hprice, ?_⟩
  rw [sq_cost_union W hA hD hd,hza,hm]
  have hc := cross_cost_upper W hD (1/10-t) hprice
  have hs := square_cost_upper W D hD
  rw [hm] at hc hs
  nlinarith only [hc,hs]

/-- For a.e. pivot, the support-neighborhood is independent, also on
every measurable subpiece. The exceptional set is independent of the subpiece. -/
theorem ae_neighbors_independent (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) :
    ∀ᵐ v ∂μ, ∀ E : Set I, MeasurableSet E →
      (∀ x ∈ E, 0 < W.toAEEqFun (v,x)) →
      W.toAEEqFun =ᵐ[(μ.prod μ).restrict (E ×ˢ E)] 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod (triangle_product_zero W ht)] with v hv E hE hsub
  rw [EventuallyEq, ae_restrict_iff' (hE.prod hE)]
  filter_upwards [hv] with p hp hmem
  exact (mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (hsub p.1 hmem.1).ne' (hsub p.2 hmem.2).ne')

/-- At independence two fifths, positive greedy growth makes the
large-neighborhood terminal branch strictly cheaper than 1/50. -/
theorem strict_large_neighborhood_pivot (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (B D : Set I) (hB : MeasurableSet B) (hD : MeasurableSet D) (hd : Disjoint B D)
    (hb : 2/5 < μ.real B) (hb' : μ.real B < 1/2)
    (hcost : kernelEnergy μ W.toAEEqFun (B.indicator (fun _ => (1 : ℝ))) ≤ (μ.real B-2/5)/10)
    (hprice : ∀ x ∈ D, anchorDegree W B x ≤ μ.real B / 2) :
    ∀ᵐ v ∂μ,
      1/2 - μ.real B ≤ μ.real (D ∩ {x | 0 < W.toAEEqFun (v,x)}) →
      halfInf μ W.toAEEqFun < 1/50 := by
  filter_upwards [ae_neighbors_independent W ht] with v hv hcap
  let S := D ∩ {x | 0 < W.toAEEqFun (v,x)}
  have hS : MeasurableSet S := hD.inter
    (measurableSet_lt measurable_const (W.toAEEqFun.measurable.comp
      (measurable_const.prodMk measurable_id)))
  let m : ℝ := 1/2 - μ.real B
  have hm : 0 < m := sub_pos.mpr hb'
  obtain ⟨E,hE,hES,hμE⟩ := Graphon.exists_measurable_subset_of_measure hS
    (by simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)] using
      ENNReal.ofReal_le_ofReal (show m ≤ μ.real S from hcap))
  have hEm : μ.real E = m := by rw [measureReal_def, hμE, ENNReal.toReal_ofReal hm.le]
  have hE0 := hv E hE fun x hx => (hES hx).2
  have hEc : kernelEnergy μ W.toAEEqFun (E.indicator (fun _ => (1 : ℝ))) = 0 := by
    rw [sq_cost W E hE, integral_congr_ae hE0]
    simp
  have hBE : Disjoint B E := hd.mono_right (fun _ hx => (hES hx).1)
  have hP : kernelHalf μ ((B ∪ E).indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator (hB.union hE), ?_, ?_⟩
    · intro x; by_cases h : x ∈ B ∪ E <;> simp [h]
    · rw [integral_indicator_const _ (hB.union hE)]
      simp only [smul_eq_mul, mul_one]
      rw [measureReal_union₀ hE.nullMeasurableSet hBE.aedisjoint, hEm]
      dsimp [m]; ring
  have hcross := cross_cost_upper W hE (μ.real B/2) fun x hx => hprice x (hES hx).1
  have hs : kernelEnergy μ W.toAEEqFun ((B ∪ E).indicator (fun _ => (1 : ℝ))) < 1/50 := by
    rw [sq_cost_union W hB hE hBE, hEc, add_zero]
    rw [hEm] at hcross
    dsimp [m] at hcross
    nlinarith only [hcross,hcost,hb,sq_nonneg (μ.real B - 2/5)]
  unfold halfInf
  have hmem : kernelEnergy μ W.toAEEqFun ((B ∪ E).indicator (fun _ => (1 : ℝ))) ∈
      {q : ℝ | ∃ f, kernelHalf μ f ∧ kernelEnergy μ W.toAEEqFun f = q} := ⟨_, hP, rfl⟩
  refine (csInf_le ?_ hmem).trans_lt hs
  refine ⟨0, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  apply div_nonneg _ (by norm_num)
  exact integral_nonneg_of_ae (by
    filter_upwards [W.ae_nonneg] with p hp using
      mul_nonneg (mul_nonneg hp (hf.2.1 _).1) (hf.2.1 _).1)

end Erdos128StripCompactness
