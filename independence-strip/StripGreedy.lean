import StripEqualityGrowth

open MeasureTheory Filter Set Topology
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip

private abbrev μ : Measure I := volume
private abbrev cost (W : GraphonI) (S : Set I) : ℝ :=
  kernelEnergy μ W.toAEEqFun (S.indicator (fun _ => (1 : ℝ)))

/-- Each increment pays at most one tenth per unit of added mass. -/
def GreedyIncrement (W : GraphonI) (B D : Set I) : Prop :=
  MeasurableSet D ∧ Disjoint B D ∧ μ.real B + μ.real D ≤ 1/2 ∧
    ∀ x ∈ D, anchorDegree W B x ≤ 1/10-μ.real D

private theorem anchor_degree_integrable (W : GraphonI) (x : I) :
    Integrable (fun z => positiveIndicator W.toAEEqFun (x,z)) μ := by
  apply Integrable.of_bound ((measurable_positiveIndicator W.toAEEqFun.measurable).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    change ‖positiveIndicator W.toAEEqFun (x,z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (positiveIndicator_bounds W.toAEEqFun (x,z)).1]
    exact (positiveIndicator_bounds W.toAEEqFun (x,z)).2

theorem anchorDegree_mono (W : GraphonI) {A B : Set I} (h : A ⊆ B) (x : I) :
    anchorDegree W A x ≤ anchorDegree W B x :=
  setIntegral_mono_set (anchor_degree_integrable W x).integrableOn
    (Eventually.of_forall fun z => (positiveIndicator_bounds W.toAEEqFun (x,z)).1)
    (Eventually.of_forall fun x hx => h hx)

theorem anchorDegree_iUnion_tendsto (W : GraphonI) (S : ℕ → Set I)
    (hS : ∀ i, MeasurableSet (S i)) (hmono : Monotone S) (x : I) :
    Tendsto (fun i => anchorDegree W (S i) x) atTop
      (𝓝 (anchorDegree W (⋃ i, S i) x)) :=
  tendsto_setIntegral_of_monotone hS hmono (anchor_degree_integrable W x).integrableOn

theorem indicator_cost_iUnion_tendsto (W : GraphonI) (S : ℕ → Set I)
    (hS : ∀ i, MeasurableSet (S i)) (hmono : Monotone S) :
    Tendsto (fun i => cost W (S i)) atTop (𝓝 (cost W (⋃ i, S i))) := by
  have hsq : (⋃ i, S i) ×ˢ (⋃ i, S i) = ⋃ i, S i ×ˢ S i := by
    ext p
    constructor
    · rintro ⟨hl,hr⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hl
      obtain ⟨j,hj⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨max i j,hmono (le_max_left _ _) hi,hmono (le_max_right _ _) hj⟩
    · intro hp
      obtain ⟨i,hi,hi'⟩ := mem_iUnion.mp hp
      exact ⟨mem_iUnion.mpr ⟨i,hi⟩,mem_iUnion.mpr ⟨i,hi'⟩⟩
  unfold cost
  have he (i : ℕ) := sq_cost W (S i) (hS i)
  simp_rw [he]
  rw [sq_cost W _ (MeasurableSet.iUnion hS), hsq]
  exact (tendsto_setIntegral_of_monotone (fun i => (hS i).prod (hS i))
    (fun _ _ h => Set.prod_mono (hmono h) (hmono h))
    (SymmKernel.graphon_integrable W).integrableOn).div_const 2

private theorem real_mass_iUnion_tendsto (S : ℕ → Set I) (hmono : Monotone S) :
    Tendsto (fun i => μ.real (S i)) atTop (𝓝 (μ.real (⋃ i, S i))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hmono)

private theorem greedy_cost_step (W : GraphonI) {B D : Set I}
    (hB : MeasurableSet B) (h : GreedyIncrement W B D) :
    cost W (B ∪ D) ≤ cost W B + μ.real D/10 := by
  unfold cost
  rw [sq_cost_union W hB h.1 h.2.1]
  have hc := cross_cost_upper W h.1 (1/10-μ.real D) h.2.2.2
  have hs := square_cost_upper W D h.1
  nlinarith only [hc, hs, sq_nonneg (μ.real D)]

private theorem exists_step (W : GraphonI) (B : Set I) (hB : μ.real B ≤ 1/2) :
    ∃ D, GreedyIncrement W B D ∧
      ∀ E, GreedyIncrement W B E → μ.real E ≤ 2 * μ.real D := by
  let P := {r : ℝ | ∃ E, GreedyIncrement W B E ∧ μ.real E = r}
  have h0 : GreedyIncrement W B ∅ := by simpa [GreedyIncrement] using hB
  have hP : P.Nonempty := ⟨0, ∅, h0, by simp⟩
  have hb : BddAbove P := by
    refine ⟨1/2, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    have h := hE.2.2.1
    linarith [measureReal_nonneg (μ:=μ) (s:=B)]
  by_cases hsup : 0 < sSup P
  · obtain ⟨_, ⟨D,hD,rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hP (show sSup P/2 < sSup P by linarith)
    refine ⟨D,hD,fun E hE => ?_⟩
    have he : μ.real E ≤ sSup P := le_csSup hb ⟨E,hE,rfl⟩
    linarith
  · refine ⟨∅, h0, fun E hE => ?_⟩
    have he : μ.real E ≤ sSup P := le_csSup hb ⟨E,hE,rfl⟩
    simp
    linarith

private theorem terminal_increments (W : GraphonI) (B : Set I) (hB : MeasurableSet B)
    (hm : μ.real B < 1/2)
    (hbad : 0 < μ.real (Bᶜ ∩ {x | anchorDegree W B x < 1/10})) :
    ∃ E : Set I, GreedyIncrement W B E ∧ 0 < μ.real E := by
  let S (j : ℕ) := Bᶜ ∩ {x | anchorDegree W B x ≤ 1/10 - 1/((j : ℝ)+1)}
  have hS (j : ℕ) : MeasurableSet (S j) :=
    hB.compl.inter (measurableSet_le (measurable_anchorDegree W B) measurable_const)
  have hcover : Bᶜ ∩ {x | anchorDegree W B x < 1/10} ⊆ ⋃ j, S j := by
    intro x hx
    have hgap : 0 < 1/10 - anchorDegree W B x := sub_pos.mpr hx.2
    obtain ⟨j, hj⟩ := exists_nat_gt (1/(1/10-anchorDegree W B x))
    have hh : (1:ℝ)/((j:ℝ)+1) < 1/10-anchorDegree W B x := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+1)).2
      have hk := (div_lt_iff₀ hgap).1 hj
      nlinarith only [hk,hgap]
    exact mem_iUnion.mpr ⟨j,hx.1,by change anchorDegree W B x ≤ _; linarith only [hh]⟩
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
  let t : ℝ := min (μ.real (S j)) (min (1/2 - μ.real B) (1/((j : ℝ)+1)))
  have ht : 0 < t := lt_min hj (lt_min (sub_pos.mpr hm) (by positivity))
  have htS : t ≤ μ.real (S j) := min_le_left _ _
  have ht1 : t ≤ 1/2 - μ.real B := (min_le_right _ _).trans (min_le_left _ _)
  have ht2 : t ≤ 1/((j : ℝ)+1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨E,hE,hsub,hμE⟩ := Graphon.exists_measurable_subset_of_measure (hS j)
    (by simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (S j))] using ENNReal.ofReal_le_ofReal htS)
  have hme : μ.real E = t := by rw [measureReal_def,hμE,ENNReal.toReal_ofReal ht.le]
  have hd : Disjoint B E := Set.disjoint_left.mpr fun x hx hxE => (hsub hxE).1 hx
  refine ⟨E,⟨hE,hd,by rw [hme]; linarith,?_⟩,by rwa [hme]⟩
  intro x hx
  have hh : anchorDegree W B x ≤ 1/10 - 1/((j : ℝ)+1) := (hsub hx).2
  rw [hme]
  linarith

/-- Extend any positive-growth seed to a capped greedy terminal set. -/
theorem greedy_terminal (W : GraphonI) (B₀ : Set I) (hB₀ : MeasurableSet B₀)
    (hm₀ : μ.real B₀ ≤ 1/2) :
    ∃ B : Set I, MeasurableSet B ∧ B₀ ⊆ B ∧ μ.real B ≤ 1/2 ∧
      cost W B ≤ cost W B₀ + (μ.real B - μ.real B₀)/10 ∧
      (μ.real B < 1/2 → ∀ᵐ x ∂μ, x ∉ B → 1/10 ≤ anchorDegree W B x) := by
  let state := {B : Set I // μ.real B ≤ 1/2}
  let D (B : state) := (exists_step W B.val B.property).choose
  have hD (B : state) := (exists_step W B.val B.property).choose_spec
  let S : ℕ → state := Nat.rec ⟨B₀,hm₀⟩ (fun _ B =>
    ⟨B.val ∪ D B, by
      rw [measureReal_union₀ (hD B).1.1.nullMeasurableSet (hD B).1.2.1.aedisjoint]
      exact (hD B).1.2.2.1⟩)
  let T (i : ℕ) := (S i).val
  have hT (i : ℕ) : MeasurableSet (T i) := by
    induction i with
    | zero => exact hB₀
    | succ i hi => exact hi.union (hD (S i)).1.1
  have hmono : Monotone T := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hmass (i : ℕ) : μ.real (T (i+1)) = μ.real (T i) + μ.real (D (S i)) :=
    measureReal_union₀ (hD (S i)).1.1.nullMeasurableSet (hD (S i)).1.2.1.aedisjoint
  have hcost (i : ℕ) : cost W (T i) ≤ cost W B₀ + (μ.real (T i) - μ.real B₀)/10 := by
    induction i with
    | zero => simp [T,S]
    | succ i hi =>
      have hs := greedy_cost_step W (hT i) (hD (S i)).1
      change cost W (T (i+1)) ≤ _ at hs
      change cost W (T (i+1)) ≤ _
      rw [hmass]
      linarith
  let B := ⋃ i, T i
  have hlim : Tendsto (fun i => μ.real (T i)) atTop (𝓝 (μ.real B)) := real_mass_iUnion_tendsto T hmono
  have hlimQ : Tendsto (fun i => cost W (T i)) atTop (𝓝 (cost W B)) :=
    indicator_cost_iUnion_tendsto W T hT hmono
  refine ⟨B,MeasurableSet.iUnion hT,subset_iUnion T 0,
    le_of_tendsto' hlim (fun i => (S i).property),
    le_of_tendsto_of_tendsto' hlimQ (tendsto_const_nhds.add ((hlim.sub_const _).div_const _)) hcost,?_⟩
  intro hhalf
  by_contra h
  have hb : 0 < μ.real (Bᶜ ∩ {x | anchorDegree W B x < 1/10}) := by
    by_contra! hn
    have hz := (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hn measureReal_nonneg)
    apply h
    rw [ae_iff]
    have eq : {x : I | ¬ (x ∉ B → 1/10 ≤ anchorDegree W B x)} =
        Bᶜ ∩ {x | anchorDegree W B x < 1/10} := by
      ext x; simp [not_le]
    rwa [eq]
  obtain ⟨E,hE,hEp⟩ := terminal_increments W B (MeasurableSet.iUnion hT) hhalf hb
  have hstep (i : ℕ) : GreedyIncrement W (T i) E := by
    have hsub : T i ⊆ B := subset_iUnion T i
    refine ⟨hE.1,hE.2.1.mono_left hsub,?_ ,?_⟩
    · exact (add_le_add (measureReal_mono (μ := μ) hsub) le_rfl).trans hE.2.2.1
    · intro x hx
      exact (anchorDegree_mono W hsub x).trans (hE.2.2.2 x hx)
  have hinc (i : ℕ) : μ.real E / 2 ≤ μ.real (D (S i)) := by
    have h := (hD (S i)).2 E (hstep i)
    linarith
  have hz : Tendsto (fun i => μ.real (D (S i))) atTop (𝓝 0) := by
    have hsucc := hlim.comp (tendsto_add_atTop_nat 1)
    have ht := hsucc.sub hlim
    simp only [Function.comp_apply,hmass,add_sub_cancel_left,sub_self] at ht
    exact ht
  have hh := ge_of_tendsto' hz hinc
  linarith

end Erdos128StripCompactness
