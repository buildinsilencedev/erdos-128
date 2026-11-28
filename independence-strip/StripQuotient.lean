import StripCompletion

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume

/-- The hypotheses needed to enumerate the completed exterior pairs. -/
structure QuotientPairing (W : GraphonI) (A : Set I) where
  triangle : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0
  measurable : MeasurableSet A
  mass : μ.real A = 2/5
  low_null : μ (lowAnchor W A) = 0

namespace QuotientPairing

variable {W : GraphonI} {A : Set I}

def PositiveSide (W : GraphonI) (A : Set I) :=
  {S : ↥(pairedMiddleFibers W A) // 0 < μ (S.val \ exteriorZero W A)}

theorem countable_positiveSide (P : QuotientPairing W A) : Countable (PositiveSide W A) := by
  letI : Countable ↥(pairedMiddleFibers W A) :=
    (pairedMiddleFibers_countable W A P.measurable).to_subtype
  unfold PositiveSide
  infer_instance

private theorem anchor_ne_zero (P : QuotientPairing W A) : μ A ≠ 0 := by
  intro h
  have hmass := (measureReal_eq_zero_iff (measure_ne_top μ A)).2 h
  rw [P.mass] at hmass
  norm_num at hmass

namespace PositiveSide

def fiber (S : PositiveSide W A) : Set I := S.val.val

def trimmed (S : PositiveSide W A) : Set I := S.fiber \ exteriorZero W A

theorem fiber_mem (S : PositiveSide W A) : S.fiber ∈ pairedMiddleFibers W A := S.val.property

theorem trimmed_pos (S : PositiveSide W A) : 0 < μ S.trimmed := S.property

end PositiveSide

theorem measurable_trimmed (P : QuotientPairing W A) (S : PositiveSide W A) :
    MeasurableSet S.trimmed :=
  (pairedMiddleFibers_measurable W A P.measurable S.fiber_mem).diff
    (measurable_exteriorZero W A P.measurable)

private theorem partner_exists (P : QuotientPairing W A) (S : PositiveSide W A) :
    ∃ T : PositiveSide W A, T ≠ S ∧ OppositeMiddleFibers W A S.fiber T.fiber := by
  obtain ⟨T,⟨hT,hne,hST⟩,_⟩ := pairedMiddleFibers_unique_partner W A P.anchor_ne_zero S.fiber_mem
  have hp := (trimmed_pair_positive_iff W P.triangle A P.measurable P.mass P.low_null
    S.fiber_mem hT hST).mp S.trimmed_pos
  exact ⟨⟨⟨T,hT⟩,hp⟩,fun h => hne (congrArg PositiveSide.fiber h),hST⟩

def mate (P : QuotientPairing W A) (S : PositiveSide W A) : PositiveSide W A :=
  Classical.choose (P.partner_exists S)

theorem mate_ne (P : QuotientPairing W A) (S : PositiveSide W A) : P.mate S ≠ S :=
  (Classical.choose_spec (P.partner_exists S)).1

theorem mate_opposite (P : QuotientPairing W A) (S : PositiveSide W A) :
    OppositeMiddleFibers W A S.fiber (P.mate S).fiber :=
  (Classical.choose_spec (P.partner_exists S)).2

private theorem fiber_injective : Function.Injective (PositiveSide.fiber (W := W) (A := A)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private theorem mate_unique (P : QuotientPairing W A) {S T : PositiveSide W A}
    (hne : T ≠ S) (hST : OppositeMiddleFibers W A S.fiber T.fiber) : T = P.mate S := by
  obtain ⟨U,_,hu⟩ := pairedMiddleFibers_unique_partner W A P.anchor_ne_zero S.fiber_mem
  apply fiber_injective
  exact (hu T.fiber ⟨T.fiber_mem,fun h => hne (fiber_injective h),hST⟩).trans
    (hu (P.mate S).fiber ⟨(P.mate S).fiber_mem,
      fun h => P.mate_ne S (fiber_injective h),P.mate_opposite S⟩).symm

@[simp] theorem mate_mate (P : QuotientPairing W A) (S : PositiveSide W A) :
    P.mate (P.mate S) = S :=
  (P.mate_unique (Ne.symm (P.mate_ne S))
    (oppositeMiddleFibers_symm W A _ _ (P.mate_opposite S))).symm

/-- The larger side represents the pair. A fixed well order breaks ties. -/
def Preferred (P : QuotientPairing W A) (S : PositiveSide W A) : Prop :=
  μ (P.mate S).trimmed < μ S.trimmed ∨
    (μ (P.mate S).trimmed = μ S.trimmed ∧ WellOrderingRel S (P.mate S))

private theorem preferred_one (P : QuotientPairing W A) (S : PositiveSide W A) :
    P.Preferred S ∨ P.Preferred (P.mate S) := by
  rw [Preferred, Preferred, mate_mate]
  rcases lt_trichotomy (μ (P.mate S).trimmed) (μ S.trimmed) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases trichotomous_of WellOrderingRel S (P.mate S) with h' | h' | h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact (P.mate_ne S h'.symm).elim
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

private theorem preferred_excludes_mate (P : QuotientPairing W A) {S : PositiveSide W A}
    (h : P.Preferred S) : ¬ P.Preferred (P.mate S) := by
  unfold Preferred at h ⊢
  rw [mate_mate]
  rintro (h' | ⟨he,h'⟩)
  · exact h.elim (fun h => lt_asymm h h') (fun h => h'.ne h.1.symm)
  · exact h.elim (fun h => h.ne he.symm) (fun h => asymm h.2 h')

def Index (P : QuotientPairing W A) := {S : PositiveSide W A // P.Preferred S}

instance (P : QuotientPairing W A) : Countable P.Index := by
  letI : Countable (PositiveSide W A) := P.countable_positiveSide
  unfold Index
  infer_instance

def sideLabel (P : QuotientPairing W A) (i : P.Index × Bool) : PositiveSide W A :=
  if i.2 then i.1.val else P.mate i.1.val

def side (P : QuotientPairing W A) (i : P.Index × Bool) : Set I := (P.sideLabel i).trimmed

theorem sideLabel_surjective (P : QuotientPairing W A) : Function.Surjective P.sideLabel := by
  intro S
  rcases P.preferred_one S with h | h
  · exact ⟨(⟨S,h⟩,true),rfl⟩
  · exact ⟨(⟨P.mate S,h⟩,false),P.mate_mate S⟩

theorem sideLabel_injective (P : QuotientPairing W A) : Function.Injective P.sideLabel := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  cases b <;> cases c
  · have hh := congrArg P.mate he
    change P.mate (P.mate i.val) = P.mate (P.mate j.val) at hh
    rw [mate_mate,mate_mate] at hh
    exact congrArg (fun x : P.Index => (x,false)) (Subtype.ext hh)
  · change P.mate i.val = j.val at he
    exact (P.preferred_excludes_mate i.property (he.symm ▸ j.property)).elim
  · change i.val = P.mate j.val at he
    exact (P.preferred_excludes_mate j.property (he ▸ i.property)).elim
  · exact congrArg (fun x : P.Index => (x,true)) (Subtype.ext he)

theorem measurable_side (P : QuotientPairing W A) (i : P.Index × Bool) :
    MeasurableSet (P.side i) := P.measurable_trimmed (P.sideLabel i)

theorem side_subset_exterior (P : QuotientPairing W A) (i : P.Index × Bool) :
    P.side i ⊆ Aᶜ \ exteriorZero W A := fun _ hx =>
  ⟨(pairedMiddleFibers_subset_middle W A (P.sideLabel i).fiber_mem hx.1).1,hx.2⟩

theorem side_disjoint (P : QuotientPairing W A) : Pairwise (fun i j => Disjoint (P.side i) (P.side j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hij
  apply P.sideLabel_injective
  apply fiber_injective
  by_contra hn
  exact Set.disjoint_left.mp
    (pairedMiddleFibers_disjoint W A (P.sideLabel i).fiber_mem (P.sideLabel j).fiber_mem hn)
    hx.1 hy.1

theorem ae_union_side (P : QuotientPairing W A) :
    (⋃ i, P.side i) =ᵐ[μ] Aᶜ \ exteriorZero W A := by
  have h := ae_exterior_completion_partition W P.triangle A P.measurable P.mass P.low_null
  rw [ae_restrict_iff' P.measurable.compl] at h
  filter_upwards [h] with x hx
  apply propext
  constructor
  · intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact P.side_subset_exterior i hi
  · rintro ⟨ha,hr⟩
    obtain ⟨S,hS,_,_,_,hxs,hs,_⟩ := (hx ha).resolve_left hr
    obtain ⟨i,hi⟩ := P.sideLabel_surjective ⟨⟨S,hS⟩,hs⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change x ∈ (P.sideLabel i).trimmed
    rw [hi]
    exact hxs


private theorem pair_side_opposite (P : QuotientPairing W A) (i : P.Index × Bool) :
    OppositeMiddleFibers W A (P.sideLabel i).fiber (P.sideLabel (i.1,!i.2)).fiber := by
  rcases i with ⟨i,b⟩
  cases b
  · exact oppositeMiddleFibers_symm W A _ _ (P.mate_opposite i.val)
  · exact P.mate_opposite i.val

private theorem rectangle_of_opposite_sides (P : QuotientPairing W A) (i : P.Index × Bool)
    {p : I × I} (hx : p.1 ∈ P.side i) (hy : p.2 ∈ P.side (i.1,!i.2)) :
    p ∈ completedRectangles W A :=
  ⟨_,(P.sideLabel i).fiber_mem,_,(P.sideLabel (i.1,!i.2)).fiber_mem,
    P.pair_side_opposite i,hx,hy⟩

private theorem rectangle_snd_of_side (P : QuotientPairing W A) (i : P.Index × Bool)
    {p : I × I} (hx : p.1 ∈ P.side i) (he : p ∈ completedRectangles W A) :
    p.2 ∈ P.side (i.1,!i.2) := by
  exact rectangle_partner_of_mem W A P.anchor_ne_zero (P.sideLabel i).fiber_mem
    (P.sideLabel (i.1,!i.2)).fiber_mem (P.pair_side_opposite i) hx.1 he

private theorem rectangle_fst_outside (W : GraphonI) (A : Set I) {p : I × I}
    (he : p ∈ completedRectangles W A) : p.1 ∈ Aᶜ \ exteriorZero W A :=
  (rectangles_endpoints W A he).1

/-- With one index per pair, the rectangles are exactly the two orientations
of each trimmed pair, up to a product null set. -/
theorem ae_rectangles (P : QuotientPairing W A) :
    completedRectangles W A =ᵐ[μ.prod μ]
      ⋃ i : P.Index × Bool, P.side i ×ˢ P.side (i.1,!i.2) := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae P.ae_union_side]
    with p hp
  apply propext
  constructor
  · intro he
    have hx : p.1 ∈ ⋃ i, P.side i :=
      (Iff.of_eq hp).mpr (rectangle_fst_outside W A he)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,P.rectangle_snd_of_side i hi he⟩
  · intro he
    obtain ⟨i,hx,hy⟩ := mem_iUnion.mp he
    exact P.rectangle_of_opposite_sides i hx hy

private theorem mass_iUnion {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {J : Type*} [Countable J] (S : J → Set X)
    (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Summable (fun i => ν.real (S i)) ∧ ν.real (⋃ i, S i) = ∑' i, ν.real (S i) := by
  have h := measure_iUnion (μ := ν) hd hS
  exact ⟨ENNReal.summable_toReal (h ▸ measure_ne_top ν _), by
    simp only [measureReal_def,h,ENNReal.tsum_toReal_eq (fun i => measure_ne_top ν (S i))]⟩

private theorem tsum_pair_sides {J : Type*} {f : J × Bool → ℝ} (h : Summable f) :
    (∑' i : J × Bool, f i) = (∑' i : J, f (i,true)) + ∑' i : J, f (i,false) := by
  classical
  rw [h.tsum_prod' (fun _ => Summable.of_finite)]
  simp only [tsum_fintype,Fintype.sum_bool]
  have ht : Summable (fun i : J => f (i,true)) :=
    h.comp_injective (fun _ _ he => (Prod.mk.inj he).1)
  have hf : Summable (fun i : J => f (i,false)) :=
    h.comp_injective (fun _ _ he => (Prod.mk.inj he).1)
  exact ht.tsum_add hf

/-- All masses in the arithmetic classification are multiplied by ten. -/
def largeMass (P : QuotientPairing W A) (i : P.Index) : ℝ := 10 * μ.real (P.side (i,true))

def smallMass (P : QuotientPairing W A) (i : P.Index) : ℝ := 10 * μ.real (P.side (i,false))

def freeMass (P : QuotientPairing W A) : ℝ := 10 * μ.real (exteriorZero W A)

def meanMass (P : QuotientPairing W A) (i : P.Index) : ℝ :=
  (P.largeMass i + P.smallMass i)/2

theorem pair_mass_pos_ordered (P : QuotientPairing W A) (i : P.Index) :
    0 < P.smallMass i ∧ P.smallMass i ≤ P.largeMass i := by
  constructor
  · have h := (P.sideLabel (i,false)).trimmed_pos
    exact mul_pos (by norm_num) ((ENNReal.toReal_pos_iff).mpr ⟨h,measure_lt_top μ _⟩)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    exact i.property.elim le_of_lt (fun h => h.1.le)

theorem mass_series (P : QuotientPairing W A) :
    Summable P.largeMass ∧ Summable P.smallMass ∧ Summable P.meanMass ∧
      P.freeMass + 2 * (∑' i, P.meanMass i) = 6 := by
  have hs := mass_iUnion μ P.side P.measurable_side P.side_disjoint
  have hlarge : Summable (fun i => μ.real (P.side (i,true))) :=
    hs.1.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hsmall : Summable (fun i => μ.real (P.side (i,false))) :=
    hs.1.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hL : Summable P.largeMass := hlarge.mul_left 10
  have hS : Summable P.smallMass := hsmall.mul_left 10
  have hM : Summable P.meanMass := (hL.add hS).div_const 2
  refine ⟨hL,hS,hM,?_⟩
  have hu := (measureReal_congr P.ae_union_side).trans
    (measureReal_sdiff (show exteriorZero W A ⊆ Aᶜ from inter_subset_left)
      (measurable_exteriorZero W A P.measurable))
  have hA := measureReal_add_measureReal_compl (μ := μ) P.measurable
  simp at hA
  rw [hs.2,tsum_pair_sides hs.1] at hu
  unfold freeMass meanMass largeMass smallMass
  rw [tsum_div_const,(hlarge.mul_left 10).tsum_add (hsmall.mul_left 10),tsum_mul_left,tsum_mul_left]
  linarith only [hA,hu,P.mass]


/-- Each exterior induced energy is the sum of the unordered products in the
paired rectangles. The attached free class contributes zero. -/
theorem exterior_energy (P : QuotientPairing W A) (D : Set I) (hD : MeasurableSet D)
    (hsub : D ⊆ Aᶜ) :
    qSet (exteriorCompletion W A P.measurable) D =
      ∑' i, μ.real (P.side (i,true) ∩ D) * μ.real (P.side (i,false) ∩ D) := by
  let U := exteriorCompletion W A P.measurable
  let ν := (μ.prod μ).restrict (D ×ˢ D)
  let R : P.Index × Bool → Set (I × I) :=
    fun i => P.side i ×ˢ P.side (i.1,!i.2)
  have hR (i : P.Index × Bool) : MeasurableSet (R i) :=
    (P.measurable_side i).prod (P.measurable_side (i.1,!i.2))
  have hd : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (P.side_disjoint hij) hp.1 hq.1
  have hz : U.toAEEqFun =ᵐ[ν] (⋃ i, R i).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A P.measurable),
      ae_restrict_of_ae P.ae_rectangles,ae_restrict_mem (hD.prod hD)] with p hp hr hm
    have he : p ∈ completionEdges W A ↔ p ∈ ⋃ i, R i := by
      rw [← Iff.of_eq hr]
      exact ⟨fun h => exterior_completion_edge W A (hsub hm.1) (hsub hm.2) h,Or.inl⟩
    rw [hp]
    by_cases h : p ∈ completionEdges W A
    · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hh => h (he.mpr hh))]
  have hv (i : P.Index × Bool) : ν.real (R i) =
      μ.real (P.side i ∩ D) * μ.real (P.side (i.1,!i.2) ∩ D) := by
    rw [measureReal_def, Measure.restrict_apply (hR i)]
    change ((μ.prod μ) ((P.side i ×ˢ P.side (i.1,!i.2)) ∩ (D ×ˢ D))).toReal = _
    rw [prod_inter_prod, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hs := mass_iUnion ν R hR hd
  have hsplit := tsum_pair_sides hs.1
  simp only [hv, Bool.not_true, Bool.not_false] at hsplit
  unfold qSet
  rw [sq_cost _ _ hD, integral_congr_ae hz,integral_indicator_const _ (MeasurableSet.iUnion hR)]
  change ν.real (⋃ i, R i) * 1 / 2 = _
  rw [hs.2]
  simp_rw [hv]
  rw [hsplit]
  have hsym : (∑' i, μ.real (P.side (i,false) ∩ D) * μ.real (P.side (i,true) ∩ D)) =
      ∑' i, μ.real (P.side (i,true) ∩ D) * μ.real (P.side (i,false) ∩ D) :=
    tsum_congr fun _ => mul_comm _ _
  rw [hsym]
  ring

theorem induced_energy (P : QuotientPairing W A) (E : Set I) (hE : MeasurableSet E) :
    qSet (exteriorCompletion W A P.measurable) E =
      cut (exteriorCompletion W A P.measurable) (E \ A) (E ∩ A) +
      ∑' i, μ.real (P.side (i,true) ∩ E) * μ.real (P.side (i,false) ∩ E) := by
  let U := exteriorCompletion W A P.measurable
  have hD := hE.diff P.measurable
  have hB := hE.inter P.measurable
  have hd : Disjoint (E ∩ A) (E \ A) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hz : qSet U (E ∩ A) = 0 := by
    apply (graphon_indicator_energy_zero_iff U _ hB).mpr
    exact ae_mono (Measure.restrict_mono_set _ (prod_mono inter_subset_right inter_subset_right))
      (exteriorCompletion_anchor_independent W A P.measurable)
  have h := sq_cost_union U hB hD hd
  change qSet U ((E ∩ A) ∪ (E \ A)) =
    qSet U (E ∩ A) + cut U (E \ A) (E ∩ A) + qSet U (E \ A) at h
  rw [inter_union_sdiff E A,hz,zero_add,P.exterior_energy _ hD (fun _ hx => hx.2)] at h
  have hs (i : P.Index × Bool) : P.side i ∩ (E \ A) = P.side i ∩ E := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.1⟩,
      fun hx => ⟨hx.1,hx.2,(P.side_subset_exterior i hx.1).1⟩⟩
  simpa only [hs] using h


/-- The free class together with the larger side of every pair is independent.
In the scaled mass units this forces the smaller sides to total at least two. -/
theorem small_mass_sum_lower (P : QuotientPairing W A)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5) :
    2 ≤ ∑' i, P.smallMass i := by
  let U := exteriorCompletion W A P.measurable
  let C := exteriorZero W A
  let L := ⋃ i : P.Index, P.side (i,true)
  let D := C ∪ L
  have hC := measurable_exteriorZero W A P.measurable
  have hL : MeasurableSet L := MeasurableSet.iUnion fun i => P.measurable_side (i,true)
  have hD : MeasurableSet D := hC.union hL
  have hsub : D ⊆ Aᶜ := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (P.side_subset_exterior (i,true) hi).1
  have he (i : P.Index) : P.side (i,false) ∩ D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxd⟩
    rcases hxd with hc | hl
    · exact (P.side_subset_exterior (i,false) hx).2 hc
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hl
      exact Set.disjoint_left.mp (P.side_disjoint
        (fun h => Bool.false_ne_true (congrArg Prod.snd h))) hx hj
  have hz : qSet U D = 0 := by rw [P.exterior_energy D hD hsub]; simp [he]
  have hDmass := (independent_mass_le U D hD hz).trans_eq hα
  have hd : Disjoint C L := by
    apply Set.disjoint_left.mpr
    intro x hc hl
    obtain ⟨i,hi⟩ := mem_iUnion.mp hl
    exact (P.side_subset_exterior (i,true) hi).2 hc
  have hs := mass_iUnion μ (fun i : P.Index => P.side (i,true))
    (fun i => P.measurable_side (i,true))
    (fun _ _ h => P.side_disjoint (fun hh => h (congrArg Prod.fst hh)))
  change μ.real (C ∪ L) ≤ _ at hDmass
  rw [measureReal_union hd hL,hs.2] at hDmass
  have h₀ := P.mass_series
  have htot := h₀.2.2.2
  unfold meanMass at htot
  rw [tsum_div_const,h₀.1.tsum_add h₀.2.1] at htot
  unfold freeMass largeMass at htot
  rw [tsum_mul_left] at htot
  linarith only [htot,hDmass]

theorem total_mean_range (P : QuotientPairing W A)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5) :
    2 ≤ ∑' i, P.meanMass i ∧ (∑' i, P.meanMass i) ≤ 3 ∧ P.freeMass ≤ 2 := by
  have h := P.mass_series
  have hs := P.small_mass_sum_lower hα
  have hm := h.2.1.tsum_le_tsum
    (fun i => show P.smallMass i ≤ P.meanMass i from by
      unfold meanMass
      linarith [(P.pair_mass_pos_ordered i).2]) h.2.2.1
  have hz : 0 ≤ P.freeMass := mul_nonneg (by norm_num) measureReal_nonneg
  exact ⟨hs.trans hm,by linarith only [h.2.2.2,hz],by linarith only [h.2.2.2,hs,hm]⟩


/-- The two sides have complementary anchor rows of equal anchor mass.
The row of the first side is the first component of a paired representative. -/
theorem side_anchor_profile (P : QuotientPairing W A) (i : P.Index × Bool)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1) :
    ∃ f : BinaryAnchorRow, (∫ z in A, f.val z ∂μ) = 1/5 ∧
      (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[(μ.prod μ).restrict (P.side i ×ˢ A)]
        (fun p : I × I => f.val p.2) ∧
      (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[(μ.prod μ).restrict
        (P.side (i.1,!i.2) ×ˢ A)] (fun p : I × I => f.complement.val p.2) := by
  obtain ⟨f,hf,hg⟩ := P.pair_side_opposite i
  have hrow (j : P.Index × Bool) (g : BinaryAnchorRow)
      (hg : (P.sideLabel j).fiber = middleProfileFiber W A g) :
      (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[(μ.prod μ).restrict (P.side j ×ˢ A)]
        (fun p : I × I => g.val p.2) := by
    have h₀ : (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
        (μ.prod μ).restrict (P.side j ×ˢ A)] W.toAEEqFun :=
      ae_mono (Measure.restrict_mono_set _
      (prod_mono (P.side_subset_exterior j) subset_rfl))
      (exteriorCompletion_anchor_profile W A P.measurable hb)
    have h₁ : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (P.side j ×ˢ A)] (fun p : I × I => row W p.1 p.2) :=
      ae_restrict_of_ae (row_eq W hb)
    refine h₀.trans (h₁.trans ?_)
    rw [← Measure.prod_restrict]
    have hm : MeasurableSet {p : I × I | row W p.1 p.2 = g.val p.2} :=
      measurableSet_eq_fun (meas_row W) (g.measurable_val.comp measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [ae_restrict_mem (P.measurable_side j)] with x hx
    have hx' : x ∈ middleProfileFiber W A g := hg ▸ hx.1
    exact ((mem_middleProfileFiber_iff W A g x).mp hx').2
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (P.sideLabel i).trimmed_pos.ne'
  have hx' : x ∈ middleProfileFiber W A f := hf ▸ hx.1
  obtain ⟨hm,hxrow⟩ := (mem_middleProfileFiber_iff W A f x).mp hx'
  have h : (∫ z in A, f.val z ∂μ) = anchorDegree W A x :=
    integral_congr_ae hxrow.symm
  exact ⟨f,h.trans hm.2,hrow i f hf,hrow (i.1,!i.2) f.complement hg⟩

/-- Each side can be combined with its nonneighbor half of the anchor into an
independent set, so its rescaled mass is at most two. -/
theorem side_mass_upper (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (i : P.Index × Bool) : 10 * μ.real (P.side i) ≤ 2 := by
  let U := exteriorCompletion W A P.measurable
  obtain ⟨f,hfm,hf,_⟩ := P.side_anchor_profile i hb
  let B := A ∩ {z : I | f.val z = 0}
  let C := A ∩ {z : I | f.val z = 1}
  let D := P.side i
  have hB := P.measurable.inter (measurableSet_eq_fun f.measurable_val (measurable_const (a := 0)))
  have hC := P.measurable.inter (measurableSet_eq_fun f.measurable_val (measurable_const (a := 1)))
  have hD := P.measurable_side i
  have hBC : B ∪ C = A := by
    ext z
    exact ⟨fun hz => hz.elim And.left And.left, fun hz =>
      (f.binary_val z).elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)⟩
  have hdBC : Disjoint B C := Set.disjoint_left.mpr fun _ hb hc => zero_ne_one (hb.2.symm.trans hc.2)
  have hCmass : μ.real C = 1/5 := by
    have he : (∫ z in A, f.val z ∂μ) = μ.real C := by
      have hCI : (∫ z, C.indicator (fun _ => (1 : ℝ)) z ∂μ) = μ.real C := by
        have hc := integral_indicator_const (μ := μ) (1 : ℝ) hC
        simpa only [smul_eq_mul,mul_one] using hc
      rw [← integral_indicator P.measurable, ← hCI]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        by_cases hz : z ∈ A
        · rcases f.binary_val z with hf | hf <;> simp [C,hz,hf]
        · simp [C,hz]
    exact he.symm.trans hfm
  have hBmass : μ.real B = 1/5 := by
    have h := (measureReal_union (μ := μ) hdBC hC).symm
    rw [hBC,P.mass,hCmass] at h
    linarith only [h]
  have hDsub : D ⊆ Aᶜ := (P.side_subset_exterior i).trans sdiff_subset
  have hDB : Disjoint B D := Set.disjoint_left.mpr fun _ hb hd => hDsub hd hb.1
  have hBzero : qSet U B = 0 :=
    (graphon_indicator_energy_zero_iff U B hB).mpr
      (ae_mono (Measure.restrict_mono_set _ (prod_mono inter_subset_left inter_subset_left))
        (exteriorCompletion_anchor_independent W A P.measurable))
  have hcross : cut U D B = 0 := by
    have hh := ae_mono (Measure.restrict_mono_set _
      (prod_mono (show D ⊆ D from subset_rfl) (show B ⊆ A from inter_subset_left))) hf
    have ht : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (D ×ˢ B)] 0 := by
      filter_upwards [hh, ae_restrict_mem (hD.prod hB)] with p hp hp'
      exact hp.trans hp'.2.2
    unfold cut
    rw [integral_congr_ae ht]
    simp
  have hDe : qSet U D = 0 := by
    rw [P.exterior_energy D hD hDsub]
    have hzero (j : P.Index) :
        μ.real (P.side (j,true) ∩ D) * μ.real (P.side (j,false) ∩ D) = 0 := by
      by_cases h : (j,true) = i
      · have hh : (j,false) ≠ i := fun hx => Bool.false_ne_true (congrArg Prod.snd (hx.trans h.symm))
        rw [(P.side_disjoint hh).inter_eq, measureReal_empty, mul_zero]
      · rw [(P.side_disjoint h).inter_eq, measureReal_empty, zero_mul]
    simp only [hzero,tsum_zero]
  have hQ : qSet U (B ∪ D) = 0 := by
    have hh : qSet U (B ∪ D) = qSet U B + cut U D B + qSet U D :=
      sq_cost_union U hB hD hDB
    rw [hh,hBzero,hcross,hDe]
    ring
  have h := (independent_mass_le U _ (hB.union hD) hQ).trans_eq hα
  rw [measureReal_union hDB hD,hBmass] at h
  linarith only [h]


/-- Every system of exact scaled exterior quotas, together with the whole
free class, is attained by one measurable induced set. -/
theorem realize_exterior_quotas (P : QuotientPairing W A) (q : P.Index × Bool → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 10 * μ.real (P.side i)) :
    ∃ D : Set I, MeasurableSet D ∧ D ⊆ Aᶜ ∧
      10 * μ.real D = P.freeMass + (∑' i, q i) ∧
      100 * qSet (exteriorCompletion W A P.measurable) D =
        ∑' i, q (i,true) * q (i,false) := by
  classical
  have hex (i : P.Index × Bool) := carve (P.measurable_side i)
    (div_nonneg (hq i).1 (by norm_num : (0:ℝ) ≤ 10))
    (show q i / 10 ≤ μ.real (P.side i) by linarith only [(hq i).2])
  choose S hSsub hSmeas hSmass using hex
  let C := exteriorZero W A
  let B := ⋃ i, S i
  let D := C ∪ B
  have hB := MeasurableSet.iUnion hSmeas
  have hD : MeasurableSet D := (measurable_exteriorZero W A P.measurable).union hB
  have hBD : Disjoint C B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact (P.side_subset_exterior i (hSsub i hi)).2 hx
  have hDsub : D ⊆ Aᶜ := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (P.side_subset_exterior i (hSsub i hi)).1
  have hs := mass_iUnion μ S hSmeas
    (fun i j hij => (P.side_disjoint hij).mono (hSsub i) (hSsub j))
  refine ⟨D,hD,hDsub,?_,?_⟩
  · change 10 * μ.real (C ∪ B) = _
    rw [measureReal_union hBD hB,hs.2]
    simp_rw [hSmass]
    rw [tsum_div_const]
    unfold freeMass
    ring
  have hi (i : P.Index × Bool) : P.side i ∩ D = S i := by
    ext x
    constructor
    · rintro ⟨hx,hc | hb⟩
      · exact ((P.side_subset_exterior i hx).2 hc).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
        have hh : i = j := by
          by_contra hn
          exact Set.disjoint_left.mp (P.side_disjoint hn) hx (hSsub j hj)
        subst j
        exact hj
    · exact fun hx => ⟨hSsub i hx,Or.inr (mem_iUnion.mpr ⟨i,hx⟩)⟩
  rw [P.exterior_energy D hD hDsub]
  simp_rw [hi,hSmass]
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => by ring


theorem exterior_quota_budget (P : QuotientPairing W A)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (q : P.Index × Bool → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 10 * μ.real (P.side i))
    (hMass : P.freeMass + (∑' i, q i) = 5) :
    2 ≤ ∑' i, q (i,true) * q (i,false) := by
  obtain ⟨D,hD,_,hDmass,hE⟩ := P.realize_exterior_quotas q hq
  rw [hMass] at hDmass
  have hf : kernelHalf μ (D.indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hD,?_,?_⟩
    · intro x
      by_cases hx : x ∈ D <;> simp [hx]
    · rw [integral_indicator_const _ hD]
      simp only [smul_eq_mul,mul_one]
      linarith only [hDmass]
  have h := halfInf_le_energy (exteriorCompletion W A P.measurable) hf
  change halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun ≤
    qSet (exteriorCompletion W A P.measurable) D at h
  rw [hβ] at h
  linarith only [h,hE]

/-- Filling the larger side first realizes the usual quadratic estimate
without any assumption on the number of pairs. -/
private theorem pair_fill {L S t : ℝ} (hS : 0 ≤ S) (hSL : S ≤ L)
    (ht : (L+S)/2 ≤ t) (ht' : t ≤ L+S) :
    let l := min t L
    let r := t-l
    0 ≤ l ∧ l ≤ L ∧ 0 ≤ r ∧ r ≤ S ∧ l*r ≤ (L+S)/2*(t-(L+S)/2) := by
  have hL := hS.trans hSL
  dsimp
  by_cases h : t ≤ L
  · rw [min_eq_left h,sub_self,mul_zero]
    exact ⟨by linarith only [ht,hL,hS],h,le_rfl,hS,
      mul_nonneg (by linarith only [hS,hL]) (sub_nonneg.mpr ht)⟩
  · have h' := le_of_not_ge h
    rw [min_eq_right h']
    refine ⟨hL,le_rfl,sub_nonneg.mpr h',by linarith only [ht'],?_⟩
    nlinarith only [mul_nonneg
      (show 0 ≤ L-(L+S)/2 by linarith only [hSL])
      (show 0 ≤ L+(L+S)/2-t by linarith only [hSL,ht'])]

/-- In the branch where every pair has mean mass at most one, equality
forces three pairs of mean mass one and a null free class. -/
theorem unit_means_branch (P : QuotientPairing W A)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (hc : ∀ i, P.meanMass i ≤ 1) :
    P.freeMass = 0 ∧ (∀ i, P.meanMass i = 1) ∧ Nat.card P.Index = 3 := by
  classical
  let m := P.meanMass
  let s : ℝ := ∑' i, m i
  let k : ℝ := (s-1)/s
  obtain ⟨hsl,hsr,_⟩ := P.total_mean_range hα
  have hsp : 0 < s := by change 0 < (∑' i, m i); linarith only [hsl]
  have hk : 0 ≤ k := div_nonneg (by change 0 ≤ s-1; linarith only [hsl]) hsp.le
  have hk' : k ≤ 1 := (div_le_one hsp).mpr (by linarith only [])
  have hkm : k*s = s-1 := div_mul_cancel₀ _ hsp.ne'
  have hmpos (i : P.Index) : 0 < m i := by
    have h := P.pair_mass_pos_ordered i
    change 0 < (P.largeMass i + P.smallMass i)/2
    linarith only [h.1,h.2]
  let t (i : P.Index) : ℝ := (1+k)*m i
  let l (i : P.Index) := min (t i) (P.largeMass i)
  let r (i : P.Index) := t i - l i
  let q (i : P.Index × Bool) := if i.2 then l i.1 else r i.1
  have hfill (i : P.Index) : 0 ≤ l i ∧ l i ≤ P.largeMass i ∧
      0 ≤ r i ∧ r i ≤ P.smallMass i ∧ l i*r i ≤ k * (m i)^2 := by
    have hmle : m i ≤ t i := by
      dsimp only [t]
      nlinarith only [mul_nonneg hk (hmpos i).le]
    have ht : t i ≤ P.largeMass i+P.smallMass i := by
      rw [show P.largeMass i + P.smallMass i = 2*m i by dsimp [m,meanMass]; ring]
      change (1+k)*m i ≤ 2*m i
      exact mul_le_mul_of_nonneg_right (by linarith only [hk']) (hmpos i).le
    have h := pair_fill (P.pair_mass_pos_ordered i).1.le (P.pair_mass_pos_ordered i).2 hmle ht
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    exact h.2.2.2.2.trans_eq (by change m i*(t i-m i) = _; dsimp only [t]; ring)
  have hq (i : P.Index × Bool) : 0 ≤ q i ∧ q i ≤ 10 * μ.real (P.side i) := by
    rcases i with ⟨i,b⟩
    cases b
    · exact ⟨(hfill i).2.2.1,(hfill i).2.2.2.1⟩
    · exact ⟨(hfill i).1,(hfill i).2.1⟩
  have hall := mass_iUnion μ P.side P.measurable_side P.side_disjoint
  have hqs : Summable q := .of_nonneg_of_le (fun i => (hq i).1) (fun i => (hq i).2)
    (hall.1.mul_left 10)
  have hls : Summable l := P.mass_series.1.of_nonneg_of_le
    (fun i => (hfill i).1) (fun i => (hfill i).2.1)
  have hrs : Summable r := P.mass_series.2.1.of_nonneg_of_le
    (fun i => (hfill i).2.2.1) (fun i => (hfill i).2.2.2.1)
  have hqsEq : (∑' i, q i) = (1+k)*s := by
    rw [tsum_pair_sides hqs]
    change (∑' i, l i) + (∑' i, r i) = _
    rw [← hls.tsum_add hrs]
    have he (i : P.Index) : l i+r i = (1+k)*m i := by dsimp [r,t]; ring
    simp_rw [he,tsum_mul_left]
    rfl
  have hmass : P.freeMass + (∑' i, q i) = 5 := by
    rw [hqsEq]
    nlinarith only [P.mass_series.2.2.2,hkm]
  have hlow := P.exterior_quota_budget hβ q hq hmass
  change 2 ≤ ∑' i, l i*r i at hlow
  have hm2 : Summable (fun i => (m i)^2) := P.mass_series.2.2.1.of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun i => by
      nlinarith only [mul_nonneg (hmpos i).le (sub_nonneg.mpr (hc i))])
  have hsqr : (∑' i, (m i)^2) ≤ s := hm2.tsum_le_tsum (fun i => by
    nlinarith only [mul_nonneg (hmpos i).le (sub_nonneg.mpr (hc i))]) P.mass_series.2.2.1
  have hbound := hm2.mul_left k
  have henergy : 2 ≤ k * (∑' i, (m i)^2) := by
    have hs' := hbound.of_nonneg_of_le
      (fun i => mul_nonneg (hfill i).1 (hfill i).2.2.1) (fun i => (hfill i).2.2.2.2)
    have hh := hs'.tsum_le_tsum (fun i => (hfill i).2.2.2.2) hbound
    rw [tsum_mul_left] at hh
    exact hlow.trans hh
  have h3 : s = 3 := by
    apply le_antisymm hsr
    linarith only [henergy,mul_le_mul_of_nonneg_left hsqr hk,hkm]
  have hkval : k = 2/3 := by dsimp [k]; rw [h3]; norm_num
  have hEq : (∑' i, (m i)^2) = s := by
    rw [hkval] at henergy
    linarith only [hsqr,h3,henergy]
  have hdSum := P.mass_series.2.2.1.sub hm2
  have hd0 : (∑' i, (m i - (m i)^2)) = 0 := by
    rw [P.mass_series.2.2.1.tsum_sub hm2,hEq]
    exact sub_self s
  have hOne (i : P.Index) : m i = 1 := by
    have hle := hdSum.le_tsum i (fun j _ => by
      nlinarith only [mul_nonneg (hmpos j).le (sub_nonneg.mpr (hc j))])
    change m i-(m i)^2 ≤ _ at hle
    rw [hd0] at hle
    apply le_antisymm (hc i)
    by_contra! hlt
    nlinarith only [hle,mul_pos (hmpos i) (sub_pos.mpr hlt)]
  refine ⟨by linarith only [P.mass_series.2.2.2,h3],hOne,?_⟩
  have hc' : Summable (fun _ : P.Index => (1 : ℝ)) := by
    convert P.mass_series.2.2.1 using 1
    funext i
    exact (hOne i).symm
  letI : Finite P.Index := Finite.of_summable_const one_pos hc'
  letI := Fintype.ofFinite P.Index
  rw [Nat.card_eq_fintype_card]
  have hs' : s = (Fintype.card P.Index : ℝ) := by
    change (∑' i, m i) = _
    simp [tsum_fintype,hOne]
  exact_mod_cast hs'.symm.trans h3


/-- Exact induced energy in quotient coordinates. The free class contributes
only against the anchor, and each orientation of a paired side uses its
actual anchor profile. The pair term already counts unordered edges. -/
theorem induced_energy_in_profiles (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1) :
    ∃ f : P.Index × Bool → BinaryAnchorRow,
      (∀ i, (∫ z in A, (f i).val z ∂μ) = 1/5) ∧
      (∀ E : Set I, MeasurableSet E →
        qSet (exteriorCompletion W A P.measurable) E =
          μ.real (E ∩ exteriorZero W A) * μ.real (E ∩ A) +
          (∑' i, μ.real (E ∩ P.side i) * ∫ z in E ∩ A, (f i).val z ∂μ) +
          (∑' i, μ.real (P.side (i,true) ∩ E) * μ.real (P.side (i,false) ∩ E))) := by
  classical
  have hpf (i : P.Index × Bool) := P.side_anchor_profile i hb
  choose f hfm hfr _ using hpf
  refine ⟨f,hfm,?_⟩
  intro E hE
  let U := exteriorCompletion W A P.measurable
  let B := E ∩ A
  let D := E \ A
  let C := E ∩ exteriorZero W A
  let R (i : P.Index × Bool) := (E ∩ P.side i) ×ˢ B
  have hB := hE.inter P.measurable
  have hC := hE.inter (measurable_exteriorZero W A P.measurable)
  have hR (i : P.Index × Bool) : MeasurableSet (R i) :=
    (hE.inter (P.measurable_side i)).prod hB
  have he : (D ×ˢ B) =ᵐ[μ.prod μ] (C ×ˢ B) ∪ ⋃ i, R i := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae P.ae_union_side]
      with p hp
    have hEq : (p.1 ∈ ⋃ i, P.side i) ↔ p.1 ∈ Aᶜ \ exteriorZero W A := Iff.of_eq hp
    apply propext
    constructor
    · rintro ⟨⟨hx,ha⟩,hy⟩
      by_cases hz : p.1 ∈ exteriorZero W A
      · exact Or.inl ⟨⟨hx,hz⟩,hy⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hEq.mpr ⟨ha,hz⟩)
        exact Or.inr (mem_iUnion.mpr ⟨i,⟨hx,hi⟩,hy⟩)
    · rintro (⟨⟨hx,hz⟩,hy⟩ | hh)
      · exact ⟨⟨hx,hz.1⟩,hy⟩
      · obtain ⟨i,⟨hx,hs⟩,hy⟩ := mem_iUnion.mp hh
        exact ⟨⟨hx,(P.side_subset_exterior i hs).1⟩,hy⟩
  have hd : Disjoint (C ×ˢ B) (⋃ i, R i) := by
    apply Set.disjoint_left.mpr
    intro p hp h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (P.side_subset_exterior i hi.1.2).2 hp.1.2
  have hD : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (P.side_disjoint hij) hp.1.2 hq.1.2
  have hu (S : Set (I × I)) : IntegrableOn U.toAEEqFun S (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).integrableOn
  have hcross : cut U D B = μ.real C * μ.real B +
      ∑' i, μ.real (E ∩ P.side i) * ∫ z in B, (f i).val z ∂μ := by
    unfold cut
    rw [setIntegral_congr_set he,setIntegral_union hd (MeasurableSet.iUnion hR) (hu _) (hu _),
      integral_iUnion hR hD (hu _)]
    have hc : (∫ p in C ×ˢ B, U.toAEEqFun p ∂μ.prod μ) = μ.real C * μ.real B := by
      rw [integral_congr_ae (ae_mono (Measure.restrict_mono_set _
        (prod_mono inter_subset_right inter_subset_right))
        (exteriorCompletion_full_attachment W A P.measurable))]
      simp [C,B,integral_const,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rw [hc]
    congr 1
    apply tsum_congr
    intro i
    have hrect : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (R i)] (fun p : I × I => (f i).val p.2) :=
      ae_mono (Measure.restrict_mono_set _ (prod_mono inter_subset_right inter_subset_right)) (hfr i)
    change (∫ p in (E ∩ P.side i) ×ˢ B, U.toAEEqFun p ∂μ.prod μ) = _
    rw [integral_congr_ae hrect, ← Measure.prod_restrict,integral_fun_snd]
    simp only [measureReal_restrict_apply_univ,smul_eq_mul]
  rw [P.induced_energy E hE]
  rw [show cut (exteriorCompletion W A P.measurable) (E \ A) (E ∩ A) = cut U D B from rfl,hcross]


/-- A quotient cannot have zero pairs. With one pair both its sides, the
free class, and the two anchor halves have mass two in the rescaled units. -/
theorem pair_index_nonempty (P : QuotientPairing W A)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5) :
    Nonempty P.Index := by
  by_contra! h
  letI : IsEmpty P.Index := h
  have hh := (P.total_mean_range hα).1
  norm_num at hh

theorem single_pair_masses (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (i : P.Index) (h : ∀ j : P.Index, j = i) :
    P.largeMass i = 2 ∧ P.smallMass i = 2 ∧ P.freeMass = 2 := by
  have hs := P.small_mass_sum_lower hα
  have ht := P.mass_series.2.2.2
  rw [tsum_eq_single i (fun j hj => (hj (h j)).elim)] at hs ht
  have hL := P.side_mass_upper hb hα (i,true)
  have hS := P.side_mass_upper hb hα (i,false)
  change P.largeMass i ≤ 2 at hL
  change P.smallMass i ≤ 2 at hS
  have hm := (P.pair_mass_pos_ordered i).2
  have hLe : P.largeMass i = 2 := by linarith only [hs,hL,hm]
  have hSe : P.smallMass i = 2 := le_antisymm hS hs
  unfold meanMass at ht
  exact ⟨hLe,hSe,by linarith only [ht,hLe,hSe]⟩

private theorem paired_quota_budget (P : QuotientPairing W A)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (l r : P.Index → ℝ)
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ P.largeMass i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ P.smallMass i)
    (hm : P.freeMass + ((∑' i, l i) + ∑' i, r i) = 5) :
    2 ≤ ∑' i, l i * r i := by
  let q : P.Index × Bool → ℝ := fun i => if i.2 then l i.1 else r i.1
  have hq (i : P.Index × Bool) : 0 ≤ q i ∧ q i ≤ 10 * μ.real (P.side i) := by
    rcases i with ⟨i,b⟩
    cases b
    · exact hr i
    · exact hl i
  have hs := mass_iUnion μ P.side P.measurable_side P.side_disjoint
  have hqs : Summable q := .of_nonneg_of_le (fun i => (hq i).1) (fun i => (hq i).2) (hs.1.mul_left 10)
  exact P.exterior_quota_budget hβ q hq (by rw [tsum_pair_sides hqs]; exact hm)

private theorem tsum_replace {J : Type*} {f : J → ℝ} (hf : Summable f) (i : J) (a : ℝ)
    [DecidableEq J] :
    (∑' j, if j = i then a else f j) = (∑' j, f j) + (a - f i) := by
  let g : J → ℝ := fun j => if j = i then a-f i else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := {i}) (by
    intro j hj
    have hne : j ≠ i := by simpa using hj
    simp [g,hne])
  have he (j : J) : (if j = i then a else f j) = f j + g j := by
    by_cases h : j = i
    · subst j
      simp [g]
    · simp [g,h]
  simp_rw [he]
  have hsing : (∑' j, g j) = g i := tsum_eq_single i (fun j hj => by simp [g,hj])
  rw [hf.tsum_add hg,hsing]
  simp [g]

/-- Leaving all other pairs full, removing one scaled mass unit from a
single pair and taking the entire free class gives an exact half. -/
theorem one_pair_trim_budget (P : QuotientPairing W A)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (hcap : ∀ i, P.meanMass i ≤ 2) [DecidableEq P.Index]
    (i : P.Index) (a b : ℝ)
    (ha : 0 ≤ a ∧ a ≤ P.largeMass i) (hb : 0 ≤ b ∧ b ≤ P.smallMass i)
    (ht : a+b = P.largeMass i + P.smallMass i - 1) :
    2 ≤ a*b + ∑' j, if j = i then 0 else P.largeMass j * P.smallMass j := by
  classical
  let l (j : P.Index) := if j = i then a else P.largeMass j
  let r (j : P.Index) := if j = i then b else P.smallMass j
  have hl (j : P.Index) : 0 ≤ l j ∧ l j ≤ P.largeMass j := by
    by_cases hj : j = i
    · simpa [l,hj] using ha
    · have hp := P.pair_mass_pos_ordered j
      simp [l,hj,hp.1.le.trans hp.2]
  have hr (j : P.Index) : 0 ≤ r j ∧ r j ≤ P.smallMass j := by
    by_cases hj : j = i
    · simpa [r,hj] using hb
    · simp [r,hj,(P.pair_mass_pos_ordered j).1.le]
  have hSeries := P.mass_series
  have hMass := hSeries.2.2.2
  unfold meanMass at hMass
  rw [tsum_div_const,hSeries.1.tsum_add hSeries.2.1] at hMass
  have hBudget : P.freeMass + ((∑' j, l j) + ∑' j, r j) = 5 := by
    unfold l r
    rw [tsum_replace hSeries.1,tsum_replace hSeries.2.1]
    linarith only [hMass,ht]
  have he := P.paired_quota_budget hβ l r hl hr hBudget
  have hmpositive (j : P.Index) : 0 ≤ P.meanMass j := by
    unfold meanMass
    have hp := P.pair_mass_pos_ordered j
    linarith only [hp.1,hp.2]
  have hprob : Summable (fun j => P.largeMass j * P.smallMass j) :=
    (hSeries.2.2.1.mul_left 2).of_nonneg_of_le
      (fun j => mul_nonneg ((P.pair_mass_pos_ordered j).1.le.trans (P.pair_mass_pos_ordered j).2)
          (P.pair_mass_pos_ordered j).1.le)
      (fun j => by
        have h := mul_nonneg (hmpositive j) (sub_nonneg.mpr (hcap j))
        unfold meanMass at h ⊢
        nlinarith only [h,sq_nonneg (P.largeMass j - P.smallMass j)])
  have heq (j : P.Index) : l j*r j = if j = i then a*b else P.largeMass j*P.smallMass j := by
    by_cases hj : j = i <;> simp [l,r,hj]
  simp_rw [heq] at he
  rw [tsum_replace hprob] at he
  rw [tsum_replace hprob]
  linarith only [he]


theorem mean_mass_upper (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (i : P.Index) : P.meanMass i ≤ 2 := by
  have hL := P.side_mass_upper hb hα (i,true)
  have hS := P.side_mass_upper hb hα (i,false)
  change P.largeMass i ≤ 2 at hL
  change P.smallMass i ≤ 2 at hS
  unfold meanMass
  linarith only [hL,hS]

private theorem product_le_mean_sq (P : QuotientPairing W A) (i : P.Index) :
    P.largeMass i * P.smallMass i ≤ (P.meanMass i)^2 := by
  unfold meanMass
  nlinarith only [sq_nonneg (P.largeMass i-P.smallMass i)]

/-- If one mean exceeds one and there is a second pair, it must form a
two-pair sum greater than two with some partner index. -/
theorem exists_large_two_pair_sum (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (i : P.Index) (hi : 1 < P.meanMass i) (hother : ∃ j : P.Index, j ≠ i) :
    ∃ j : P.Index, j ≠ i ∧ 2 < P.meanMass i + P.meanMass j := by
  classical
  by_contra! hn
  let p := P.meanMass i
  have hpCap : p < 2 := by
    obtain ⟨j,hj⟩ := hother
    have hm := P.pair_mass_pos_ordered j
    have ht := hn j hj
    unfold meanMass at ht
    change (P.largeMass i + P.smallMass i)/2 < 2
    linarith only [hm.1,hm.2,ht]
  let t := 2*p-1
  let a := min t (P.largeMass i)
  let b := t-a
  have htEq : t = P.largeMass i+P.smallMass i-1 := by dsimp [t,p,meanMass]; ring
  have ht₀ : p ≤ t := by dsimp [t]; linarith only [hi]
  have ht₁ : t ≤ P.largeMass i+P.smallMass i := by rw [htEq]; linarith
  have hfill := pair_fill (P.pair_mass_pos_ordered i).1.le (P.pair_mass_pos_ordered i).2 ht₀ ht₁
  have hab : a+b = P.largeMass i+P.smallMass i-1 := by rw [← htEq]; dsimp [b]; ring
  have hcost := P.one_pair_trim_budget hβ (P.mean_mass_upper hb hα) i a b
    ⟨hfill.1,hfill.2.1⟩ ⟨hfill.2.2.1,hfill.2.2.2.1⟩ hab
  have hleft : a*b ≤ p*(p-1) := hfill.2.2.2.2.trans_eq (by change p*(t-p) = _; dsimp [t]; ring)
  let f (j : P.Index) := if j = i then 0 else P.largeMass j * P.smallMass j
  let g (j : P.Index) := if j = i then 0 else (2-p)*P.meanMass j
  have hm (j : P.Index) : 0 ≤ P.meanMass j := by
    unfold meanMass
    have hh := P.pair_mass_pos_ordered j
    linarith only [hh.1,hh.2]
  have hpoint (j : P.Index) : f j ≤ g j := by
    by_cases hj : j = i
    · simp [f,g,hj]
    · simp only [f,g,if_neg hj]
      exact (P.product_le_mean_sq j).trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith only [hn j hj]) (hm j))
  have hnn (j : P.Index) : 0 ≤ (2-p)*P.meanMass j :=
    mul_nonneg (sub_nonneg.mpr hpCap.le) (hm j)
  have hG : Summable g := (P.mass_series.2.2.1.mul_left (2-p)).of_nonneg_of_le
    (fun j => by by_cases hj : j = i <;> simp [g,hj,hnn j])
    (fun j => by
      change g j ≤ (2-p)*P.meanMass j
      by_cases hj : j = i
      · simpa only [g,if_pos hj] using hnn j
      · simp [g,hj])
  have hF : Summable f := hG.of_nonneg_of_le
    (fun j => by
      have hh := P.pair_mass_pos_ordered j
      by_cases hj : j = i
      · simp [f,hj]
      · simpa only [f,if_neg hj] using mul_nonneg (hh.1.le.trans hh.2) hh.1.le) hpoint
  have htail := hF.tsum_le_tsum hpoint hG
  unfold g at htail
  rw [tsum_replace (P.mass_series.2.2.1.mul_left (2-p)),tsum_mul_left] at htail
  have htotal := (P.total_mean_range hα).2.1
  have hmul := mul_le_mul_of_nonneg_left htotal (sub_nonneg.mpr hpCap.le)
  change 2 ≤ a*b + (∑' j, f j) at hcost
  nlinarith only [hcost,hleft,htail,hmul,mul_neg_of_pos_of_neg (show 0 < p-1 by linarith only [hi])
    (show p-2 < 0 by linarith only [hpCap])]

/-- In the unit-means case an imbalanced pair creates a strict exterior half.
Thus the three surviving pairs each have two sides of mass one. -/
theorem unit_means_balanced (P : QuotientPairing W A)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (hc : ∀ i, P.meanMass i ≤ 1) :
    P.freeMass = 0 ∧ Nat.card P.Index = 3 ∧
      ∀ i, P.largeMass i = 1 ∧ P.smallMass i = 1 := by
  classical
  obtain ⟨hfree,hone,hcard⟩ := P.unit_means_branch hα hβ hc
  have hs : Summable (fun _ : P.Index => (1 : ℝ)) := by
    convert P.mass_series.2.2.1 using 1
    funext i
    exact (hone i).symm
  letI : Finite P.Index := Finite.of_summable_const one_pos hs
  letI := Fintype.ofFinite P.Index
  have hcard' : Fintype.card P.Index = 3 := by rwa [← Nat.card_eq_fintype_card]
  refine ⟨hfree,hcard,fun i => ?_⟩
  have he (j : P.Index) : P.largeMass j+P.smallMass j = 2 := by
    have h := hone j
    unfold meanMass at h
    linarith only [h]
  have hL (j : P.Index) : 1 ≤ P.largeMass j := by
    linarith only [he j,(P.pair_mass_pos_ordered j).2]
  suffices hI : P.largeMass i ≤ 1 from
    ⟨le_antisymm hI (hL i),by linarith only [he i,hI,hL i]⟩
  by_contra! hi
  obtain ⟨k,hk⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard']; decide) i
  have hBudget := P.one_pair_trim_budget hβ (fun j => by rw [hone]; norm_num) k 1 0
    ⟨by norm_num,hL k⟩ ⟨le_rfl,(P.pair_mass_pos_ordered k).1.le⟩ (by rw [he]; norm_num)
  let f (j : P.Index) := if j = k then 0 else P.largeMass j * P.smallMass j
  let g (j : P.Index) := if j = k then (0:ℝ) else 1
  have hfg (j : P.Index) : f j ≤ g j := by
    by_cases hj : j = k
    · simp [f,g,hj]
    · have h := P.product_le_mean_sq j
      rw [hone] at h
      simpa [f,g,hj] using h
  have hstrict : f i < g i := by
    simp only [f,g,if_neg hk.symm]
    have hs' : P.smallMass i = 2 - P.largeMass i := by linarith only [he i]
    rw [hs']
    calc
      _ = 1-(P.largeMass i-1)^2 := by ring
      _ < 1 := sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr hi))
  have hsum : (∑' j, f j) < ∑' j, g j := Summable.tsum_lt_tsum hfg hstrict (Summable.of_finite (f := f)) (Summable.of_finite (f := g))
  have hg : (∑' j, g j) = 2 := by
    unfold g
    rw [tsum_replace hs,tsum_fintype]
    norm_num [hcard']
  rw [hg] at hsum
  change 2 ≤ 1*0 + (∑' j, f j) at hBudget
  linarith only [hBudget,hsum]


/-- Build the quotient from the original boundary graphon using the checked
one-fifth floor. The constructor does not need independence of a chosen
exterior witness. -/
theorem atBoundary (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hm : μ.real A = 2/5)
    (hind : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0) : QuotientPairing W A := by
  have hq : qSet W A = 0 := (graphon_indicator_energy_zero_iff W A hA).mpr hind
  exact ⟨ht,hA,hm,lowAnchor_null_of_small W ht hb hα hβ A hA hm hq
    (lowAnchor_not_large W ht hb hα hβ A hA hm hq)⟩

/-- The exterior arithmetic reduces the equality classification to a single
balanced pair, a two-pair sum exceeding two, or three balanced unit pairs.
The two-pair alternative still needs a mixed anchor/exterior witness. -/
theorem mass_alternatives (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    (∃ i : P.Index, (∀ j : P.Index, j = i) ∧
      P.largeMass i = 2 ∧ P.smallMass i = 2 ∧ P.freeMass = 2) ∨
    (∃ i j : P.Index, j ≠ i ∧ 2 < P.meanMass i + P.meanMass j) ∨
    (P.freeMass = 0 ∧ Nat.card P.Index = 3 ∧
      ∀ i, P.largeMass i = 1 ∧ P.smallMass i = 1) := by
  classical
  by_cases h : ∀ i, P.meanMass i ≤ 1
  · exact Or.inr (Or.inr (P.unit_means_balanced hα hβ h))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    by_cases ho : ∃ j : P.Index, j ≠ i
    · obtain ⟨j,hj,hp⟩ := P.exists_large_two_pair_sum hb hα hβ i hi ho
      exact Or.inr (Or.inl ⟨i,j,hj,hp⟩)
    · have he (j : P.Index) : j = i := by
        by_contra hj
        exact ho ⟨j,hj⟩
      exact Or.inl ⟨i,he,P.single_pair_masses hb hα i he⟩

end QuotientPairing
end Erdos128StripCompactness
