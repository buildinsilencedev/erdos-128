import StripProfilePairing

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume

/-- The low class is kept outside the exterior independent-set construction. -/
def lowAnchor (W : GraphonI) (A : Set I) : Set I :=
  Aᶜ ∩ {x | anchorDegree W A x < 1/5}

def highAnchor (W : GraphonI) (A : Set I) : Set I :=
  Aᶜ ∩ {x | 1/5 < anchorDegree W A x}

theorem measurable_lowAnchor (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (lowAnchor W A) :=
  hA.compl.inter (measurableSet_lt (measurable_anchorDegree W A) measurable_const)

theorem measurable_middleAnchor (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (middleAnchor W A) :=
  hA.compl.inter (measurableSet_eq_fun (measurable_anchorDegree W A) measurable_const)

theorem measurable_highAnchor (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (highAnchor W A) :=
  hA.compl.inter (measurableSet_lt measurable_const (measurable_anchorDegree W A))

theorem middle_high_eq_exterior_sdiff_low (W : GraphonI) (A : Set I) :
    middleAnchor W A ∪ highAnchor W A = Aᶜ \ lowAnchor W A := by
  ext x
  change (x ∉ A ∧ anchorDegree W A x = 1/5) ∨
    (x ∉ A ∧ 1/5 < anchorDegree W A x) ↔
    x ∉ A ∧ ¬ (x ∉ A ∧ anchorDegree W A x < 1/5)
  constructor
  · rintro (⟨ha,h⟩ | ⟨ha,h⟩) <;> exact ⟨ha,fun hl => by linarith [hl.2]⟩
  · rintro ⟨ha,hn⟩
    have hh : (1:ℝ)/5 ≤ anchorDegree W A x := le_of_not_gt (fun hl => hn ⟨ha,hl⟩)
    rcases eq_or_lt_of_le hh with he | hl
    · exact Or.inl ⟨ha,he.symm⟩
    · exact Or.inr ⟨ha,hl⟩

theorem middle_high_mass (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (hm : μ.real A = 2/5) :
    μ.real (middleAnchor W A ∪ highAnchor W A) = 3/5 - μ.real (lowAnchor W A) := by
  rw [middle_high_eq_exterior_sdiff_low,
    measureReal_sdiff (show lowAnchor W A ⊆ Aᶜ from inter_subset_left)
      (measurable_lowAnchor W A hA)]
  have hh := measureReal_add_measureReal_compl (μ := μ) hA
  simp at hh
  linarith only [hh,hm]

/-- For a typical anchor pivot, the high class and its middle nonneighbors
form an independent exterior set. Whole paired sides have opposite bits,
so almost every middle edge has at least one endpoint seen by the pivot. -/
theorem ae_exterior_independent_witness (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hm : μ.real A = 2/5) :
    ∀ᵐ v ∂μ.restrict A, ∃ X : Set I, MeasurableSet X ∧
      X ⊆ Aᶜ \ lowAnchor W A ∧
      W.toAEEqFun =ᵐ[(μ.prod μ).restrict (X ×ˢ X)] 0 ∧
      μ.real X = 3/5 - μ.real (lowAnchor W A) - anchorDegree W (middleAnchor W A) v := by
  let M := middleAnchor W A
  let C := highAnchor W A
  have hM := measurable_middleAnchor W A hA
  have hC := measurable_highAnchor W A hA
  obtain ⟨_,_,hZ,_⟩ := exterior_profile_constraints W ht A hA hm
  change W.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ (C ∪ M))] 0 at hZ
  rw [EventuallyEq,ae_restrict_iff' (hC.prod (hC.union hM))] at hZ
  have hEdges := middle_edges_in_paired_fibers W ht A hA hm
  rw [ae_restrict_iff' (hM.prod hM)] at hEdges
  filter_upwards [simultaneous_paired_middle_view W A hA] with v hv
  let N := near W M v
  let X := (M ∪ C) \ N
  have hN : MeasurableSet N := meas_near W hM v
  have hX : MeasurableSet X := (hM.union hC).diff hN
  have hnsub : N ⊆ M ∪ C := inter_subset_left.trans subset_union_left
  have hmass : μ.real X = 3/5 - μ.real (lowAnchor W A) - anchorDegree W M v := by
    change μ.real ((M ∪ C) \ N) = _
    rw [measureReal_sdiff hnsub hN, middle_high_mass W A hA hm, anchorDegree_near W M v]
  refine ⟨X,hX,?_ ,?_,hmass⟩
  · rw [← middle_high_eq_exterior_sdiff_low]
    exact sdiff_subset
  · have hside : ∀ᵐ x ∂μ, ∀ S ∈ pairedMiddleFibers W A, ∀ T ∈ pairedMiddleFibers W A,
        OppositeMiddleFibers W A S T → x ∈ S → x ∈ X →
          ∀ᵐ y ∂μ, y ∈ T → y ∉ X := by
      classical
      let P := pairedMiddleFibers W A
      let J := ↥P
      letI : Countable J := (pairedMiddleFibers_countable W A hA).to_subtype
      have hs (S T : J) : ∀ᵐ x ∂μ, OppositeMiddleFibers W A S.val T.val → x ∈ S.val → x ∈ X →
          ∀ᵐ y ∂μ, y ∈ T.val → y ∉ X := by
        by_cases hp : OppositeMiddleFibers W A S.val T.val
        · obtain ⟨b,hb,hSv,hTv⟩ := hv S.val S.property T.val T.property hp
          rw [ae_restrict_iff' (pairedMiddleFibers_measurable W A hA S.property)] at hSv
          rw [ae_restrict_iff' (pairedMiddleFibers_measurable W A hA T.property)] at hTv
          have hseen (V : J) (x : I) (hx : x ∈ V.val)
              (ho : (supportAnchorRow W v).val x = 1) : x ∉ X := by
            intro hXx
            apply hXx.2
            refine ⟨pairedMiddleFibers_subset_middle W A V.property hx,?_⟩
            change 0 < W.toAEEqFun (v,x)
            by_contra! h
            change positiveIndicator W.toAEEqFun (v,x) = 1 at ho
            simp [positiveIndicator,not_lt_of_ge h] at ho
          filter_upwards [hSv] with x hx _ hxS hxX
          rcases hb with h | h
          · filter_upwards [hTv] with y hy hyT
            exact hseen T y hyT (by rw [hy hyT,h]; norm_num)
          · exact (hseen S x hxS ((hx hxS).trans h) hxX).elim
        · exact Eventually.of_forall fun _ h => (hp h).elim
      have ha : ∀ᵐ x ∂μ, ∀ S T : J, OppositeMiddleFibers W A S.val T.val →
          x ∈ S.val → x ∈ X → ∀ᵐ y ∂μ, y ∈ T.val → y ∉ X :=
        ae_all_iff.mpr (fun S => ae_all_iff.mpr (hs S))
      filter_upwards [ha] with x hx S hS T hT
      exact hx ⟨S,hS⟩ ⟨T,hT⟩
    have hside' : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
        ∀ S ∈ pairedMiddleFibers W A, ∀ T ∈ pairedMiddleFibers W A,
        OppositeMiddleFibers W A S T → x ∈ S → y ∈ T → x ∈ X → y ∈ X → False := by
      classical
      let P := pairedMiddleFibers W A
      let J := ↥P
      letI : Countable J := (pairedMiddleFibers_countable W A hA).to_subtype
      filter_upwards [hside] with x hx
      have h (S T : J) : ∀ᵐ y ∂μ, OppositeMiddleFibers W A S.val T.val →
          x ∈ S.val → y ∈ T.val → x ∈ X → y ∈ X → False := by
        by_cases hp : OppositeMiddleFibers W A S.val T.val ∧ x ∈ S.val ∧ x ∈ X
        · filter_upwards [hx S.val S.property T.val T.property hp.1 hp.2.1 hp.2.2] with y hy _ _ hyT _ hyX
          exact hy hyT hyX
        · exact Eventually.of_forall fun _ hr hs _ hh _ => hp ⟨hr,hs,hh⟩
      have hall := ae_all_iff.mpr (fun S : J => ae_all_iff.mpr (h S))
      filter_upwards [hall] with y hy S hS T hT
      exact hy ⟨S,hS⟩ ⟨T,hT⟩
    have hMiddle : ∀ᵐ p ∂μ.prod μ, p ∈ (X ∩ M) ×ˢ (X ∩ M) → W.toAEEqFun p = 0 := by
      have hPress : MeasurableSet {p : I × I | p ∈ (X ∩ M) ×ˢ (X ∩ M) → W.toAEEqFun p = 0} := by
        have hU := (hX.inter hM).prod (hX.inter hM)
        have hZero : MeasurableSet {p : I × I | W.toAEEqFun p = 0} := measurableSet_eq_fun W.toAEEqFun.measurable measurable_const
        convert hU.compl.union hZero using 1
        ext p
        simp [imp_iff_not_or,M]
      apply (Measure.ae_prod_iff_ae_ae hPress).2
      filter_upwards [hside',Measure.ae_ae_of_ae_prod hEdges,Measure.ae_ae_of_ae_prod W.ae_nonneg] with x hx he hn
      filter_upwards [hx,he,hn] with y hxy hed hnon hmem
      by_contra hh
      obtain ⟨S,hS,T,hT,hpair,hxS,hyT⟩ := hed ⟨hmem.1.2,hmem.2.2⟩ (lt_of_le_of_ne hnon (Ne.symm hh))
      exact hxy S hS T hT hpair hxS hyT hmem.1.1 hmem.2.1
    rw [EventuallyEq,ae_restrict_iff' (hX.prod hX)]
    filter_upwards [hZ,ae_prod_swap hZ,W.toSymmKernel.symm_ae,hMiddle] with p hLeft hRight hSym hMid hp
    rcases hp.1.1 with hx | hx
    · rcases hp.2.1 with hy | hy
      · exact hMid ⟨⟨hp.1,hx⟩,⟨hp.2,hy⟩⟩
      · exact hSym.symm.trans (hRight ⟨hy,Or.inr hx⟩)
    · exact hLeft ⟨hx,hp.2.1.elim Or.inr Or.inl⟩

/-- The independent-set bound forces a typical anchor pivot to see enough
middle mass, with the low-class mass explicitly subtracted. -/
theorem ae_middle_neighbor_mass_lower (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hα : independenceRatio W = 2/5)
    (A : Set I) (hA : MeasurableSet A) (hm : μ.real A = 2/5) :
    ∀ᵐ v ∂μ.restrict A, 1/5 - μ.real (lowAnchor W A) ≤ anchorDegree W (middleAnchor W A) v := by
  filter_upwards [ae_exterior_independent_witness W ht A hA hm] with v hv
  obtain ⟨X,hX,_,hzero,hmass⟩ := hv
  have hQ : qSet W X = 0 := by
    unfold qSet
    rw [sq_cost W X hX,integral_congr_ae hzero]
    simp
  have h := independent_mass_le W X hX hQ
  rw [hα,hmass] at h
  linarith

end Erdos128StripCompactness
