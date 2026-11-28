import StripOneFifth

open MeasureTheory Filter Set
open scoped unitInterval BigOperators Sym2

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume

/-- Exterior vertices of zero exterior support degree. -/
def exteriorZero (W : GraphonI) (A : Set I) : Set I :=
  Aᶜ ∩ {x | anchorDegree W Aᶜ x = 0}

theorem measurable_exteriorZero (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (exteriorZero W A) :=
  hA.compl.inter (measurableSet_eq_fun (measurable_anchorDegree W Aᶜ) measurable_const)

private theorem exteriorZero_edges (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ exteriorZero W A → p.2 ∉ A → W.toAEEqFun p ≤ 0 := by
  let P : I × I → Prop := fun p => p.1 ∈ exteriorZero W A → p.2 ∉ A → W.toAEEqFun p ≤ 0
  have hP : MeasurableSet {p | P p} := by
    have h := ((measurable_exteriorZero W A hA).prod hA.compl).compl.union
      (measurableSet_le W.toAEEqFun.measurable (measurable_const (a := (0 : ℝ))))
    convert h using 1
    ext p
    simp [P, imp_iff_not_or, or_assoc]
  apply (Measure.ae_prod_iff_ae_ae hP).2
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ exteriorZero W A
    · have hz : μ (near W Aᶜ x) = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
        rw [← anchorDegree_near]
        exact hx.2
      have hn : ∀ᵐ y ∂μ, y ∉ near W Aᶜ x := by
        simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
      filter_upwards [hn] with y hy _ hyA
      exact le_of_not_gt fun hp => hy ⟨hyA,hp⟩
    · exact Eventually.of_forall fun _ h => (hx h).elim

/-- The exterior completion rectangles, with zero-exterior-degree
vertices removed on both sides. The indexing set is countable. -/
def completedRectangles (W : GraphonI) (A : Set I) : Set (I × I) :=
  {p | ∃ S ∈ pairedMiddleFibers W A, ∃ T ∈ pairedMiddleFibers W A,
    OppositeMiddleFibers W A S T ∧
    p.1 ∈ S \ exteriorZero W A ∧ p.2 ∈ T \ exteriorZero W A}

theorem measurable_completedRectangles (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (completedRectangles W A) := by
  classical
  let J := ↥(pairedMiddleFibers W A)
  letI : Countable J := (pairedMiddleFibers_countable W A hA).to_subtype
  let R := exteriorZero W A
  have hR := measurable_exteriorZero W A hA
  have he : completedRectangles W A =
      ⋃ S : J, ⋃ T : J, ⋃ _ : OppositeMiddleFibers W A S.val T.val,
        (S.val \ R) ×ˢ (T.val \ R) := by
    ext p
    simp only [completedRectangles, mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨S,hS,T,hT,hST,hx,hy⟩
      exact ⟨⟨S,hS⟩,⟨T,hT⟩,hST,hx,hy⟩
    · rintro ⟨S,T,hST,hx,hy⟩
      exact ⟨S.val,S.property,T.val,T.property,hST,hx,hy⟩
  rw [he]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ =>
    ((pairedMiddleFibers_measurable W A hA S.property).diff hR).prod
      ((pairedMiddleFibers_measurable W A hA T.property).diff hR)

private theorem rectangles_swap (W : GraphonI) (A : Set I) (p : I × I) :
    p.swap ∈ completedRectangles W A ↔ p ∈ completedRectangles W A := by
  constructor <;> rintro ⟨S,hS,T,hT,hST,hx,hy⟩ <;>
    exact ⟨T,hT,S,hS,oppositeMiddleFibers_symm W A S T hST,hy,hx⟩

theorem rectangles_endpoints (W : GraphonI) (A : Set I) {x y : I}
    (h : (x,y) ∈ completedRectangles W A) :
    (x ∉ A ∧ x ∉ exteriorZero W A) ∧ (y ∉ A ∧ y ∉ exteriorZero W A) := by
  obtain ⟨S,hS,T,hT,_,hx,hy⟩ := h
  exact ⟨⟨(pairedMiddleFibers_subset_middle W A hS hx.1).1,hx.2⟩,
    ⟨(pairedMiddleFibers_subset_middle W A hT hy.1).1,hy.2⟩⟩

/-- Use the original support on anchor/exterior rectangles except that all
zero-exterior-degree vertices are fully attached to the anchor. -/
def completionEdges (W : GraphonI) (A : Set I) : Set (I × I) :=
  completedRectangles W A ∪
    {p | (p.1 ∈ A ∧ p.2 ∉ A ∨ p.1 ∉ A ∧ p.2 ∈ A) ∧
      (p.1 ∈ exteriorZero W A ∨ p.2 ∈ exteriorZero W A ∨ 0 < W.toAEEqFun p)}

theorem measurable_completionEdges (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (completionEdges W A) := by
  have hR := measurable_exteriorZero W A hA
  exact (measurable_completedRectangles W A hA).union
    (((hA.prod hA.compl).union ((hA.compl.prod hA))).inter
      ((hR.preimage measurable_fst).union ((hR.preimage measurable_snd).union
        (measurableSet_lt measurable_const W.toAEEqFun.measurable))))

private theorem completionEdges_swap (W : GraphonI) (A : Set I) :
    ∀ᵐ p ∂μ.prod μ, p.swap ∈ completionEdges W A ↔ p ∈ completionEdges W A := by
  filter_upwards [W.toSymmKernel.symm_ae] with p hp
  change (p.swap ∈ completedRectangles W A ∨
    ((p.2 ∈ A ∧ p.1 ∉ A ∨ p.2 ∉ A ∧ p.1 ∈ A) ∧
      (p.2 ∈ exteriorZero W A ∨ p.1 ∈ exteriorZero W A ∨ 0 < W.toAEEqFun p.swap))) ↔
    (p ∈ completedRectangles W A ∨
    ((p.1 ∈ A ∧ p.2 ∉ A ∨ p.1 ∉ A ∧ p.2 ∈ A) ∧
      (p.1 ∈ exteriorZero W A ∨ p.2 ∈ exteriorZero W A ∨ 0 < W.toAEEqFun p)))
  rw [rectangles_swap, hp]
  tauto

/-- The completed measurable binary graphon. -/
def exteriorCompletion (W : GraphonI) (A : Set I) (hA : MeasurableSet A) : GraphonI where
  toSymmKernel := {
    toAEEqFun := AEEqFun.mk ((completionEdges W A).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator (measurable_completionEdges W A hA)).aestronglyMeasurable
    symm' := by
      have h := AEEqFun.coeFn_mk (μ := μ.prod μ)
        ((completionEdges W A).indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator (measurable_completionEdges W A hA)).aestronglyMeasurable
      filter_upwards [h, ae_prod_swap h, completionEdges_swap W A] with p hp hps hs
      rw [hps,hp]
      by_cases hmem : p ∈ completionEdges W A <;> simp [hmem, hs] }
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (μ := μ.prod μ)
      ((completionEdges W A).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator (measurable_completionEdges W A hA)).aestronglyMeasurable] with p hp
    rw [hp]
    by_cases hmem : p ∈ completionEdges W A <;> simp [hmem]

theorem exteriorCompletion_ae (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    (exteriorCompletion W A hA).toAEEqFun =ᵐ[μ.prod μ]
      (completionEdges W A).indicator (fun _ => (1 : ℝ)) :=
  AEEqFun.coeFn_mk _ _

theorem exteriorCompletion_binary (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    ∀ᵐ p ∂μ.prod μ, (exteriorCompletion W A hA).toAEEqFun p = 0 ∨
      (exteriorCompletion W A hA).toAEEqFun p = 1 := by
  filter_upwards [exteriorCompletion_ae W A hA] with p hp
  rw [hp]
  by_cases h : p ∈ completionEdges W A <;> simp [h]

private theorem completion_no_anchor_edges (W : GraphonI) (A : Set I) {x y : I}
    (hx : x ∈ A) (hy : y ∈ A) : (x,y) ∉ completionEdges W A := by
  rintro (h | h)
  · exact (rectangles_endpoints W A h).1.1 hx
  · exact h.1.elim (fun h => h.2 hy) (fun h => h.1 hx)

theorem exteriorCompletion_anchor_independent (W : GraphonI) (A : Set I)
    (hA : MeasurableSet A) :
    (exteriorCompletion W A hA).toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0 := by
  filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A hA),
    ae_restrict_mem (hA.prod hA)] with p hp hmem
  rw [hp, indicator_of_notMem (completion_no_anchor_edges W A hmem.1 hmem.2)]
  rfl


theorem ae_exterior_edges_completed (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hL : μ (lowAnchor W A) = 0) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∉ A → p.2 ∉ A →
      0 < W.toAEEqFun p → p ∈ completedRectangles W A := by
  have hlow : ∀ᵐ x ∂μ, x ∉ lowAnchor W A := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hL
  obtain ⟨hC,hM,hZ,_⟩ := exterior_profile_constraints W ht A hA hmA
  change MeasurableSet (highAnchor W A) at hC
  change MeasurableSet (middleAnchor W A) at hM
  change W.toAEEqFun =ᵐ[(μ.prod μ).restrict
    (highAnchor W A ×ˢ (highAnchor W A ∪ middleAnchor W A))] 0 at hZ
  rw [EventuallyEq, ae_restrict_iff' (hC.prod (hC.union hM))] at hZ
  have hmid := middle_edges_in_paired_fibers W ht A hA hmA
  rw [ae_restrict_iff' (hM.prod hM)] at hmid
  have hnoZero := exteriorZero_edges W A hA
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hlow,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hlow, hZ, ae_prod_swap hZ, hmid,
    hnoZero, ae_prod_swap hnoZero, W.toSymmKernel.symm_ae] with p hlx hly hx hy hm hzx hzy hs ha hb he
  have hmem (x : I) (hx : x ∉ A) (hl : x ∉ lowAnchor W A) :
      x ∈ middleAnchor W A ∨ x ∈ highAnchor W A := by
    rw [← mem_union, middle_high_eq_exterior_sdiff_low]
    exact ⟨hx,hl⟩
  have hcross (x : I) (hx : x ∈ middleAnchor W A ∨ x ∈ highAnchor W A) :
      x ∈ highAnchor W A ∪ middleAnchor W A := Or.symm hx
  have hm₁ : p.1 ∈ middleAnchor W A := by
    rcases hmem p.1 ha hlx with ha' | ha'
    · exact ha'
    · exact (he.ne' (hx ⟨ha',hcross _ (hmem _ hb hly)⟩)).elim
  have hm₂ : p.2 ∈ middleAnchor W A := by
    rcases hmem p.2 hb hly with hb' | hb'
    · exact hb'
    · exact (he.ne' (hs.symm.trans (hy ⟨hb',Or.inr hm₁⟩))).elim
  obtain ⟨S,hS,T,hT,hST,hxS,hyT⟩ := hm ⟨hm₁,hm₂⟩ he
  exact ⟨S,hS,T,hT,hST,⟨hxS,fun hz => he.not_ge (hzx hz hb)⟩,
    ⟨hyT,fun hz => he.not_ge (hs ▸ hzy hz ha)⟩⟩

theorem ae_le_exteriorCompletion (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0)
    (hL : μ (lowAnchor W A) = 0) :
    ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ (exteriorCompletion W A hA).toAEEqFun p := by
  rw [EventuallyEq, ae_restrict_iff' (hA.prod hA)] at hza
  filter_upwards [exteriorCompletion_ae W A hA, W.ae_mem_Icc, hza,
    ae_exterior_edges_completed W ht A hA hmA hL] with p hp hb hz he
  rw [hp]
  by_cases h : p ∈ completionEdges W A
  · simpa only [indicator_of_mem h] using hb.2
  · rw [indicator_of_notMem h]
    by_contra! hpos
    apply h
    by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ A
    · exact (hpos.ne' (hz ⟨hx,hy⟩)).elim
    · exact Or.inr ⟨Or.inl ⟨hx,hy⟩,Or.inr (Or.inr hpos)⟩
    · exact Or.inr ⟨Or.inr ⟨hx,hy⟩,Or.inr (Or.inr hpos)⟩
    · exact Or.inl (he hx hy hpos)

private theorem partner_ne (W : GraphonI) (A : Set I) (hAz : μ A ≠ 0)
    {S T : Set I} (hS : S ∈ pairedMiddleFibers W A) (hST : OppositeMiddleFibers W A S T) :
    T ≠ S := by
  obtain ⟨f,rfl,rfl⟩ := hST
  have hd := fiber_complement_disjoint W A hAz f
  intro h
  rw [h,disjoint_self] at hd
  have hp := hS.1
  simp [hd] at hp

private theorem completedRectangles_triangle (W : GraphonI) (A : Set I)
    (hAz : μ A ≠ 0) {x y z : I}
    (hxy : (x,y) ∈ completedRectangles W A) (hxz : (x,z) ∈ completedRectangles W A)
    (hyz : (y,z) ∈ completedRectangles W A) : False := by
  let P := pairedMiddleFibers W A
  have hsame {S T : Set I} (hS : S ∈ P) (hT : T ∈ P) {x : I} (hx : x ∈ S) (hy : x ∈ T) : S = T := by
    by_contra hne
    exact (Set.disjoint_left.mp (pairedMiddleFibers_disjoint W A hS hT hne)) hx hy
  obtain ⟨S,hS,T,hT,hST,hx,hy⟩ := hxy
  obtain ⟨U,hU,V,hV,hUV,hx',hz⟩ := hxz
  have hu : U = S := hsame hU hS hx'.1 hx.1
  subst U
  obtain ⟨T',hT',huniq⟩ := pairedMiddleFibers_unique_partner W A hAz hS
  have hv : V = T := (huniq _ ⟨hV,partner_ne W A hAz hS hUV,hUV⟩).trans
    (huniq _ ⟨hT,partner_ne W A hAz hS hST,hST⟩).symm
  subst V
  obtain ⟨G,hG,H,hH,hGH,hy',hz'⟩ := hyz
  have hg : G = T := hsame hG hT hy'.1 hy.1
  have hh : H = T := hsame hH hT hz'.1 hz.1
  subst G
  subst H
  exact partner_ne W A hAz hT hGH rfl

theorem exterior_completion_edge (W : GraphonI) (A : Set I) {x y : I}
    (hx : x ∉ A) (hy : y ∉ A) (h : (x,y) ∈ completionEdges W A) :
    (x,y) ∈ completedRectangles W A :=
  h.elim id fun h => (h.1.elim (fun h => hx h.1) (fun h => hy h.2)).elim

private theorem paired_cross_edge_original (W : GraphonI) (A : Set I) {x y z : I}
    (h : (x,y) ∈ completedRectangles W A) (hz : z ∈ A)
    (hx : (x,z) ∈ completionEdges W A) (hy : (y,z) ∈ completionEdges W A) :
    0 < W.toAEEqFun (x,z) ∧ 0 < W.toAEEqFun (y,z) := by
  have hr (a : I) : a ∈ exteriorZero W A → a ∉ A := fun h => h.1
  obtain ⟨⟨_,hxr⟩,⟨_,hyr⟩⟩ := rectangles_endpoints W A h
  have cross {x : I} (hn : x ∉ exteriorZero W A) (h : (x,z) ∈ completionEdges W A) :
      0 < W.toAEEqFun (x,z) := by
    rcases h with hp | ha
    · exact ((rectangles_endpoints W A hp).2.1 hz).elim
    · exact (ha.2.resolve_left hn).resolve_left (fun hzr => hr z hzr hz)
  exact ⟨cross hxr hx,cross hyr hy⟩


/-- Completing an exterior pair cannot give it a common anchor neighbor.
The profiles are matched on a full-measure subset of each anchor section. -/
private theorem ae_no_anchor_triangle_last (W : GraphonI) (A : Set I)
    (hA : MeasurableSet A) :
    ∀ᵐ p ∂((μ.prod μ).prod μ), p.2 ∈ A → p.1 ∈ completedRectangles W A →
      ¬ ((p.1.1,p.2) ∈ completionEdges W A ∧ (p.1.2,p.2) ∈ completionEdges W A) := by
  let P : (I × I) × I → Prop := fun p => p.2 ∈ A → p.1 ∈ completedRectangles W A →
      ¬ ((p.1.1,p.2) ∈ completionEdges W A ∧ (p.1.2,p.2) ∈ completionEdges W A)
  have hP : MeasurableSet {p | P p} := by
    have hE := measurable_completionEdges W A hA
    have hm := (((measurable_completedRectangles W A hA).prod hA).inter
      ((hE.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
       (hE.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).compl
    convert hm using 1
    ext p
    simp only [P, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_prod, mem_preimage]
    tauto
  apply (Measure.ae_prod_iff_ae_ae hP).mpr
  exact Eventually.of_forall fun p => by
    by_cases hp : p ∈ completedRectangles W A
    · obtain ⟨S,_,T,_,⟨f,rfl,rfl⟩,hx,hy⟩ := hp
      have h₁ := ((mem_middleProfileFiber_iff W A f p.1).mp hx.1).2
      have h₂ := ((mem_middleProfileFiber_iff W A f.complement p.2).mp hy.1).2
      rw [EventuallyEq,ae_restrict_iff' hA] at h₁ h₂
      filter_upwards [h₁,h₂] with z h1 h2 hz hr ⟨hxz,hyz⟩
      have ⟨hxpos,hypos⟩ := paired_cross_edge_original W A hr hz hxz hyz
      have hx' := h1 hz
      have hy' := h2 hz
      change positiveIndicator W.toAEEqFun (p.1,z) = f.val z at hx'
      change positiveIndicator W.toAEEqFun (p.2,z) = 1 - f.val z at hy'
      simp only [positiveIndicator, ite_eq_left hxpos] at hx'
      simp only [positiveIndicator, ite_eq_left hypos] at hy'
      linarith only [hx',hy']
    · exact Eventually.of_forall fun _ _ h => (hp h).elim

private theorem ae_no_triangle_completion (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (hAz : μ A ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => μ),
      ¬ ((x 0,x 1) ∈ completionEdges W A ∧ (x 0,x 2) ∈ completionEdges W A ∧
        (x 1,x 2) ∈ completionEdges W A) := by
  let ν := Measure.pi (fun _ : Fin 3 => μ)
  obtain ⟨e,he,hmp⟩ := meas_preserving_three
  have hmp' := (measurePreserving_prodAssoc μ μ μ).symm
    (MeasurableEquiv.prodAssoc : (I × I) × I ≃ᵐ I × (I × I))
  have hlast : ∀ᵐ x ∂ν, x 2 ∈ A → (x 0,x 1) ∈ completedRectangles W A →
      ¬ ((x 0,x 2) ∈ completionEdges W A ∧ (x 1,x 2) ∈ completionEdges W A) := by
    have h := hmp.quasiMeasurePreserving.ae
      (hmp'.quasiMeasurePreserving.ae (ae_no_anchor_triangle_last W A hA))
    filter_upwards [h] with x hx
    rw [he x] at hx
    exact hx
  have hp (i : Fin 3) := (measurePreserving_piCongrLeft (fun _ : Fin 3 => μ) (Equiv.swap i 2)).quasiMeasurePreserving.ae hlast
  have ha : ∀ᵐ x ∂ν, x 0 ∈ A → (x 2,x 1) ∈ completedRectangles W A →
      ¬ ((x 2,x 0) ∈ completionEdges W A ∧ (x 1,x 0) ∈ completionEdges W A) := by
    filter_upwards [hp 0] with x hx
    change x ((Equiv.swap (0 : Fin 3) 2).symm 2) ∈ A → _ at hx
    simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.swap_apply_of_ne_of_ne
      (show (1 : Fin 3) ≠ 0 by decide) (show (1 : Fin 3) ≠ 2 by decide)] using hx
  have hb : ∀ᵐ x ∂ν, x 1 ∈ A → (x 0,x 2) ∈ completedRectangles W A →
      ¬ ((x 0,x 1) ∈ completionEdges W A ∧ (x 2,x 1) ∈ completionEdges W A) := by
    filter_upwards [hp 1] with x hx
    simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.swap_apply_of_ne_of_ne
      (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)] using hx
  have hs (i j : Fin 3) (hij : i ≠ j) :
      ∀ᵐ x ∂ν, (x j,x i) ∈ completionEdges W A ↔ (x i,x j) ∈ completionEdges W A :=
    Graphon.ae_pairMap_of_prod i j hij (completionEdges_swap W A)
  filter_upwards [ha,hb,hlast,hs 0 1 (by decide),hs 0 2 (by decide),hs 1 2 (by decide)]
    with x h0 h1 h2 h01 h02 h12 ⟨e01,e02,e12⟩
  by_cases a : x 0 ∈ A
  · by_cases b : x 1 ∈ A
    · exact completion_no_anchor_edges W A a b e01
    · by_cases c : x 2 ∈ A
      · exact completion_no_anchor_edges W A a c e02
      · exact h0 a (exterior_completion_edge W A c b (h12.mpr e12)) ⟨h02.mpr e02,h01.mpr e01⟩
  · by_cases b : x 1 ∈ A
    · by_cases c : x 2 ∈ A
      · exact completion_no_anchor_edges W A b c e12
      · exact h1 b (exterior_completion_edge W A a c e02) ⟨e01,h12.mpr e12⟩
    · by_cases c : x 2 ∈ A
      · exact h2 c (exterior_completion_edge W A a b e01) ⟨e02,e12⟩
      · exact completedRectangles_triangle W A hAz
          (exterior_completion_edge W A a b e01) (exterior_completion_edge W A a c e02)
          (exterior_completion_edge W A b c e12)

/-- No triangle survives exterior completion, including on newly filled rectangles. -/
theorem exteriorCompletion_triangle_free (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (hAz : μ A ≠ 0) :
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) (exteriorCompletion W A hA) = 0 := by
  let T : SimpleGraph (Fin 3) := ⊤
  let U := exteriorCompletion W A hA
  let ν := Measure.pi (fun _ : Fin 3 => μ)
  have hpair (e : Sym2 (Fin 3)) (he : e ∈ T.edgeFinset) : ∀ᵐ x ∂ν,
      U.toAEEqFun (x (Quot.out e).1,x (Quot.out e).2) =
        (completionEdges W A).indicator (fun _ => (1 : ℝ)) (x (Quot.out e).1,x (Quot.out e).2) :=
    Graphon.ae_pairMap_of_prod _ _ (Graphon.edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))
      (exteriorCompletion_ae W A hA)
  have hswap (i j : Fin 3) (hij : i ≠ j) :
      ∀ᵐ x ∂ν, (x j,x i) ∈ completionEdges W A ↔ (x i,x j) ∈ completionEdges W A :=
    Graphon.ae_pairMap_of_prod i j hij (completionEdges_swap W A)
  rw [Graphon.homDensity_eq_integral, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [ae_no_triangle_completion W A hA hAz, (eventually_all_finset T.edgeFinset).mpr hpair,
    hswap 0 1 (by decide),hswap 0 2 (by decide),hswap 1 2 (by decide)] with x hx hE h01 h02 h12
  change (∏ f ∈ T.edgeFinset, U.toAEEqFun (x (Quot.out f).1,x (Quot.out f).2)) = 0
  have hz (i j : Fin 3) (hne : i ≠ j) (hn : (x i,x j) ∉ completionEdges W A)
      (hn' : (x j,x i) ∉ completionEdges W A) :
      (∏ f ∈ T.edgeFinset, U.toAEEqFun (x (Quot.out f).1,x (Quot.out f).2)) = 0 := by
    let f : Sym2 (Fin 3) := s(i,j)
    have hmem : f ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hne
    apply Finset.prod_eq_zero hmem
    rw [hE f hmem]
    have hout : s((Quot.out f).1,(Quot.out f).2) = s(i,j) := Quot.out_eq f
    rcases Sym2.eq_iff.mp hout with h | h <;> rw [h.1,h.2]
    · exact indicator_of_notMem hn _
    · exact indicator_of_notMem hn' _
  by_cases h1 : (x 0,x 1) ∈ completionEdges W A
  · by_cases h2 : (x 0,x 2) ∈ completionEdges W A
    · have h3 : (x 1,x 2) ∉ completionEdges W A := fun h => hx ⟨h1,h2,h⟩
      exact hz 1 2 (by decide) h3 (fun he => h3 (h12.mp he))
    · exact hz 0 2 (by decide) h2 (fun he => h2 (h02.mp he))
  · exact hz 0 1 (by decide) h1 (fun he => h1 (h01.mp he))


private theorem independenceRatio_anti_of_ae_le {W U : GraphonI}
    (hWU : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ U.toAEEqFun p) :
    independenceRatio U ≤ independenceRatio W := by
  unfold independenceRatio
  refine csSup_le ⟨0,∅,MeasurableSet.empty,by simp [kernelEnergy],by simp⟩ ?_
  rintro _ ⟨S,hS,hzero,rfl⟩
  have hU := (graphon_indicator_energy_zero_iff U S hS).mp hzero
  have hW : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ S)] 0 := by
    filter_upwards [hU, ae_restrict_of_ae hWU, ae_restrict_of_ae W.ae_nonneg] with p h hp hn
    exact le_antisymm (hp.trans_eq h) hn
  exact independent_mass_le W S hS ((graphon_indicator_energy_zero_iff W S hS).mpr hW)

/-- The exterior completion is a binary triangle-free majorant of the input,
with the original independent anchor and both boundary equalities preserved. -/
theorem exteriorCompletion_boundary (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0) :
    let U := exteriorCompletion W A hA
    (∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ U.toAEEqFun p) ∧
    (∀ᵐ p ∂μ.prod μ, U.toAEEqFun p = 0 ∨ U.toAEEqFun p = 1) ∧
    U.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0 ∧
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
    independenceRatio U = 2/5 ∧ halfInf μ U.toAEEqFun = 1/50 := by
  let U := exteriorCompletion W A hA
  have hAz : μ A ≠ 0 := fun h => by
    have hmass := (measureReal_eq_zero_iff (measure_ne_top μ A)).2 h
    rw [hmA] at hmass
    norm_num at hmass
  have hQa : qSet W A = 0 := (graphon_indicator_energy_zero_iff W A hA).mpr hza
  have hL := lowAnchor_null_of_small W ht hbin hα hβ A hA hmA hQa
    (lowAnchor_not_large W ht hbin hα hβ A hA hmA hQa)
  have hlo := ae_le_exteriorCompletion W ht A hA hmA hza hL
  have ht' := exteriorCompletion_triangle_free W A hA hAz
  have hA' := exteriorCompletion_anchor_independent W A hA
  have hα' : independenceRatio U = 2/5 := by
    apply le_antisymm ((independenceRatio_anti_of_ae_le hlo).trans_eq hα)
    rw [← hmA]
    exact independent_mass_le U A hA ((graphon_indicator_energy_zero_iff U A hA).mpr hA')
  have hβ' : halfInf μ U.toAEEqFun = 1/50 :=
    le_antisymm (triangle_free_graphon_boundary_upper U ht' hα'.ge).1
      (hβ.symm.trans_le (graphon_halfInf_mono hlo))
  exact ⟨hlo,exteriorCompletion_binary W A hA,hA',ht',hα',hβ'⟩


private theorem positive_degree_near_ne_zero (W : GraphonI) (A : Set I) (x : I)
    (hx : x ∉ A) (hR : x ∉ exteriorZero W A) : μ (near W Aᶜ x) ≠ 0 := by
  intro hz
  apply hR
  refine ⟨hx,?_⟩
  change anchorDegree W Aᶜ x = 0
  rw [anchorDegree_near W Aᶜ x]
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).2 hz

theorem rectangle_partner_of_mem (W : GraphonI) (A : Set I) (hAz : μ A ≠ 0)
    {S T : Set I} (hS : S ∈ pairedMiddleFibers W A) (hT : T ∈ pairedMiddleFibers W A)
    (hST : OppositeMiddleFibers W A S T) {x y : I} (hx : x ∈ S)
    (hr : (x,y) ∈ completedRectangles W A) : y ∈ T \ exteriorZero W A := by
  obtain ⟨S',hS',T',hT',hST',hx',hy'⟩ := hr
  have hEq : S' = S := by
    by_contra hn
    exact Set.disjoint_left.mp (pairedMiddleFibers_disjoint W A hS' hS hn) hx'.1 hx
  subst S'
  obtain ⟨V,_,hV⟩ := pairedMiddleFibers_unique_partner W A hAz hS
  have hEq : T' = T := (hV T' ⟨hT',partner_ne W A hAz hS hST',hST'⟩).trans
    (hV T ⟨hT,partner_ne W A hAz hS hST,hST⟩).symm
  rwa [hEq] at hy'

/-- If one trimmed side is null then both are null. Consequently the countable
rectangle family may discard null pairs without losing a positive side. -/
theorem trimmed_pair_positive_iff (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hL : μ (lowAnchor W A) = 0)
    {S T : Set I} (hS : S ∈ pairedMiddleFibers W A) (hT : T ∈ pairedMiddleFibers W A)
    (hST : OppositeMiddleFibers W A S T) :
    0 < μ (S \ exteriorZero W A) ↔ 0 < μ (T \ exteriorZero W A) := by
  have hAz : μ A ≠ 0 := fun h => by
    have hmass := (measureReal_eq_zero_iff (measure_ne_top μ A)).2 h
    rw [hmA] at hmass
    norm_num at hmass
  have he := Measure.ae_ae_of_ae_prod (ae_exterior_edges_completed W ht A hA hmA hL)
  have forward {S T : Set I} (hS : S ∈ pairedMiddleFibers W A) (hT : T ∈ pairedMiddleFibers W A)
      (hST : OppositeMiddleFibers W A S T) (hs : 0 < μ (S \ exteriorZero W A)) :
      0 < μ (T \ exteriorZero W A) := by
    obtain ⟨x,hxS,hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs.ne' (ae_restrict_of_ae he)
    have hxA : x ∉ A := (pairedMiddleFibers_subset_middle W A hS hxS.1).1
    apply pos_iff_ne_zero.2
    intro hz
    apply positive_degree_near_ne_zero W A x hxA hxS.2
    have hsubset : near W Aᶜ x ≤ᵐ[μ] T \ exteriorZero W A := by
      filter_upwards [hx] with y hy hmem
      apply rectangle_partner_of_mem W A hAz hS hT hST hxS.1
      exact hy hxA hmem.1 hmem.2
    exact measure_mono_null_ae hsubset hz
  exact ⟨forward hS hT hST,forward hT hS (oppositeMiddleFibers_symm W A S T hST)⟩

/-- Up to a null set, every exterior point is either fully attached by the
completion or belongs to a positive-mass trimmed complementary pair. -/
theorem ae_exterior_completion_partition (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hL : μ (lowAnchor W A) = 0) :
    ∀ᵐ x ∂μ.restrict Aᶜ, x ∈ exteriorZero W A ∨
      ∃ S ∈ pairedMiddleFibers W A, ∃ T ∈ pairedMiddleFibers W A,
        OppositeMiddleFibers W A S T ∧ x ∈ S \ exteriorZero W A ∧
          0 < μ (S \ exteriorZero W A) ∧ 0 < μ (T \ exteriorZero W A) := by
  classical
  let J := ↥(pairedMiddleFibers W A)
  letI : Countable J := (pairedMiddleFibers_countable W A hA).to_subtype
  have hgood (S : J) : ∀ᵐ x ∂μ, x ∈ S.val \ exteriorZero W A →
      0 < μ (S.val \ exteriorZero W A) := by
    by_cases h : 0 < μ (S.val \ exteriorZero W A)
    · exact Eventually.of_forall fun _ _ => h
    · have hnull : μ (S.val \ exteriorZero W A) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
      have hnot : ∀ᵐ x ∂μ, x ∉ S.val \ exteriorZero W A := by
        simpa only [ae_iff,not_not,ofPred_mem_eq] using hnull
      exact hnot.mono fun _ hx hm => (hx hm).elim
  have hall := ae_all_iff.mpr hgood
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hA.compl,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (ae_exterior_edges_completed W ht A hA hmA hL))]
    with x hpos hx he
  by_cases hr : x ∈ exteriorZero W A
  · exact Or.inl hr
  right
  have hy := Measure.exists_mem_of_measure_ne_zero_of_ae (positive_degree_near_ne_zero W A x hx hr)
    (ae_restrict_of_ae he)
  obtain ⟨y,hy,hxy⟩ := hy
  obtain ⟨S,hS,T,hT,hST,hxS,_⟩ := hxy hx hy.1 hy.2
  have hs := hpos ⟨S,hS⟩ hxS
  exact ⟨S,hS,T,hT,hST,hxS,hs,(trimmed_pair_positive_iff W ht A hA hmA hL hS hT hST).mp hs⟩


theorem exteriorCompletion_full_rectangles (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    (exteriorCompletion W A hA).toAEEqFun =ᵐ[(μ.prod μ).restrict (completedRectangles W A)] 1 := by
  filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A hA),
    ae_restrict_mem (measurable_completedRectangles W A hA)] with p hp hr
  rw [hp, indicator_of_mem (show p ∈ completionEdges W A from Or.inl hr)]
  rfl

theorem exteriorCompletion_full_attachment (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    (exteriorCompletion W A hA).toAEEqFun =ᵐ[(μ.prod μ).restrict (exteriorZero W A ×ˢ A)] 1 := by
  filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A hA),
    ae_restrict_mem ((measurable_exteriorZero W A hA).prod hA)] with p hp hr
  have he : p ∈ completionEdges W A :=
    Or.inr ⟨Or.inr ⟨hr.1.1,hr.2⟩,Or.inl hr.1⟩
  rw [hp, indicator_of_mem he]
  rfl

/-- Anchor profiles of positive-exterior-degree vertices are preserved a.e. -/
theorem exteriorCompletion_anchor_profile (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1) :
    (exteriorCompletion W A hA).toAEEqFun =ᵐ[(μ.prod μ).restrict
      ((Aᶜ \ exteriorZero W A) ×ˢ A)] W.toAEEqFun := by
  filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A hA), ae_restrict_of_ae hbin,
    ae_restrict_mem ((hA.compl.diff (measurable_exteriorZero W A hA)).prod hA)] with p hp hb hm
  have he : p ∈ completionEdges W A ↔ 0 < W.toAEEqFun p := by
    constructor
    · rintro (h | h)
      · exact ((rectangles_endpoints W A h).2.1 hm.2).elim
      · exact (h.2.resolve_left hm.1.2).resolve_left (fun hz => hz.1 hm.2)
    · exact fun h => Or.inr ⟨Or.inr ⟨hm.1.1,hm.2⟩,Or.inr (Or.inr h)⟩
  rw [hp]
  rcases hb with hb | hb
  · rw [indicator_of_notMem (fun h => (he.mp h).ne' hb),hb]
  · rw [indicator_of_mem (he.mpr (hb ▸ zero_lt_one)),hb]

end Erdos128StripCompactness
