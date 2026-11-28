import StripSmallPivot

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

private abbrev μ : Measure I := volume

/-- Middle degree means exactly half the anchor mass, in the two-fifths setting. -/
def middleAnchor (W : GraphonI) (A : Set I) : Set I :=
  Aᶜ ∩ {x | anchorDegree W A x = 1/5}

/-- A measurable binary row on the unit interval, before restricting to the anchor. -/
@[ext]
structure BinaryAnchorRow where
  val : I → ℝ
  measurable_val : Measurable val
  binary_val : ∀ z, val z = 0 ∨ val z = 1

def BinaryAnchorRow.complement (f : BinaryAnchorRow) : BinaryAnchorRow where
  val z := 1 - f.val z
  measurable_val := measurable_const.sub f.measurable_val
  binary_val z := by rcases f.binary_val z with h | h <;> simp [h]

private theorem BinaryAnchorRow.complement_complement (f : BinaryAnchorRow) :
    f.complement.complement = f := by
  apply BinaryAnchorRow.ext
  funext z
  dsimp [BinaryAnchorRow.complement]
  ring

/-- The binary positivity row, defined everywhere using the measurable representative. -/
def supportAnchorRow (W : GraphonI) (x : I) : BinaryAnchorRow where
  val z := positiveIndicator W.toAEEqFun (x,z)
  measurable_val := (measurable_positiveIndicator W.toAEEqFun.measurable).comp
    (measurable_const.prodMk measurable_id)
  binary_val z := by unfold positiveIndicator; split_ifs <;> simp

/-- Fiber of zero integrated absolute mismatch on the anchor. -/
def middleProfileFiber (W : GraphonI) (A : Set I) (f : BinaryAnchorRow) : Set I :=
  middleAnchor W A ∩ {x | (∫ z in A, |(supportAnchorRow W x).val z - f.val z| ∂μ) = 0}

theorem measurable_middleProfileFiber (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (f : BinaryAnchorRow) : MeasurableSet (middleProfileFiber W A f) := by
  have hF : Measurable (fun p : I × I => |positiveIndicator W.toAEEqFun p - f.val p.2|) :=
    by simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      ((measurable_positiveIndicator W.toAEEqFun.measurable).sub
        (f.measurable_val.comp measurable_snd)).norm
  have hI := hF.stronglyMeasurable.integral_prod_right' (ν := μ.restrict A)
  exact (hA.compl.inter (measurableSet_eq_fun (measurable_anchorDegree W A) measurable_const)).inter
    (measurableSet_eq_fun hI.measurable measurable_const)

theorem mem_middleProfileFiber_iff (W : GraphonI) (A : Set I) (f : BinaryAnchorRow) (x : I) :
    x ∈ middleProfileFiber W A f ↔
      x ∈ middleAnchor W A ∧ (supportAnchorRow W x).val =ᵐ[μ.restrict A] f.val := by
  let g (z : I) := |(supportAnchorRow W x).val z - f.val z|
  have hg : Integrable g (μ.restrict A) := by
    have hm : Measurable g := by
      simpa only [g, Real.norm_eq_abs, Pi.sub_apply] using ((supportAnchorRow W x).measurable_val.sub f.measurable_val).norm
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      change ‖g z‖ ≤ 1
      rcases (supportAnchorRow W x).binary_val z with h | h <;>
        rcases f.binary_val z with hf | hf <;> norm_num [g,h,hf]
  have he := integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg
    ((supportAnchorRow W x).val z - f.val z)) hg
  change (_ ∧ (∫ z, g z ∂μ.restrict A) = 0) ↔ _
  rw [he]
  apply and_congr_right'
  apply Filter.eventually_congr
  exact Eventually.of_forall fun z => by simp [g, sub_eq_zero]

private theorem fiber_eq_of_rows_ae (W : GraphonI) (A : Set I) {f g : BinaryAnchorRow}
    (h : f.val =ᵐ[μ.restrict A] g.val) :
    middleProfileFiber W A f = middleProfileFiber W A g := by
  ext x
  rw [mem_middleProfileFiber_iff, mem_middleProfileFiber_iff]
  exact and_congr_right' ⟨fun hf => hf.trans h, fun hg => hg.trans h.symm⟩

private theorem rows_ae_of_mem_both (W : GraphonI) (A : Set I) {f g : BinaryAnchorRow}
    {x : I} (hf : x ∈ middleProfileFiber W A f) (hg : x ∈ middleProfileFiber W A g) :
    f.val =ᵐ[μ.restrict A] g.val :=
  ((mem_middleProfileFiber_iff W A f x).mp hf).2.symm.trans
    ((mem_middleProfileFiber_iff W A g x).mp hg).2

private theorem fiber_disjoint_or_eq (W : GraphonI) (A : Set I) (f g : BinaryAnchorRow) :
    Disjoint (middleProfileFiber W A f) (middleProfileFiber W A g) ∨
      middleProfileFiber W A f = middleProfileFiber W A g := by
  by_cases hd : Disjoint (middleProfileFiber W A f) (middleProfileFiber W A g)
  · exact Or.inl hd
  · rw [Set.disjoint_left] at hd
    push Not at hd
    obtain ⟨x,hx,hy⟩ := hd
    exact Or.inr (fiber_eq_of_rows_ae W A (rows_ae_of_mem_both W A hx hy))

/-- The positive middle fibers form a countable family. The countable
measurable union supplied by Mathlib covers each fiber modulo null sets. -/
theorem countable_positive_middle_fibers (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    {S : Set I | (∃ f, S = middleProfileFiber W A f) ∧ 0 < μ S}.Countable := by
  let C : Set (Set I) := Set.range (middleProfileFiber W A)
  obtain ⟨D,hDC,hD,hcover⟩ := μ.exists_ae_subset_biUnion_countable (C := C) (by
    rintro _ ⟨f,rfl⟩
    exact measurable_middleProfileFiber W A hA f)
  apply hD.mono
  rintro _ ⟨⟨f,rfl⟩,hpos⟩
  by_contra hout
  have hdis (S : Set I) (hS : S ∈ D) : Disjoint (middleProfileFiber W A f) S := by
    obtain ⟨g,rfl⟩ := hDC hS
    rcases fiber_disjoint_or_eq W A f g with h | h
    · exact h
    · exact (hout (h ▸ hS)).elim
  have hae := hcover _ (Set.mem_range_self f)
  have hn : ∀ᵐ x ∂μ, x ∉ middleProfileFiber W A f := by
    filter_upwards [hae] with x hx
    intro hmem
    have hs : x ∈ ⋃₀ D := hx hmem
    obtain ⟨S,hS,hxS⟩ := Set.mem_sUnion.mp hs
    exact (Set.disjoint_left.mp (hdis S hS)) hmem hxS
  exact (ne_of_gt hpos) (by simpa only [ae_iff,not_not, Set.ofPred_mem_eq] using hn)

/-- In a binary graphon the profile degree agrees with the ordinary
degree integral, so both definitions give the same middle class a.e. -/
theorem middleAnchor_eq_ae_ordinary_degree (W : GraphonI) (A : Set I)
    (hb : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1) :
    middleAnchor W A =ᵐ[μ]
      (Aᶜ ∩ {x | (∫ y in A, W.toAEEqFun (x,y) ∂μ) = 1/5}) := by
  have he : ∀ᵐ p ∂(μ.prod μ), positiveIndicator W.toAEEqFun p = W.toAEEqFun p := by
    filter_upwards [hb] with p hp
    rcases hp with hp | hp <;> norm_num [positiveIndicator,hp]
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  have hd : anchorDegree W A x = ∫ y in A, W.toAEEqFun (x,y) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae hx)
  apply propext
  simp only [middleAnchor,Set.mem_inter_iff,Set.mem_setOf_eq, hd]

/-- Two fibers represented by a row and its complement on the anchor. -/
def OppositeMiddleFibers (W : GraphonI) (A S T : Set I) : Prop :=
  ∃ f : BinaryAnchorRow, S = middleProfileFiber W A f ∧ T = middleProfileFiber W A f.complement

theorem oppositeMiddleFibers_symm (W : GraphonI) (A S T : Set I)
    (h : OppositeMiddleFibers W A S T) : OppositeMiddleFibers W A T S := by
  obtain ⟨f,hS,hT⟩ := h
  exact ⟨f.complement,hT, by rw [BinaryAnchorRow.complement_complement]; exact hS⟩

/-- Keep exactly the fibers for which both sides have positive measure. -/
def pairedMiddleFibers (W : GraphonI) (A : Set I) : Set (Set I) :=
  {S | 0 < μ S ∧ ∃ T, 0 < μ T ∧ OppositeMiddleFibers W A S T}

theorem pairedMiddleFibers_countable (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    (pairedMiddleFibers W A).Countable := by
  apply (countable_positive_middle_fibers W A hA).mono
  rintro S ⟨hS,T,hT,f,hf,_⟩
  exact ⟨⟨f,hf⟩,hS⟩

theorem pairedMiddleFibers_measurable (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    {S : Set I} (hS : S ∈ pairedMiddleFibers W A) : MeasurableSet S := by
  obtain ⟨_,_,_,f,rfl,_⟩ := hS
  exact measurable_middleProfileFiber W A hA f

theorem pairedMiddleFibers_subset_middle (W : GraphonI) (A : Set I)
    {S : Set I} (hS : S ∈ pairedMiddleFibers W A) : S ⊆ middleAnchor W A := by
  obtain ⟨_,_,_,f,rfl,_⟩ := hS
  exact inter_subset_left

theorem pairedMiddleFibers_disjoint (W : GraphonI) (A : Set I) :
    (pairedMiddleFibers W A).PairwiseDisjoint id := by
  intro S hS T hT hne
  obtain ⟨_,_,_,f,rfl,_⟩ := hS
  obtain ⟨_,_,_,g,rfl,_⟩ := hT
  exact (fiber_disjoint_or_eq W A f g).resolve_right hne

private theorem complement_ae (A : Set I) {f g : BinaryAnchorRow}
    (h : f.val =ᵐ[μ.restrict A] g.val) :
    f.complement.val =ᵐ[μ.restrict A] g.complement.val := by
  filter_upwards [h] with z hz
  change 1-f.val z = 1-g.val z
  rw [hz]

theorem fiber_complement_disjoint (W : GraphonI) (A : Set I)
    (hAz : μ A ≠ 0) (f : BinaryAnchorRow) :
    Disjoint (middleProfileFiber W A f) (middleProfileFiber W A f.complement) := by
  apply Set.disjoint_left.mpr
  intro x hf hg
  have ha := rows_ae_of_mem_both W A hf hg
  have hFalse : ∀ᵐ _ ∂μ.restrict A, False := by
    filter_upwards [ha] with z hz
    change f.val z = 1-f.val z at hz
    rcases f.binary_val z with h | h <;> rw [h] at hz <;> norm_num at hz
  rw [ae_iff] at hFalse
  apply hAz
  simpa using hFalse

/-- Each retained fiber has a unique, distinct retained partner. -/
theorem pairedMiddleFibers_unique_partner (W : GraphonI) (A : Set I) (hAz : μ A ≠ 0)
    {S : Set I} (hS : S ∈ pairedMiddleFibers W A) :
    ∃! T, T ∈ pairedMiddleFibers W A ∧ T ≠ S ∧ OppositeMiddleFibers W A S T := by
  obtain ⟨hSp,T,hTp,hST⟩ := hS
  have hTS := oppositeMiddleFibers_symm W A S T hST
  have hn : T ≠ S := by
    obtain ⟨f,hf,hg⟩ := hST
    have hd := fiber_complement_disjoint W A hAz f
    rw [← hf,← hg] at hd
    intro h
    rw [h,disjoint_self] at hd
    simp [hd] at hSp
  refine ⟨T,⟨⟨hTp,S,hSp,hTS⟩,hn,hST⟩,?_⟩
  intro U hU
  obtain ⟨f,hSf,hTf⟩ := hST
  obtain ⟨g,hSg,hUg⟩ := hU.2.2
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hSp.ne'
  have hfg : f.val =ᵐ[μ.restrict A] g.val :=
    rows_ae_of_mem_both W A (hSf ▸ hx) (hSg ▸ hx)
  rw [hUg,hTf]
  exact fiber_eq_of_rows_ae W A (complement_ae A hfg.symm)

private def positiveMiddleFibers (W : GraphonI) (A : Set I) : Set (Set I) :=
  {S | (∃ f, S = middleProfileFiber W A f) ∧ 0 < μ S}

private theorem ae_fiber_subset_positive_union (W : GraphonI) (A : Set I)
    (f : BinaryAnchorRow) :
    ∀ᵐ y ∂μ, y ∈ middleProfileFiber W A f → y ∈ ⋃₀ positiveMiddleFibers W A := by
  by_cases hp : 0 < μ (middleProfileFiber W A f)
  · exact Eventually.of_forall fun y hy =>
      mem_sUnion.mpr ⟨_,⟨⟨f,rfl⟩,hp⟩,hy⟩
  · have hz : μ (middleProfileFiber W A f) = 0 := le_antisymm (le_of_not_gt hp) zero_le
    have h : ∀ᵐ y ∂μ, y ∉ middleProfileFiber W A f := by
      simpa only [ae_iff,not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [h] with y hy hf
    exact (hy hf).elim

private theorem own_fiber_positive (W : GraphonI) (A : Set I) {x : I}
    (hx : x ∈ ⋃₀ positiveMiddleFibers W A) :
    0 < μ (middleProfileFiber W A (supportAnchorRow W x)) := by
  obtain ⟨S,⟨⟨f,rfl⟩,hpos⟩,hx⟩ := mem_sUnion.mp hx
  have he := ((mem_middleProfileFiber_iff W A f x).mp hx).2
  rwa [fiber_eq_of_rows_ae W A he]

/-- Almost every positive edge of the middle class joins one of the
retained complementary pairs. In particular, neither endpoint's fiber is null. -/
theorem middle_edges_in_paired_fibers (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : μ.real A = 2/5) :
    ∀ᵐ p ∂(μ.prod μ).restrict (middleAnchor W A ×ˢ middleAnchor W A),
      0 < W.toAEEqFun p →
        ∃ S ∈ pairedMiddleFibers W A, ∃ T ∈ pairedMiddleFibers W A,
          OppositeMiddleFibers W A S T ∧ p.1 ∈ S ∧ p.2 ∈ T := by
  let M := middleAnchor W A
  let ν := μ.restrict M
  let P := ⋃₀ positiveMiddleFibers W A
  obtain ⟨_,hM,_,hEdge⟩ := exterior_profile_constraints W ht A hA hma
  change MeasurableSet M at hM
  have hp : MeasurableSet P := MeasurableSet.sUnion (countable_positive_middle_fibers W A hA) (by
    rintro _ ⟨⟨f,rfl⟩,_⟩
    exact measurable_middleProfileFiber W A hA f)
  have hcomp : ∀ᵐ p ∂ν.prod ν, 0 < W.toAEEqFun p → ∀ᵐ z ∂μ.restrict A,
      (supportAnchorRow W p.1).val z + (supportAnchorRow W p.2).val z = 1 := by
    rw [show ν.prod ν = (μ.prod μ).restrict (M ×ˢ M) from Measure.prod_restrict M M]
    exact hEdge
  have hcomp_mem (x y : I) (hy : y ∈ M) (h : ∀ᵐ z ∂μ.restrict A,
      (supportAnchorRow W x).val z + (supportAnchorRow W y).val z = 1) :
      y ∈ middleProfileFiber W A (supportAnchorRow W x).complement := by
    refine (mem_middleProfileFiber_iff _ _ _ _).2 ⟨hy,?_⟩
    filter_upwards [h] with z hz
    change (supportAnchorRow W y).val z = 1-(supportAnchorRow W x).val z
    linarith only [hz]
  have hright : ∀ᵐ p ∂ν.prod ν, 0 < W.toAEEqFun p → p.2 ∈ P := by
    have hMeas : MeasurableSet {p : I × I | 0 < W.toAEEqFun p → p.2 ∈ P} := by
      have he : MeasurableSet {p : I × I | 0 < W.toAEEqFun p} :=
        measurableSet_lt measurable_const W.toAEEqFun.measurable
      convert he.compl.union (hp.preimage measurable_snd) using 1
      ext p
      simp [imp_iff_not_or]
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    filter_upwards [Measure.ae_ae_of_ae_prod hcomp] with x hx
    filter_upwards [hx, ae_restrict_mem hM,
      ae_restrict_of_ae (ae_fiber_subset_positive_union W A (supportAnchorRow W x).complement)]
      with y hxy hy hc hedge
    exact hc (hcomp_mem x y hy (hxy hedge))
  have hsymm : ∀ᵐ p ∂ν.prod ν, W.toAEEqFun p.swap = W.toAEEqFun p := by
    rw [show ν.prod ν = (μ.prod μ).restrict (M ×ˢ M) from Measure.prod_restrict M M]
    exact ae_restrict_of_ae W.toSymmKernel.symm_ae
  rw [← Measure.prod_restrict]
  filter_upwards [hcomp, hright, ae_prod_swap hright, hsymm,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hM : ∀ᵐ y ∂ν, y ∈ M)]
    with p hc hr hl hs hy hedge
  let f := supportAnchorRow W p.1
  let g := supportAnchorRow W p.2
  let S := middleProfileFiber W A f
  let T := middleProfileFiber W A f.complement
  have hxp : p.1 ∈ P := hl (by rw [hs]; exact hedge)
  have hSp : 0 < μ S := own_fiber_positive W A hxp
  have hyT : p.2 ∈ T := hcomp_mem p.1 p.2 hy (hc hedge)
  have hgT : middleProfileFiber W A g = T :=
    fiber_eq_of_rows_ae W A ((mem_middleProfileFiber_iff _ _ _ _).mp hyT).2
  have hTp : 0 < μ T := hgT ▸ own_fiber_positive W A (hr hedge)
  have hST : OppositeMiddleFibers W A S T := ⟨f,rfl,rfl⟩
  have hxM : p.1 ∈ M := by
    obtain ⟨_,⟨⟨j,rfl⟩,_⟩,hx⟩ := mem_sUnion.mp hxp
    exact hx.1
  exact ⟨S,⟨hSp,T,hTp,hST⟩,T,⟨hTp,S,hSp,oppositeMiddleFibers_symm W A S T hST⟩,
    hST,(mem_middleProfileFiber_iff _ _ _ _).2 ⟨hxM, EventuallyEq.rfl⟩,hyT⟩

/-- The unused part of the middle class after dropping all null or
unpaired fibers. -/
def middleProfileResidual (W : GraphonI) (A : Set I) : Set I :=
  middleAnchor W A \ ⋃₀ pairedMiddleFibers W A

theorem measurable_middleProfileResidual (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    MeasurableSet (middleProfileResidual W A) :=
  (hA.compl.inter (measurableSet_eq_fun (measurable_anchorDegree W A) measurable_const)).diff
    (MeasurableSet.sUnion (pairedMiddleFibers_countable W A hA)
      (fun _ hS => pairedMiddleFibers_measurable W A hA hS))

/-- The residual has zero edge kernel against the entire middle class.
This does not use the later one-fifth degree floor. -/
theorem middleProfileResidual_zero (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : μ.real A = 2/5) :
    W.toAEEqFun =ᵐ[(μ.prod μ).restrict (middleProfileResidual W A ×ˢ middleAnchor W A)] 0 := by
  let R := middleProfileResidual W A
  let M := middleAnchor W A
  obtain ⟨_,hM,_,_⟩ := exterior_profile_constraints W ht A hA hma
  change MeasurableSet M at hM
  have hR : MeasurableSet R := measurable_middleProfileResidual W A hA
  have he := middle_edges_in_paired_fibers W ht A hA hma
  rw [ae_restrict_iff' (hM.prod hM)] at he
  rw [EventuallyEq, ae_restrict_iff' (hR.prod hM)]
  filter_upwards [he,W.ae_nonneg] with p hp hn hmem
  by_contra ho
  obtain ⟨S,hS,_,_,_,hx,_⟩ := hp ⟨hmem.1.1,hmem.2⟩ (lt_of_le_of_ne hn (Ne.symm ho))
  exact hmem.1.2 (mem_sUnion.mpr ⟨S,hS,hx⟩)

private theorem zero_rectangle_degrees (W : GraphonI) (R T : Set I)
    (he : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (R ×ˢ T)] 0) :
    ∀ᵐ x ∂μ.restrict R,
      (∫ y in T, W.toAEEqFun (x,y) ∂μ) = 0 ∧ anchorDegree W T x = 0 := by
  rw [← Measure.prod_restrict] at he
  filter_upwards [Measure.ae_ae_eq_curry_of_prod he] with x hx
  change (fun y => W.toAEEqFun (x,y)) =ᵐ[μ.restrict T] 0 at hx
  constructor
  · rw [integral_congr_ae hx]; simp
  · unfold anchorDegree
    have hz : (fun y => positiveIndicator W.toAEEqFun (x,y)) =ᵐ[μ.restrict T] 0 := by
      filter_upwards [hx] with y hy
      change W.toAEEqFun (x,y) = 0 at hy
      simp [positiveIndicator,hy]
    rw [integral_congr_ae hz]; simp

/-- A residual vertex has zero degree into the middle class. -/
theorem middleProfileResidual_degree_zero (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : μ.real A = 2/5) :
    ∀ᵐ x ∂μ.restrict (middleProfileResidual W A),
      (∫ y in middleAnchor W A, W.toAEEqFun (x,y) ∂μ) = 0 ∧
      anchorDegree W (middleAnchor W A) x = 0 :=
  zero_rectangle_degrees W _ _ (middleProfileResidual_zero W ht A hA hma)

/-- Residual middle vertices also have no edges to the high class.
The possible low-degree class is outside this assertion. -/
theorem middleProfileResidual_zero_middle_high (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : μ.real A = 2/5) :
    W.toAEEqFun =ᵐ[(μ.prod μ).restrict (middleProfileResidual W A ×ˢ
      (Aᶜ ∩ {x | 1/5 ≤ anchorDegree W A x}))] 0 := by
  let R := middleProfileResidual W A
  let M := middleAnchor W A
  let C := Aᶜ ∩ {x | 1/5 < anchorDegree W A x}
  have hR : MeasurableSet R := measurable_middleProfileResidual W A hA
  obtain ⟨hC,hM,hZ,_⟩ := exterior_profile_constraints W ht A hA hma
  change MeasurableSet C at hC
  change MeasurableSet M at hM
  have hT : MeasurableSet (Aᶜ ∩ {x | 1/5 ≤ anchorDegree W A x}) :=
    hA.compl.inter (measurableSet_le measurable_const (measurable_anchorDegree W A))
  change W.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ (C ∪ M))] 0 at hZ
  rw [EventuallyEq,ae_restrict_iff' (hC.prod (hC.union hM))] at hZ
  have hMZ := middleProfileResidual_zero W ht A hA hma
  rw [EventuallyEq,ae_restrict_iff' (hR.prod hM)] at hMZ
  rw [EventuallyEq,ae_restrict_iff' (hR.prod hT)]
  filter_upwards [hMZ,ae_prod_swap hZ,W.toSymmKernel.symm_ae] with p hm hz hs hp
  have h : (1 : ℝ)/5 ≤ anchorDegree W A p.2 := hp.2.2
  rcases eq_or_lt_of_le h with he | hl
  · exact hm ⟨hp.1,hp.2.1,he.symm⟩
  · have hh := hz ⟨⟨hp.2.1,hl⟩,Or.inr hp.1.1⟩
    exact hs.symm.trans hh

/-- Zero residual degree into the middle and high classes together. -/
theorem middleProfileResidual_degree_zero_middle_high (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : μ.real A = 2/5) :
    let T := Aᶜ ∩ {x | 1/5 ≤ anchorDegree W A x}
    ∀ᵐ x ∂μ.restrict (middleProfileResidual W A),
      (∫ y in T, W.toAEEqFun (x,y) ∂μ) = 0 ∧ anchorDegree W T x = 0 :=
  zero_rectangle_degrees W _ _ (middleProfileResidual_zero_middle_high W ht A hA hma)

/-- A typical anchor pivot sees the row's constant bit throughout a fiber,
where throughout means almost everywhere for the restricted fiber measure. -/
theorem middleFiber_view_from_anchor (W : GraphonI) (A : Set I) (hA : MeasurableSet A)
    (f : BinaryAnchorRow) :
    ∀ᵐ z ∂μ.restrict A, ∀ᵐ x ∂μ.restrict (middleProfileFiber W A f),
      (supportAnchorRow W z).val x = f.val z := by
  let S := middleProfileFiber W A f
  let μS := μ.restrict S
  let μA := μ.restrict A
  have hS : MeasurableSet S := measurable_middleProfileFiber W A hA f
  have hm : MeasurableSet {p : I × I | (supportAnchorRow W p.1).val p.2 = f.val p.2} :=
    measurableSet_eq_fun (measurable_positiveIndicator W.toAEEqFun.measurable)
      (f.measurable_val.comp measurable_snd)
  have hr : ∀ᵐ p ∂μS.prod μA, (supportAnchorRow W p.1).val p.2 = f.val p.2 := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [ae_restrict_mem hS] with x hx
    exact ((mem_middleProfileFiber_iff W A f x).mp hx).2
  have hsymm : ∀ᵐ p ∂μA.prod μS, W.toAEEqFun p.swap = W.toAEEqFun p := by
    rw [show μA.prod μS = (μ.prod μ).restrict (A ×ˢ S) from Measure.prod_restrict A S]
    exact ae_restrict_of_ae W.toSymmKernel.symm_ae
  have hr' : ∀ᵐ p ∂μA.prod μS, (supportAnchorRow W p.1).val p.2 = f.val p.1 := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μA) (ν := μS)).quasiMeasurePreserving.ae hr,
      hsymm] with p hp hs
    change positiveIndicator W.toAEEqFun p.swap = _ at hp
    change positiveIndicator W.toAEEqFun p = _
    simpa [positiveIndicator, hs] using hp
  exact Measure.ae_ae_of_ae_prod hr'

/-- Almost every anchor pivot simultaneously sees opposite bits on every
retained pair. No exceptional-set choice depending on the pivot is used. -/
theorem simultaneous_paired_middle_view (W : GraphonI) (A : Set I) (hA : MeasurableSet A) :
    ∀ᵐ z ∂μ.restrict A, ∀ S ∈ pairedMiddleFibers W A, ∀ T ∈ pairedMiddleFibers W A,
      OppositeMiddleFibers W A S T →
        ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
          (∀ᵐ x ∂μ.restrict S, (supportAnchorRow W z).val x = b) ∧
          (∀ᵐ y ∂μ.restrict T, (supportAnchorRow W z).val y = 1-b) := by
  classical
  let P := pairedMiddleFibers W A
  let J := ↥P
  letI : Countable J := (pairedMiddleFibers_countable W A hA).to_subtype
  let Q (z : I) (S T : J) := OppositeMiddleFibers W A S.val T.val →
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      (∀ᵐ x ∂μ.restrict S.val, (supportAnchorRow W z).val x = b) ∧
      (∀ᵐ y ∂μ.restrict T.val, (supportAnchorRow W z).val y = 1-b)
  have h (S T : J) : ∀ᵐ z ∂μ.restrict A, Q z S T := by
    by_cases hp : OppositeMiddleFibers W A S.val T.val
    · obtain ⟨f,hS,hT⟩ := hp
      filter_upwards [middleFiber_view_from_anchor W A hA f,
        middleFiber_view_from_anchor W A hA f.complement] with z hz₁ hz₂ _
      exact ⟨f.val z,f.binary_val z,hS.symm ▸ hz₁,hT.symm ▸ hz₂⟩
    · exact Eventually.of_forall fun _ hc => (hp hc).elim
  have hall : ∀ᵐ z ∂μ.restrict A, ∀ S T : J, Q z S T :=
    ae_all_iff.mpr (fun S => ae_all_iff.mpr (h S))
  filter_upwards [hall] with z hz S hS T hT
  exact hz ⟨S,hS⟩ ⟨T,hT⟩

end Erdos128StripCompactness
