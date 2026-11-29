import HilbertKernel
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory Filter Set Topology
open scoped symmDiff InnerProductSpace

noncomputable section

namespace Erdos128Spectral.HilbertKernel

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

private abbrev ind {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) (c : ℝ := 1) : L2 ν :=
  indicatorConstLp 2 hs (measure_ne_top _ _) c

private theorem compact_rectangle {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    IsCompactOperator (ofKernel π (ind (π.prod π) (hs.prod ht))) := by
  let u := ind π hs
  let v := ind π ht
  have he : ind (π.prod π) (hs.prod ht) = tensor π u v := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs.prod ht) (c := (1:ℝ)),
      tensor_ae π u v,
      Measure.quasiMeasurePreserving_fst.ae (indicatorConstLp_coeFn (p := 2) (hs := hs) (c := (1:ℝ)) (μ := π)),
      Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (hs := ht) (c := (1:ℝ)) (μ := π))]
      with p hp he hu hv
    rw [hp, he]
    rw [hu,hv]
    by_cases ha : p.1 ∈ s <;> by_cases hb : p.2 ∈ t <;> simp [ha,hb,Set.mem_prod]
  rw [he, ofKernel_tensor]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ v)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight u)

private theorem kernel_compact_closed :
    IsClosed {k : L2 (π.prod π) | IsCompactOperator (ofKernel π k)} :=
  isClosed_setOfPred_isCompactOperator.preimage (kernelOperator π).continuous

private theorem compact_indicator {s : Set (X × X)} (hs : MeasurableSet s) :
    IsCompactOperator (ofKernel π (ind (π.prod π) hs)) := by
  let ν := π.prod π
  let IsGood (s : Set (X × X)) (hs : MeasurableSet s) :=
    IsCompactOperator (ofKernel π (ind ν hs))
  have huniv : IsGood Set.univ MeasurableSet.univ := by
    simpa only [IsGood, Set.univ_prod_univ] using
      compact_rectangle π (s := Set.univ) (t := Set.univ) MeasurableSet.univ MeasurableSet.univ
  have hEmpty : IsGood ∅ MeasurableSet.empty := by
    change IsCompactOperator (kernelOperator π (ind ν MeasurableSet.empty))
    have hz : ind ν MeasurableSet.empty = 0 := indicatorConstLp_empty
    rw [hz, map_zero]
    exact isCompactOperator_zero
  have hUnion {a b : Set (X × X)} (ha : MeasurableSet a) (hb : MeasurableSet b)
      (hd : Disjoint a b) (ga : IsGood a ha) (gb : IsGood b hb) : IsGood (a ∪ b) (ha.union hb) := by
    change IsCompactOperator (ofKernel π (ind ν (ha.union hb)))
    rw [show ind ν (ha.union hb) = ind ν ha + ind ν hb from
      indicatorConstLp_disjoint_union (p := 2) ha hb (measure_ne_top _ _) (measure_ne_top _ _) hd 1,
      ofKernel_add]
    exact ga.add gb
  change IsGood s hs
  refine MeasurableSpace.induction_on_inter (C := IsGood) generateFrom_prod.symm isPiSystem_prod
    hEmpty ?_ ?_ ?_ s hs
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact compact_rectangle π ha hb
  · intro a ha hga
    have he : ind ν ha + ind ν ha.compl = ind ν MeasurableSet.univ := by
      rw [← indicatorConstLp_disjoint_union (p := 2) ha ha.compl (measure_ne_top _ _) (measure_ne_top _ _)
        disjoint_compl_right (1 : ℝ)]
      simp only [union_compl_self]
    have hc : ind ν ha.compl = ind ν MeasurableSet.univ - ind ν ha := by
      rw [← he, add_sub_cancel_left]
    change IsCompactOperator (kernelOperator π (ind ν ha.compl))
    rw [hc, map_sub]
    exact huniv.sub hga
  · intro f hf hmf hgf
    let a (n : ℕ) := ⋃ i < n, f i
    have hma (n : ℕ) : MeasurableSet (a n) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hmf i
    have hga (n : ℕ) : IsGood (a n) (hma n) := by
      induction n with
      | zero => simpa only [a, Nat.not_lt_zero, iUnion_of_empty, iUnion_empty] using hEmpty
      | succ n ih =>
        have he : a (n+1) = a n ∪ f n := by
          ext x
          simp only [a, mem_iUnion, exists_prop, mem_union]
          constructor
          · rintro ⟨i,hi,hx⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
            · exact Or.inl ⟨i,h,hx⟩
            · exact Or.inr hx
          · rintro (⟨i,hi,hx⟩ | hx)
            · exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self _), hx⟩
            · exact ⟨n,Nat.lt_succ_self _,hx⟩
        have hd : Disjoint (a n) (f n) := by
          refine Set.disjoint_left.mpr ?_
          intro x hx hy
          obtain ⟨i,hi,hxi⟩ := by simpa only [a, mem_iUnion, exists_prop] using hx
          exact (Set.disjoint_left.mp (hf hi.ne) hxi hy)
        have H (u : Set (X × X)) (hu : MeasurableSet u) (h : u = a n ∪ f n) :
            IsGood u hu := by
          subst u
          exact hUnion (hma n) (hmf n) hd ih (hgf n)
        exact H _ _ he
    have hsmall : Tendsto (fun n => ν (a n ∆ ⋃ i, f i)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
          (μ := ν) (fun i => (hmf i).nullMeasurableSet) hf) (fun _ => bot_le) ?_
      intro n
      apply measure_mono
      intro x hx
      have hsub : a n ⊆ ⋃ i, f i := by
        intro y hy
        obtain ⟨i,_,hyi⟩ := by simpa only [a,mem_iUnion,exists_prop] using hy
        exact mem_iUnion.mpr ⟨i,hyi⟩
      have he := (Set.mem_symmDiff.mp hx)
      rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (h₂ (hsub h₁)).elim
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h₁
        have hni : n ≤ i := le_of_not_gt (fun h =>
          h₂ (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hi⟩⟩))
        exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hni,hi⟩⟩
    exact (kernel_compact_closed π).mem_of_tendsto
      (tendsto_indicatorConstLp_set (p := 2) (ht := hma) (c := (1:ℝ)) (by norm_num) hsmall)
      (Eventually.of_forall hga)

theorem compact_ofKernel (k : L2 (π.prod π)) : IsCompactOperator (ofKernel π k) := by
  refine Lp.induction (by norm_num) (fun k : L2 (π.prod π) => IsCompactOperator (ofKernel π k))
    ?_ ?_ (kernel_compact_closed π) k
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have he : ind (π.prod π) hs c = c • ind (π.prod π) hs := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (c := c),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (c := (1:ℝ)),
        Lp.coeFn_smul c (ind (π.prod π) hs)] with p h₁ h₂ h₃
      rw [h₁,h₃]
      change _ = c * ind (π.prod π) hs 1 p
      rw [h₂]
      by_cases hp : p ∈ s <;> simp [hp]
    change IsCompactOperator (ofKernel π (ind (π.prod π) hs c))
    rw [he, ofKernel_smul]
    exact (compact_indicator π hs).smul c
  · intro f g hf hg _ h₁ h₂
    rw [ofKernel_add]
    exact h₁.add h₂

theorem compact_walk (K : WalkKernel π) : IsCompactOperator K.operator := by
  obtain ⟨k,_,h⟩ := operator_eq_ofKernel π K
  rw [h]
  exact compact_ofKernel π k

end Erdos128Spectral.HilbertKernel
