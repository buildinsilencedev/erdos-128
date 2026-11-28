import StripUpper
import Graphon.SamplingLemma

open MeasureTheory Filter Topology Set
open scoped unitInterval Classical

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Strip

set_option maxHeartbeats 800000 in
/-- A positive-mass sample cannot contain a triangle from a graphon of zero
triangle hom-density. The three sample labels are distinct in the embedding. -/
theorem triangle_free_of_positive_sampleMass (U : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hG : 0 < Graphon.sampleMass U G) :
    G.CliqueFree 3 := by
  classical
  by_contra h
  let T : SimpleGraph (Fin 3) := ⊤
  let f : T ↪g G := SimpleGraph.topEmbeddingOfNotCliqueFree h
  let F := T.map f.toEmbedding
  have hFG : F ≤ G := SimpleGraph.Hom.map_le f.toHom
  have hz : Graphon.homDensity F U = 0 :=
    (Graphon.homDensity_congr_decRel F _ _ U).trans
      ((Graphon.homDensity_map_embedding T f.toEmbedding U).trans ht)
  rw [Graphon.homDensity_eq_sum_sampleMass U F, ← Finset.sum_filter] at hz
  have hh : Graphon.sampleMass U G ≤
      ∑ H ∈ Finset.univ.filter (fun H : SimpleGraph (Fin n) => F ≤ H), Graphon.sampleMass U H :=
    Finset.single_le_sum (f := Graphon.sampleMass U) (fun H _ => Graphon.sampleMass_nonneg U H)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG⟩)
  linarith

private theorem sample_step_align {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    ∃ (e : I ≃ᵐ I) (he : MeasurePreserving e volume volume),
      (Graphon.ofSimpleGraphOn (α := I) (μ := volume) G).pullback e he =
        Graphon.ofSimpleGraph G := by
  classical
  let μ : Measure I := volume
  let S := cell (Graphon.toVertex n)
  let T := Graphon.equipartitionCell (α := I) (μ := μ) n
  have hS (i : Fin n) : MeasurableSet (S i) :=
    (measurableSet_singleton i).preimage Graphon.measurable_toVertex
  have hSdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij ((show Graphon.toVertex n x = i from hx).symm.trans
      (show Graphon.toVertex n x = j from hy))
  have hSpos (i : Fin n) : 0 < μ.real (S i) := by
    rw [show μ.real (S i) = _ from toVertex_cell_measure i]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hSinj : Function.Injective S := by
    intro i j h
    by_contra hne
    have hh : Disjoint (S i) (S j) := hSdis hne
    rw [h, disjoint_self] at hh
    exact (hSpos j).ne' (by simp [hh])
  let P := MeasurablePartition.ofCells (μ := μ) S hS hSdis
  let Q := Graphon.equipartition (α := I) (μ := μ) n
  have hT (i : Fin n) : T i ∈ Q.parts := Graphon.equipartitionCell_mem n i
  have hmeas (i : Fin n) : μ (S i) = μ (T i) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [show (μ (S i)).toReal = 1/(n : ℝ) from toVertex_cell_measure i,
      Graphon.equipartitionCell_measure]
    ring
  obtain ⟨e,he,halign⟩ := Graphon.MeasurePreserving.exists_controlled_cell_alignment
    P Q S T (fun i => MeasurablePartition.mem_ofCells_parts i) hT hSinj
    (Graphon.equipartitionCell_injective n) hmeas
  let W : GraphonI := Graphon.ofSimpleGraphOn G
  have hlabel : ∀ᵐ x ∂μ, e x ∈ T (Graphon.toVertex n x) := by
    filter_upwards [ae_all_iff.mpr halign] with x hx
    exact hx (Graphon.toVertex n x) rfl
  let c : Set I → Set I → ℝ := fun S' T' =>
    if h : (∃ i, T i = S') ∧ (∃ j, T j = T')
    then if G.Adj h.1.choose h.2.choose then 1 else 0 else 0
  have hc (i j : Fin n) : c (T i) (T j) = if G.Adj i j then 1 else 0 := by
    have hex : (∃ i', T i' = T i) ∧ (∃ j', T j' = T j) := ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    simp only [c, dif_pos hex]
    rw [(Graphon.equipartitionCell_injective n : Function.Injective T) hex.1.choose_spec,
      (Graphon.equipartitionCell_injective n : Function.Injective T) hex.2.choose_spec]
  have hW : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = Graphon.mkStepFun Q c p :=
    AEEqFun.coeFn_mk _ _
  have hWp := (he.prod he).quasiMeasurePreserving.ae hW
  refine ⟨e,he,?_⟩
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  filter_upwards [Graphon.pullback_ae W e he, hWp, finite_step_rep G,
    Measure.quasiMeasurePreserving_fst.ae hlabel,
    Measure.quasiMeasurePreserving_snd.ae hlabel] with p hp hwp hg h1 h2
  change W.toAEEqFun (e p.1, e p.2) = Graphon.mkStepFun Q c (e p.1, e p.2) at hwp
  rw [hp, hwp, hg, Graphon.mkStepFun_eq_at Q c (hT _) (hT _) ⟨h1,h2⟩, hc] <;> simp [stepKernel]

/-- Triangle-free finite approximants of arbitrary cut accuracy, from
the positive-probability part of the first sampling lemma. -/
theorem triangle_free_aligned_approximants (U : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0) :
    ∀ δ > 0, ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n))
      (_ : DecidableRel G.Adj) (_ : G.CliqueFree 3) (e : I ≃ᵐ I)
      (he : MeasurePreserving e volume volume),
      Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U < δ := by
  classical
  intro δ hδ
  obtain ⟨k,hk⟩ := Graphon.first_sampling_lemma (α := I) (μ := volume) (δ/2) (1/2)
    (half_pos hδ) (by norm_num)
  letI : NeZero (k+1) := ⟨Nat.succ_ne_zero _⟩
  have hmass : 0 < Graphon.sampleGoodMassOn U (k+1) (δ/2) := by
    have h := hk U
    linarith
  obtain ⟨G, hG, hg⟩ : ∃ G : SimpleGraph (Fin (k+1)),
      Graphon.cutDistance U (Graphon.ofSimpleGraphOn G) < δ/2 ∧ 0 < Graphon.sampleMass U G := by
    by_contra! hnone
    have hzero : Graphon.sampleGoodMassOn U (k+1) (δ/2) ≤ 0 := by
      unfold Graphon.sampleGoodMassOn
      apply Finset.sum_nonpos
      intro G _
      split_ifs with hc
      · exact hnone G hc
      · exact le_rfl
    exact hmass.not_ge hzero
  obtain ⟨e,he,hEq⟩ := sample_step_align G
  have hdist : Graphon.cutDistance U (Graphon.ofSimpleGraph G) < δ/2 := by
    have hh := Graphon.cutDistance_triangle U (Graphon.ofSimpleGraphOn G) (Graphon.ofSimpleGraph G)
    have hzero := Graphon.cutDistance_pullback_eq_zero (Graphon.ofSimpleGraphOn G) e he
    rw [hEq] at hzero
    rw [hzero, add_zero] at hh
    exact hh.trans_lt hG
  obtain ⟨f,hf,hfClose⟩ := Graphon.exists_mpEquiv_cutNormDiff_lt_add
    (Graphon.ofSimpleGraph G) U (half_pos hδ)
  rw [Graphon.cutDistance_symm] at hfClose
  exact ⟨k+1,inferInstance,G,inferInstance,triangle_free_of_positive_sampleMass U ht G hg,f,hf,
    hfClose.trans (by linarith)⟩

/-- On a triangle-free graphon, the exact normalized upper bound holds
at independence two fifths, with strict improvement above it. -/
theorem triangle_free_graphon_boundary_upper (U : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0)
    (ha : 2/5 ≤ independenceRatio U) :
    halfInf volume U.toAEEqFun ≤ 1/50 ∧
      (2/5 < independenceRatio U → halfInf volume U.toAEEqFun < 1/50) := by
  by_cases hh : 1/2 ≤ independenceRatio U
  · have h := graphon_halfInf_le_zero_of_independence_ge_half U hh
    exact ⟨by linarith, fun _ => by linarith⟩
  · have h := graphon_quantitative_bound_of_approximants U ha
      (le_of_not_ge hh) (triangle_free_aligned_approximants U ht)
    have hp := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ independenceRatio U - 1/10 by linarith)
    exact ⟨by nlinarith only [hp,h], fun hs => by
      have hp' := mul_pos (sub_pos.mpr hs) (show 0 < independenceRatio U - 1/10 by linarith)
      nlinarith only [hp',h]⟩

end Erdos128StripCompactness
