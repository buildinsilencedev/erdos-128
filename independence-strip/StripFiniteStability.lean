import StripPetersenStability
import clebsch.AlignedEqualityTransfer

open MeasureTheory Filter
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Release QuotientPairing BoundaryTests
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.FractionalTemplateAlignment
open Erdos128Research.Clebsch.RepresentativeEdit (bit)
open Erdos128Research.Clebsch.SimpleGraphSparseBridge (orderedEdges ordered transport_half)
open Erdos128Research.Clebsch.AlignedEqualityTransfer (graphOfStored)

private abbrev μ : Measure I := volume

private theorem stored_graph_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOfStored (orderedEdges G) (ordered G) = G := by
  classical
  ext u v
  change Transfer.Adj (orderedEdges G) u v ↔ G.Adj u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp [Transfer.Adj, TemplateCoverage.orderedEdge, min_eq_left huv.le, max_eq_right huv.le, orderedEdges, huv]
  · exact ⟨fun h => ((graphOfStored (orderedEdges G) (ordered G)).loopless.irrefl _ h).elim,
      fun h => (G.loopless.irrefl _ h).elim⟩
  · rw [show Transfer.Adj (orderedEdges G) u v ↔ Transfer.Adj (orderedEdges G) v u
        from OrderedGraphTransport.adj_symm _ _ _]
    simp [Transfer.Adj, TemplateCoverage.orderedEdge, min_eq_left hvu.le, max_eq_right hvu.le, orderedEdges, hvu, G.adj_comm]

private theorem archived_cycle_eq :
    AlignedEqualityTransfer.cycleGraph = SimpleGraph.cycleGraph 5 := by
  have h : ∀ u v : Fin 5, EqualityCoreRepair.cycleAdj u v ↔ (SimpleGraph.cycleGraph 5).Adj u v := by decide
  ext u v
  exact h u v

/-- The order threshold is only used to invoke the finite equitable retyping result. -/
theorem pentagon_stability {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (horder : 500 ≤ n) (ht : G.CliqueFree 3) {U : GraphonI} (hU : BalancedPentagon U)
    (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ)
    (hcut : Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U ≤ 1/10000000) :
    SparseFloorHalf G := by
  classical
  let V := (Graphon.ofSimpleGraph G).pullback e he
  obtain ⟨S,hm,hd,hc,hMass,hB⟩ := hU
  let B : BalancedBlocks U (fun i j => decide ((SimpleGraph.cycleGraph 5).Adj i j)) (1/5) :=
    ⟨S,hm,hd,hc,hMass,fun i j => by simpa using hB i j⟩
  obtain ⟨p,hp,hr,hc',hD⟩ := aligned_fractional_labels G (SimpleGraph.cycleGraph 5) B e he
  have hbudget : 8 * alignmentLoss (bit G) (bit (SimpleGraph.cycleGraph 5)) p ≤
      ((n / 5 : ℕ) : ℝ)^2 /2500 := by
    have hL := orderedL1_le_two_columns B V
    norm_num [Fintype.card_fin] at hL
    change V.cutNormDiff U ≤ 1/10000000 at hcut
    have hsmall : orderedL1 V U ≤ 1/1000000 := by linarith only [hL,hcut]
    have hN : (n : ℝ) ≤ 6 * ((n / 5 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 6 * (n / 5) by omega)
    have hn : (0:ℝ) ≤ n := by positivity
    have hb : (0:ℝ) ≤ ((n/5:ℕ):ℝ) := by positivity
    have hs := mul_le_mul hN hN hn (by positivity : (0:ℝ) ≤ 6*((n/5:ℕ):ℝ))
    rw [hD]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hsmall (sq_nonneg (n:ℝ)),
      sq_nonneg ((n/5:ℕ):ℝ)]
  have hout := AlignedEqualityTransfer.sparse_floor_of_aligned_cycle
    (orderedEdges G) (ordered G) (bridge_triangle G ht) p hp hr
    (fun i => by rw [Fintype.card_fin,hc' i]; ring) (by simp; omega)
    (by rwa [stored_graph_eq, archived_cycle_eq, Fintype.card_fin])
  obtain ⟨T,hT,hQ⟩ := transport_half G hout
  exact ⟨T,hT,by omega⟩

/-- Exact positive-width independence strip, including odd orders. -/
theorem existential_independence_strip : ExistentialIndependenceStrip.{0} := by
  classical
  by_contra hf
  obtain ⟨G,U,k,_,_,_,_,hU,horders,_,hcut⟩ := strip_failure_template_limit hf
  have hP : (0:ℝ) < PetersenHost.delta/60 := by norm_num [PetersenHost.delta]
  let ε := min (1/10000000 : ℝ) (PetersenHost.delta/60)
  have hε : 0 < ε := lt_min (by norm_num) hP
  obtain ⟨N,hN⟩ := hcut ε hε
  obtain ⟨M,hM⟩ := (eventually_atTop.mp (horders.eventually (eventually_ge_atTop 500)))
  let j := max N M
  obtain ⟨e,he,hd⟩ := hN j (le_max_left _ _)
  let T := G (k j)
  letI : NeZero T.order := ⟨Nat.ne_of_gt T.order_pos⟩
  change Graphon.cutNormDiff ((Graphon.ofSimpleGraph T.graph).pullback e he) U < ε at hd
  apply T.fails
  rcases hU with hp | hp
  · exact pentagon_stability T.graph (hM j (le_max_right _ _)) T.triangle_free hp e he
      (hd.le.trans (min_le_left _ _))
  · exact petersen_stability T.graph T.triangle_free hp e he (hd.le.trans (min_le_right _ _))

universe u

/-- The same width works in every universe by reindexing on `Fin n`. -/
theorem existential_independence_strip_all : ExistentialIndependenceStrip.{u} := by
  classical
  obtain ⟨η,hη,h⟩ := existential_independence_strip
  refine ⟨η,hη,?_⟩
  intro V _ G hn ht hnear
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  have htri : H.CliqueFree 3 := ht.comap f.toEmbedding.isContained
  obtain ⟨J,hJ⟩ := G.maximumIndepSet_exists
  have hJcard := G.maximumIndepSet_card_eq_indepNum J hJ
  let K := J.map e.symm.toEmbedding
  have hK : H.IsIndepSet K := by
    intro x hx y hy hxy hadj
    change G.Adj (e x) (e y) at hadj
    change x ∈ K at hx
    change y ∈ K at hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact hJ.isIndepSet ha hb (fun he => hxy (by rw [he])) (by simpa using hadj)
  have hα : G.indepNum ≤ H.indepNum := by
    have hk := hK.card_le_indepNum
    rwa [Finset.card_map,hJcard] at hk
  have hall : SparseFloorHalf H := h _ H (by simpa using hn) htri
    (by simpa using hnear.trans (by exact_mod_cast hα))
  obtain ⟨S,hS,hQ⟩ := hall
  let T := f '' S
  let ef : H.induce S ≃g G.induce T :=
    { toEquiv := Equiv.Set.image f S f.injective, map_rel_iff' := f.map_rel_iff' }
  have hc : (H.induce S).edgeSet.ncard = (G.induce T).edgeSet.ncard :=
    Nat.card_congr ef.mapEdgeSet
  refine ⟨T,?_,?_⟩
  · rw [Set.ncard_image_of_injective S f.injective,hS,Fintype.card_congr f.toEquiv]
  · rw [← Fintype.card_congr f.toEquiv,← hc]
    exact hQ

end Erdos128StripCompactness
