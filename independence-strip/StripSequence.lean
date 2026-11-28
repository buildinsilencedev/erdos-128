import StripBoundary
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace Erdos128Release

/-- Finite counterexamples tending to the independence boundary from below. -/
structure NearBoundaryGraph (j : ℕ) where
  order : ℕ
  graph : SimpleGraph (Fin order)
  order_pos : 0 < order
  triangle_free : graph.CliqueFree 3
  near : (2 / 5 - 1 / ((j : ℝ) + 1)) * (order : ℝ) ≤ graph.indepNum
  below : 5 * graph.indepNum < 2 * order
  fails : ¬ SparseFloorHalf graph

private theorem sparse_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (h : SparseFloorHalf G) : SparseFloorHalf H := by
  classical
  obtain ⟨S, hS, he⟩ := h
  let T := f '' S
  let ef : G.induce S ≃g H.induce T :=
    { toEquiv := Equiv.Set.image f S f.injective
      map_rel_iff' := f.map_rel_iff' }
  refine ⟨T, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective S f.injective, hS, Fintype.card_congr f.toEquiv]
  · rw [← Fintype.card_congr f.toEquiv]
    have hc : (G.induce S).edgeSet.ncard = (H.induce T).edgeSet.ncard :=
      Nat.card_congr ef.mapEdgeSet
    exact hc ▸ he

theorem near_boundary_sequence (hf : ¬ ExistentialIndependenceStrip.{0}) :
    Nonempty (∀ j : ℕ, NearBoundaryGraph j) := by
  classical
  have h (j : ℕ) : Nonempty (NearBoundaryGraph j) := by
    let η : ℝ := 1 / ((j : ℝ) + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    have hnot : ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < Fintype.card V → G.CliqueFree 3 →
        ((2/5-η)*(Fintype.card V : ℝ) ≤ (G.indepNum : ℝ)) → SparseFloorHalf G :=
      fun hh => hf ⟨η, hη, hh⟩
    push Not at hnot
    obtain ⟨V, inst, G, hn, ht, hnear, hfail⟩ := hnot
    let e := (Fintype.equivFin V).symm
    let H := G.comap e
    let f : H ≃g G := SimpleGraph.Iso.comap e G
    have htH : H.CliqueFree 3 := ht.comap f.toEmbedding.isContained
    have hfH : ¬ SparseFloorHalf H := fun hs => hfail (sparse_of_iso f hs)
    obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    have hcI := G.maximumIndepSet_card_eq_indepNum I hI
    let J := I.map e.symm.toEmbedding
    have hJ : H.IsIndepSet J := by
      intro x hx y hy hxy hadj
      change G.Adj (e x) (e y) at hadj
      change x ∈ J at hx
      change y ∈ J at hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun he => hxy (by rw [he])
      exact hI.isIndepSet ha hb hab (by simpa using hadj)
    have hα : G.indepNum ≤ H.indepNum := by
      have hj := hJ.card_le_indepNum
      rwa [Finset.card_map, hcI] at hj
    have hb : 5 * H.indepNum < 2 * Fintype.card V := by
      by_contra! hb
      exact hfH (sparse_half_at_indep_two_fifths H htH (by simpa using hb))
    exact ⟨⟨Fintype.card V, H, hn, htH, hnear.trans (by exact_mod_cast hα), hb, hfH⟩⟩
  exact ⟨fun j => Classical.choice (h j)⟩

theorem near_boundary_ratio_tendsto (G : ∀ j : ℕ, NearBoundaryGraph j) :
    Tendsto (fun j => ((G j).graph.indepNum : ℝ)/((G j).order : ℝ))
      atTop (𝓝 (2/5 : ℝ)) := by
  have hlow : Tendsto (fun j : ℕ => (2/5 : ℝ) - 1/((j : ℝ)+1))
      atTop (𝓝 (2/5 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (2/5 : ℝ)) (f := (atTop : Filter ℕ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro j
    exact (le_div_iff₀ (show (0 : ℝ) < ((G j).order : ℝ) by exact_mod_cast (G j).order_pos)).mpr (G j).near
  · intro j
    apply (div_le_iff₀ (show (0 : ℝ) < ((G j).order : ℝ) by exact_mod_cast (G j).order_pos)).mpr
    have h : 5*((G j).graph.indepNum : ℝ) < 2*((G j).order : ℝ) := by
      exact_mod_cast (G j).below
    linarith only [h]

end Erdos128Release
