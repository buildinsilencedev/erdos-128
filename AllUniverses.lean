import DensityTheorem

namespace Erdos128Release

private theorem edge_count_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard :=
  Nat.card_congr f.mapEdgeSet

theorem density_sparse_half_all {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (ht : G.CliqueFree 3)
    (hρ : 500 * G.edgeSet.ncard ≤ 47 * Fintype.card V^2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (G.induce S).edgeSet.ncard ≤ Fintype.card V^2 / 50 := by
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  have hcard : Fintype.card (Fin (Fintype.card V)) = Fintype.card V := Fintype.card_fin _
  have hHpos : 0 < Fintype.card (Fin (Fintype.card V)) := by rwa [hcard]
  have hHt : H.CliqueFree 3 := SimpleGraph.CliqueFree.comap f.toEmbedding.isContained ht
  have hHρ : 500 * H.edgeSet.ncard ≤ 47 * Fintype.card (Fin (Fintype.card V))^2 := by
    rwa [edge_count_of_iso f, hcard]
  obtain ⟨S,hS,hE⟩ := density_sparse_half H hHpos hHt hHρ
  let T := e '' S
  let ef : H.induce S ≃g G.induce T :=
    { toEquiv := Equiv.Set.image e S e.injective
      map_rel_iff' := Iff.rfl }
  refine ⟨T, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective S e.injective, hS, hcard]
  · rw [hcard] at hE
    rwa [← edge_count_of_iso ef]

theorem density_target : DensityTarget := by
  intro V _ G hn ht hρ
  exact density_sparse_half_all G hn ht hρ

end Erdos128Release
