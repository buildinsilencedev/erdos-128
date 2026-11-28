import SparseHalves
import clebsch.SparseHalfTransfer

open scoped Sym2
open Erdos128Research.Clebsch.Transfer

namespace Erdos128Research.Clebsch.SimpleGraphSparseBridge

section OrderedGraph
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exactly one increasing pair per unordered edge of a simple graph. -/
def orderedEdges : Finset (V × V) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

theorem ordered : Ordered (orderedEdges G) :=
  fun _ h => (Finset.mem_filter.mp h).2.1

private theorem induced_membership (T : Finset V) (u v : V) :
    (u,v) ∈ inducedEdges (orderedEdges G) T ↔ u < v ∧ G.Adj u v ∧ u ∈ T ∧ v ∈ T := by
  simp [inducedEdges,orderedEdges,and_assoc]

private theorem unordered_membership (T : Finset V) (u v : V) :
    s(u,v) ∈ G.edgeFinset.filter (fun e => e.toFinset ⊆ T) ↔ G.Adj u v ∧ u ∈ T ∧ v ∈ T := by
  simp [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Sym2.toFinset_mk_eq,
    Finset.insert_subset_iff]

/-- Sorting endpoints induces a bijection with the filtered `Sym2` edges. -/
theorem induced_count (T : Finset V) :
    (inducedEdges (orderedEdges G) T).card = Erdos128Research.inducedEdgeCount G T := by
  unfold Erdos128Research.inducedEdgeCount
  apply Finset.card_bij (fun e _ => s(e.1,e.2))
  · rintro ⟨u,v⟩ h
    exact (unordered_membership G T u v).2 ((induced_membership G T u v).1 h).2
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have hab := ((induced_membership G T a b).1 ha).1
    have hcd := ((induced_membership G T c d).1 hc).1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm hab hcd).elim
  · intro e
    refine Sym2.inductionOn e ?_
    intro u v h
    obtain ⟨huv,hu,hv⟩ := (unordered_membership G T u v).1 h
    rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · exact ⟨(u,v),(induced_membership G T u v).2 ⟨hlt,huv,hu,hv⟩,rfl⟩
    · exact ⟨(v,u),(induced_membership G T v u).2 ⟨hlt,huv.symm,hv,hu⟩,Sym2.eq_swap⟩

theorem induced_ncard (T : Finset V) :
    (inducedEdges (orderedEdges G) T).card = (G.induce (T : Set V)).edgeSet.ncard := by
  rw [induced_count, Erdos128Research.inducedEdgeCount_eq]

theorem transport_half
    (h : ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      ((inducedEdges (orderedEdges G) T).card : ℝ) ≤ (Fintype.card V : ℝ)^2/50) :
    ∃ S : Set V, S.ncard = Fintype.card V/2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  obtain ⟨T,hT,hQ⟩ := h
  refine ⟨T, by simpa only [Set.ncard_coe_finset] using hT,?_⟩
  rw [induced_ncard G] at hQ
  have hscaled : (50 : ℝ)*((G.induce (T : Set V)).edgeSet.ncard : ℝ) ≤
      (Fintype.card V : ℝ)^2 := by linarith only [hQ]
  exact_mod_cast hscaled

end OrderedGraph
end Erdos128Research.Clebsch.SimpleGraphSparseBridge
