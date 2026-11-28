import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset

namespace Erdos128Research

variable {V : Type*} [Fintype V]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count edges with both endpoints in the given finite set. -/
def inducedEdgeCount (s : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => e.toFinset ⊆ s).card

theorem inducedEdgeCount_eq (s : Finset V) :
    inducedEdgeCount G s = (G.induce (s : Set V)).edgeSet.ncard := by
  unfold inducedEdgeCount
  rw [G.card_filter_edgeFinset_toFinset_subset, SimpleGraph.edgeFinset_card,
    Set.fintypeCard_eq_ncard]

end Erdos128Research
