import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Basic.Real.Basic

namespace Erdos128Release

universe u

def SparseFloorHalf {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
    (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 / 50

def DensityTarget : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    0 < Fintype.card V → G.CliqueFree 3 →
    500 * G.edgeSet.ncard ≤ 47 * Fintype.card V ^ 2 →
    SparseFloorHalf G

end Erdos128Release
