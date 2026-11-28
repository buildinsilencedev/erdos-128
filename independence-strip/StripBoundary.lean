import HereditaryBridge

open OMA.R_Erdos128_erdos_128_R2

namespace Erdos128Release

/-- Established finite boundary case. This does not supply positive strip width. -/
theorem sparse_half_at_indep_two_fifths {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (hα : 2*Fintype.card V ≤ 5*G.indepNum) :
    SparseFloorHalf G := by
  classical
  by_contra hf
  obtain ⟨I,hI⟩ := G.maximumIndepSet_exists
  have hcard := G.maximumIndepSet_card_eq_indepNum I hI
  have hlt := five_mul_indep_lt_two_mul_card G htri (failure_of_no_sparse G hf)
    (I : Set V) hI.isIndepSet
  rw [Set.ncard_coe_finset, hcard] at hlt
  omega

end Erdos128Release
