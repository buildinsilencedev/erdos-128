import AllUniverses

open Erdos128Release
open OMA.R_Erdos128_erdos_128_R2

#check Erdos128Release.density_sparse_half_all
#print axioms Erdos128Release.density_sparse_half_all
#check hereditary_potential
#print axioms OMA.R_Erdos128_erdos_128_R2.hereditary_potential
#check blowup_counterexample
#print axioms OMA.R_Erdos128_erdos_128_R2.blowup_counterexample
#print axioms Erdos128Research.Clebsch.Transfer.round_fractional_half

set_option autoImplicit false in
example {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (ht : G.CliqueFree 3)
    (hρ : 500 * G.edgeSet.ncard ≤ 47 * Fintype.card V ^ 2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 / 50 :=
  density_sparse_half_all G hn ht hρ
