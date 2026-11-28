import StripFiniteStability

open Erdos128StripCompactness

/-- Expand the public target independently of the implementation's named predicates. -/
theorem audited_strip_statement.{u} :
    ∃ η : ℝ, 0 < η ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      0 < Fintype.card V → G.CliqueFree 3 →
      (2 / 5 - η) * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
      ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
        (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 / 50 :=
  existential_independence_strip_all

#check audited_strip_statement
#check pentagon_stability
#check petersen_stability
#print axioms audited_strip_statement
#print axioms Erdos128StripCompactness.existential_independence_strip_all
#print axioms Erdos128StripCompactness.strip_failure_template_limit
#print axioms Erdos128StripCompactness.weighted_boundary_rigidity
#print axioms Erdos128StripCompactness.pentagon_stability
#print axioms Erdos128StripCompactness.petersen_stability
#print axioms Erdos128StripCompactness.aligned_hard_labels
#print axioms Erdos128Research.Clebsch.AlignedEqualityTransfer.sparse_floor_of_aligned_cycle
#print axioms Erdos128Research.Clebsch.PetersenHost.petersen_edit_sparse_half
#print axioms OMA.R_Erdos128_erdos_128_R2.hereditary_potential
#print axioms Graphon.compact
#print axioms Graphon.exists_mpEquiv_cutNormDiff_lt_add
