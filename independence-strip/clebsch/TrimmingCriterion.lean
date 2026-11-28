import clebsch.NeighborhoodTrimming

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.TrimmingCriterion

open NeighborhoodTrimming

def MaximumDeletion {V : Type*} (S R : Finset V) (r : ℕ) (f : V → ℝ) : Prop :=
  R ⊆ S ∧ R.card = r ∧ ∀ R' ⊆ S, R'.card = r → (∑ v ∈ R',f v) ≤ ∑ v ∈ R,f v

theorem exists_maximum_deletion {V : Type*} (S : Finset V) (r : ℕ) (hr : r ≤ S.card)
    (f : V → ℝ) : ∃ R, MaximumDeletion S R r f := by
  classical
  obtain ⟨T, hTS, ht⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨R,hR,hm⟩ := Finset.exists_max_image (S.powersetCard r) (fun U => ∑ v ∈ U,f v)
    ⟨T,Finset.mem_powersetCard.mpr ⟨hTS,ht⟩⟩
  have h := Finset.mem_powersetCard.mp hR
  exact ⟨R,h.1,h.2,fun R' hs hc => hm R' (Finset.mem_powersetCard.mpr ⟨hs,hc⟩)⟩

variable {V : Type*} [Fintype V] [LinearOrder V]

local notation "N" => Fintype.card V

theorem sparse_half_of_trimming (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) (huv : Adj G u v) (R C : Finset V)
    (hR : R ⊆ neighbors G u) (hC : C ⊆ neighbors G v)
    (hsize : ((neighbors G u).card-R.card)+((neighbors G v).card-C.card) = N/2)
    (hbound : cross G (neighbors G u) (neighbors G v) -
      (∑ x ∈ R, codegree G v x) - (∑ y ∈ C, codegree G u y) + cross G R C ≤ (N:ℝ)^2/50) :
    ∃ T : Finset V, T.card = N/2 ∧ ((inducedEdges G T).card : ℝ) ≤ (N:ℝ)^2/50 := by
  refine ⟨trimmed G u v R C, (trimmed_card G htri u v huv R C hR hC).trans hsize,?_⟩
  rwa [trimmed_energy G hG htri u v huv R C hR hC]

/-- At every eligible edge and deletion-size split, even optimally
chosen row and column degree sums satisfy this strict bound. -/
theorem counterexample_maximum_trimming (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hbad : Counterexample G) (u v : V) (huv : Adj G u v)
    (r s : ℕ) (hr : r ≤ (neighbors G u).card) (hs : s ≤ (neighbors G v).card)
    (hsize : ((neighbors G u).card-r)+((neighbors G v).card-s) = N/2) :
    ∃ R C, MaximumDeletion (neighbors G u) R r (codegree G v) ∧
      MaximumDeletion (neighbors G v) C s (codegree G u) ∧
      (N:ℝ)^2/50 < cross G (neighbors G u) (neighbors G v) -
        (∑ x ∈ R,codegree G v x) - (∑ y ∈ C,codegree G u y) + (r:ℝ)*s := by
  obtain ⟨R,hR⟩ := exists_maximum_deletion _ r hr (codegree G v)
  obtain ⟨C,hC⟩ := exists_maximum_deletion _ s hs (codegree G u)
  refine ⟨R,C,hR,hC,?_⟩
  have ht := trimmed_card G htri u v huv R C hR.1 hC.1
  rw [hR.2.1,hC.2.1,hsize] at ht
  have hu := trimmed_upper G hG htri u v huv R C hR.1 hC.1
  rw [hR.2.1,hC.2.1] at hu
  exact lt_of_not_ge (fun he => hbad ⟨_,ht,hu.trans he⟩)

theorem visible_codegree (G : Finset (V × V)) (v u w : V)
    (hv : Adj G v w) (hu : Adj G u w) :
    Adj G v w ∧ u ∈ neighbors G w ∧ degreeInto G (neighbors G v) u = codegree G v u :=
  ⟨hv,(mem_neighbors G w u).2 ((adj_symm G u w).1 hu),degree_into_neighborhood G v u⟩

end Erdos128Research.Clebsch.TrimmingCriterion
