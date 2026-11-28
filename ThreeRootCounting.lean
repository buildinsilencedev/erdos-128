import ThreeRootDensityScalars
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset

namespace Erdos128Release

variable {V : Type*} [Fintype V]

abbrev Roots (V : Type*) := V × V × V

/-- Positions are independent, and repeated values are included. -/
def misses (G : SimpleGraph V) (r : Roots V) (x : V) : Prop :=
  ¬G.Adj x r.1 ∧ ¬G.Adj x r.2.1 ∧ ¬G.Adj x r.2.2

noncomputable def missed (G : SimpleGraph V) (r : Roots V) : Finset V := by
  classical
  exact univ.filter (misses G r)

noncomputable def ways (p : V → Prop) : Finset V := by
  classical
  exact univ.filter p

theorem count_cube (p : V → Prop) :
    (ways (fun r : Roots V => p r.1 ∧ p r.2.1 ∧ p r.2.2)).card = (ways p).card ^ 3 := by
  classical
  have h : ways (fun r : Roots V => p r.1 ∧ p r.2.1 ∧ p r.2.2) =
      (ways p) ×ˢ ((ways p) ×ˢ (ways p)) := by
    ext r
    simp [ways]
  rw [h, Finset.card_product, Finset.card_product]
  ring

theorem single_survival_count (G : SimpleGraph V) (x : V) :
    (ways (fun r : Roots V => x ∈ missed G r)).card =
      (Fintype.card V - (ways (G.Adj x)).card)^3 := by
  classical
  have h : ways (fun r : Roots V => x ∈ missed G r) =
      ways (fun r : Roots V => (¬G.Adj x r.1) ∧ (¬G.Adj x r.2.1) ∧ (¬G.Adj x r.2.2)) := by
    ext r
    simp [ways, missed, misses]
  rw [h, count_cube (fun z => ¬G.Adj x z)]
  have he : ways (fun z => ¬G.Adj x z) = univ \ ways (G.Adj x) := by
    ext z
    simp [ways]
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ]

omit [Fintype V] in
theorem common_neighbor_impossible (G : SimpleGraph V) (ht : G.CliqueFree 3)
    {x y z : V} (hxy : G.Adj x y) (hx : G.Adj x z) (hy : G.Adj y z) : False := by
  classical
  exact ht {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hx,hy⟩)

theorem edge_survival_count (G : SimpleGraph V) (ht : G.CliqueFree 3)
    {x y : V} (hxy : G.Adj x y) :
    (ways (fun r : Roots V => x ∈ missed G r ∧ y ∈ missed G r)).card =
      (Fintype.card V - ((ways (G.Adj x)).card + (ways (G.Adj y)).card))^3 := by
  classical
  let p := fun z => ¬G.Adj x z ∧ ¬G.Adj y z
  have h : ways (fun r : Roots V => x ∈ missed G r ∧ y ∈ missed G r) =
      ways (fun r : Roots V => p r.1 ∧ p r.2.1 ∧ p r.2.2) := by
    ext r
    simp only [ways, mem_filter, mem_univ, true_and, missed, misses, p]
    tauto
  rw [h, count_cube]
  have he : ways p = univ \ (ways (G.Adj x) ∪ ways (G.Adj y)) := by
    ext z
    simp [ways, p, not_or]
  have hd : Disjoint (ways (G.Adj x)) (ways (G.Adj y)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact common_neighbor_impossible G ht hxy
      (by simpa [ways] using ha) (by simpa [ways] using hb)
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hd]

/-- Exact reversal of the incidence sum, allowing every possible root triple. -/
theorem sum_missed_card (G : SimpleGraph V) :
    (∑ r : Roots V, (missed G r).card) =
      ∑ x : V, (Fintype.card V - (ways (G.Adj x)).card)^3 := by
  classical
  calc
    _ = ∑ r : Roots V, ∑ x : V, if x ∈ missed G r then 1 else 0 := by
      apply sum_congr rfl
      intro r _
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [filter_mem_eq_inter, univ_inter]
    _ = ∑ x : V, ∑ r : Roots V, if x ∈ missed G r then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      convert single_survival_count G x using 2
      ext r
      simp [ways]

end Erdos128Release
