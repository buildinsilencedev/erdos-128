import clebsch.SmallOrderGreedy

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.NeighborhoodTrimming

variable {V : Type*} [Fintype V] [LinearOrder V]

def trimmed (G : Finset (V × V)) (u v : V) (R C : Finset V) : Finset V :=
  (neighbors G u \ R) ∪ (neighbors G v \ C)

omit [Fintype V] in
theorem cross_delete_right (G : Finset (V × V)) (A B C : Finset V) (hC : C ⊆ B) :
    cross G A (B \ C) = cross G A B - cross G A C := by
  have hs := Finset.sum_sdiff (f := degreeInto G A) hC
  unfold cross
  linarith only [hs]

theorem cross_delete_left (G : Finset (V × V)) (A B R : Finset V) (hR : R ⊆ A) :
    cross G (A \ R) B = cross G A B - cross G R B := by
  rw [cross_symm G (A \ R) B,cross_delete_right G B A R hR,
    cross_symm G B A,cross_symm G B R]

theorem degree_into_neighborhood (G : Finset (V × V)) (v x : V) :
    degreeInto G (neighbors G v) x = codegree G v x := by
  rw [degree_card]
  unfold codegree
  have hs : (neighbors G v).filter (Adj G x) = common G v x := by
    ext w
    simp [neighbors,common]
  rw [hs]

private theorem cross_inside (G : Finset (V × V)) (hG : Ordered G) (A B : Finset V)
    (hA : Independent G A) (hB : Independent G B) (hd : Disjoint A B) :
    inside G (A ∪ B) = cross G A B := by
  have hf : selection A B ∅ 0 = indicator (A ∪ B) := by
    funext v
    by_cases ha : v ∈ A
    · have hb : v ∉ B := fun h => (Finset.disjoint_left.mp hd) ha h
      simp [selection,indicator,ha,hb]
    · by_cases hb : v ∈ B <;> simp [selection,indicator,ha,hb]
  have he := selection_energy G hG A B ∅ 0
  rw [hf, ← inside,inside_independent G hG A hA,inside_independent G hG B hB] at he
  simpa using he

theorem trimmed_card (G : Finset (V × V)) (htri : TriangleFree G) (u v : V)
    (huv : Adj G u v) (R C : Finset V)
    (hR : R ⊆ neighbors G u) (hC : C ⊆ neighbors G v) :
    (trimmed G u v R C).card =
      ((neighbors G u).card-R.card)+((neighbors G v).card-C.card) := by
  have hd := adjacent_disjoint G htri u v huv
  have hh : Disjoint (neighbors G u \ R) (neighbors G v \ C) :=
    hd.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [trimmed,Finset.card_union_of_disjoint hh,
    Finset.card_sdiff_of_subset hR,Finset.card_sdiff_of_subset hC]

theorem trimmed_energy (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) (huv : Adj G u v) (R C : Finset V)
    (hR : R ⊆ neighbors G u) (hC : C ⊆ neighbors G v) :
    ((inducedEdges G (trimmed G u v R C)).card : ℝ) =
      cross G (neighbors G u) (neighbors G v) -
        (∑ x ∈ R, codegree G v x) - (∑ y ∈ C, codegree G u y) + cross G R C := by
  let A := neighbors G u
  let B := neighbors G v
  have hA : Independent G (A \ R) := fun x hx y hy =>
    neighbors_independent G htri u x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hB : Independent G (B \ C) := fun x hx y hy =>
    neighbors_independent G htri v x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hd : Disjoint (A \ R) (B \ C) :=
    (adjacent_disjoint G htri u v huv).mono Finset.sdiff_subset Finset.sdiff_subset
  have heR : cross G R B = ∑ x ∈ R, codegree G v x := by
    rw [cross_symm G R B]
    unfold cross
    exact Finset.sum_congr rfl (fun x _ => degree_into_neighborhood G v x)
  have heC : cross G A C = ∑ y ∈ C, codegree G u y :=
    Finset.sum_congr rfl (fun y _ => degree_into_neighborhood G u y)
  rw [← SmallOrderGreedy.inside_card,trimmed,cross_inside G hG _ _ hA hB hd]
  change cross G (A \ R) (B \ C) = cross G A B - _ - _ + _
  rw [cross_delete_left G A (B \ C) R hR,cross_delete_right G A B C hC,
    cross_delete_right G R B C hC,heR,heC]
  ring

theorem trimmed_upper (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) (huv : Adj G u v) (R C : Finset V)
    (hR : R ⊆ neighbors G u) (hC : C ⊆ neighbors G v) :
    ((inducedEdges G (trimmed G u v R C)).card : ℝ) ≤
      cross G (neighbors G u) (neighbors G v) -
        (∑ x ∈ R, codegree G v x) - (∑ y ∈ C, codegree G u y) + (R.card : ℝ)*C.card := by
  rw [trimmed_energy G hG htri u v huv R C hR hC]
  have h : cross G R C ≤ (R.card:ℝ)*C.card := by
    unfold cross
    calc
      _ ≤ ∑ _y ∈ C, (R.card : ℝ) := Finset.sum_le_sum fun y _ => (degree_bounds G R y).2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  exact add_le_add le_rfl h

end Erdos128Research.Clebsch.NeighborhoodTrimming
