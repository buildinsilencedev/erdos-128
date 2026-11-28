import clebsch.FiniteSubsetMean

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier

namespace Erdos128Research.Clebsch.TwoPoolCompletion

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem add_independent_cost (G : Finset (V × V)) (hG : Ordered G)
    (S T : Finset V) (hd : Disjoint S T) (hi : Independent G T) :
    ((inducedEdges G (S ∪ T)).card : ℝ) =
      (inducedEdges G S).card + cross G S T := by
  have f : selection S T ∅ 0 = indicator (S ∪ T) := by
    funext y
    by_cases hy : y ∈ S
    · have hn : y ∉ T := fun h => (Finset.disjoint_left.mp hd) hy h
      simp [selection, indicator, hy, hn]
    · by_cases ht : y ∈ T <;> simp [selection, indicator, hy, ht]
  have he := selection_energy G hG S T ∅ 0
  rw [f, ← inside, inside_independent G hG T hi] at he
  simpa only [SmallOrderGreedy.inside_card, add_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0)] using he

omit [Fintype V] in
private theorem cross_union (G : Finset (V × V)) {S T : Finset V} (hd : Disjoint S T)
    (U : Finset V) : cross G (S ∪ T) U = cross G S U + cross G T U := by
  simp only [cross, degreeInto, Finset.sum_union hd, Finset.sum_add_distrib]

/-- Fix a seed and add prescribed numbers of vertices from two disjoint independent
sets. The mixed term accounts for edges between the two pools. Empty pools are allowed. -/
theorem exists_completion (G : Finset (V × V)) (hG : Ordered G)
    (S A B : Finset V) (hSA : Disjoint S A) (hSB : Disjoint S B) (hAB : Disjoint A B)
    (hiA : Independent G A) (hiB : Independent G B) (r s : ℕ)
    (hr : r ≤ A.card) (hs : s ≤ B.card) :
    ∃ (X Y : Finset V), X ⊆ A ∧ Y ⊆ B ∧ X.card = r ∧ Y.card = s ∧
      ((S ∪ X) ∪ Y).card = S.card + r + s ∧
      ((inducedEdges G ((S ∪ X) ∪ Y)).card : ℝ) ≤
        (inducedEdges G S).card + (r : ℝ) / A.card * cross G S A +
          (s : ℝ) / B.card * cross G S B +
          ((r : ℝ) / A.card) * ((s : ℝ) / B.card) * cross G A B := by
  let α := (r : ℝ) / A.card
  let β := (s : ℝ) / B.card
  obtain ⟨X, hXA, hX, hx⟩ := FiniteSubsetMean.exists_subset_sum_le A r hr
    (fun v => degreeInto G S v + β * degreeInto G B v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hx
  change cross G S X + β * cross G B X ≤ α * (cross G S A + β * cross G B A) at hx
  have hx' : cross G S X + β * cross G X B ≤ α * (cross G S A + β * cross G A B) := by
    simpa only [cross_symm G B X, cross_symm G B A] using hx
  obtain ⟨Y, hYB, hY, hy⟩ := FiniteSubsetMean.exists_subset_sum_le B s hs
    (degreeInto G (S ∪ X))
  change cross G (S ∪ X) Y ≤ β * cross G (S ∪ X) B at hy
  have hSX : Disjoint S X := hSA.mono_right hXA
  have hSXY : Disjoint (S ∪ X) Y := Finset.disjoint_union_left.mpr
    ⟨hSB.mono_right hYB, hAB.mono hXA hYB⟩
  have hix : Independent G X := fun a ha b hb => hiA a (hXA ha) b (hXA hb)
  have hiy : Independent G Y := fun a ha b hb => hiB a (hYB ha) b (hYB hb)
  refine ⟨X,Y,hXA,hYB,hX,hY,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hSXY, Finset.card_union_of_disjoint hSX, hX, hY]
  · rw [add_independent_cost G hG _ _ hSXY hiy, add_independent_cost G hG _ _ hSX hix]
    simp only [cross_union G hSX] at hy ⊢
    change _ ≤ (inducedEdges G S).card + α * cross G S A +
      β * cross G S B + α * β * cross G A B
    nlinarith only [hx', hy]

end Erdos128Research.Clebsch.TwoPoolCompletion
