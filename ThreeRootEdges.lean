import R2Hereditary
import ThreeRootCounting

open Finset
open OMA.R_Erdos128_erdos_128_R2

namespace Erdos128Release

variable {V : Type} [Fintype V]

noncomputable def arcs (G : SimpleGraph V) : Finset (V × V) :=
  ways (fun e => G.Adj e.1 e.2)

theorem sum_missed_twice_edges (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    (∑ r : Roots V, 2 * (G.induce (missed G r : Set V)).edgeSet.ncard) =
      ∑ e ∈ arcs G, (Fintype.card V -
        ((ways (G.Adj e.1)).card + (ways (G.Adj e.2)).card))^3 := by
  classical
  have h (r : Roots V) :
      2 * (G.induce (missed G r : Set V)).edgeSet.ncard =
      ∑ e ∈ arcs G, if e.1 ∈ missed G r ∧ e.2 ∈ missed G r then 1 else 0 := by
    rw [two_mul_induce_edgeSet_ncard]
    simp only [arcs, ways, sum_filter, Fintype.sum_prod_type]
    calc
      _ = ∑ x : V, if x ∈ missed G r then (missed G r).filter (G.Adj x) |>.card else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ missed G r
        · simp only [hx, ite_true, true_and]
          -- Count via indicators, using the same predicate on both sides.
          have hc : (#(filter (G.Adj x) (missed G r)) : ℕ) =
              ∑ y ∈ missed G r, if G.Adj x y then 1 else 0 := by
            simp [sum_filter]
          rw [hc]
          have hstep : (∑ y ∈ missed G r, if G.Adj x y then (1 : ℕ) else 0) =
              ∑ y : V, if y ∈ missed G r then (if G.Adj x y then 1 else 0) else 0 := by
            conv_rhs => rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          rw [hstep]
          apply sum_congr rfl
          intro y _
          by_cases hy : y ∈ missed G r <;> by_cases ha : G.Adj x y <;> simp [hy, ha]
        · simp [hx]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter]
  simp only [sum_const, smul_eq_mul, mul_one]
  have ha : G.Adj e.1 e.2 := by simpa [arcs, ways] using he
  convert edge_survival_count G ht ha using 2
  ext r
  simp [ways]

theorem sum_ways_adj (G : SimpleGraph V) :
    (∑ x : V, (ways (G.Adj x)).card) = 2 * G.edgeSet.ncard := by
  classical
  have he : G.edgeSet.ncard = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [he, ← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  simp [ways, SimpleGraph.degree, SimpleGraph.neighborFinset]

theorem arc_sum_left (G : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ arcs G, f e.1 = ∑ x : V, ((ways (G.Adj x)).card : ℝ) * f x := by
  classical
  simp only [arcs, ways, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem arc_sum_right (G : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ arcs G, f e.2 = ∑ x : V, ((ways (G.Adj x)).card : ℝ) * f x := by
  classical
  calc
    _ = ∑ e ∈ arcs G, f e.1 := by
      simp only [arcs, ways, sum_filter, Fintype.sum_prod_type]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [G.adj_comm]
    _ = _ := arc_sum_left G f

end Erdos128Release
