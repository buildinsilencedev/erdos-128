import ThreeRootEdges

open Finset
open Erdos128Research.ThreeRootDensityScalars

namespace Erdos128Release

variable {V : Type} [Fintype V]

noncomputable def degreeRate (G : SimpleGraph V) (x : V) : ℝ :=
  (ways (G.Adj x)).card / (Fintype.card V : ℝ)

noncomputable def price (G : SimpleGraph V) (A : Finset V) : ℝ :=
  (G.induce (A : Set V)).edgeSet.ncard / (Fintype.card V : ℝ)^2 -
    (12/125)*((A.card : ℝ)/(Fintype.card V : ℝ)-1/2)

theorem root_estimate (G : SimpleGraph V) (ht : G.CliqueFree 3) (hn : 0 < Fintype.card V) :
    (∑ r : Roots V, price G (missed G r)) / (Fintype.card V : ℝ)^3 ≤
      6/125+(∑ x : V, phi (degreeRate G x))/(Fintype.card V : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hnp : 0 < n := by dsimp [n]; exact_mod_cast hn
  let d := degreeRate G
  have hnroot : (Fintype.card (Roots V) : ℝ) = n^3 := by
    simp [Roots, n, Fintype.card_prod]
    ring
  have hE :
      (∑ r : Roots V, ((G.induce (missed G r : Set V)).edgeSet.ncard : ℝ)) =
      n^3 * (∑ e ∈ arcs G, (1-d e.1-d e.2)^3) / 2 := by
    have hraw := sum_missed_twice_edges G ht
    have hcast :
        (∑ r : Roots V, (2:ℝ) * ((G.induce (missed G r : Set V)).edgeSet.ncard : ℝ)) =
          ∑ e ∈ arcs G, ((Fintype.card V -
            ((ways (G.Adj e.1)).card + (ways (G.Adj e.2)).card) : ℕ) : ℝ)^3 := by
      exact_mod_cast hraw
    rw [← mul_sum] at hcast
    have hs : (∑ e ∈ arcs G, ((Fintype.card V -
          ((ways (G.Adj e.1)).card + (ways (G.Adj e.2)).card) : ℕ) : ℝ)^3) =
        n^3 * ∑ e ∈ arcs G, (1-d e.1-d e.2)^3 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e he
      have hxy : G.Adj e.1 e.2 := by simpa [arcs, ways] using he
      have hdis : Disjoint (ways (G.Adj e.1)) (ways (G.Adj e.2)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact common_neighbor_impossible G ht hxy
          (by simpa [ways] using hz1) (by simpa [ways] using hz2)
      have hle : (ways (G.Adj e.1)).card + (ways (G.Adj e.2)).card ≤ Fintype.card V := by
        rw [← card_union_of_disjoint hdis]
        exact card_le_univ _
      rw [Nat.cast_sub hle, Nat.cast_add]
      dsimp [d, degreeRate, n] at *
      field_simp
      <;> ring
    rw [hs] at hcast
    linarith
  have hM :
      (∑ r : Roots V, ((missed G r).card : ℝ)) =
        n^3 * ∑ x : V, (1-d x)^3 := by
    have hcast :
        (∑ r : Roots V, ((missed G r).card : ℝ)) =
          ∑ x : V, ((Fintype.card V - (ways (G.Adj x)).card : ℕ) : ℝ)^3 := by
      exact_mod_cast sum_missed_card G
    rw [hcast, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Nat.cast_sub (card_le_univ (ways (G.Adj x)))]
    dsimp [d, degreeRate, n] at *
    field_simp
  have hmid :
      (∑ e ∈ arcs G, (1-d e.1-d e.2)^3) ≤
        ∑ x : V, ((ways (G.Adj x)).card : ℝ)*(1-2*d x)^3 := by
    calc
      _ ≤ ∑ e ∈ arcs G, ((1-2*d e.1)^3+(1-2*d e.2)^3)/2 := by
        apply sum_le_sum
        intro e he
        apply edge_midpoint
        have hxy : G.Adj e.1 e.2 := by simpa [arcs, ways] using he
        have hdis : Disjoint (ways (G.Adj e.1)) (ways (G.Adj e.2)) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact common_neighbor_impossible G ht hxy
            (by simpa [ways] using hz1) (by simpa [ways] using hz2)
        have hle : (ways (G.Adj e.1)).card + (ways (G.Adj e.2)).card ≤ Fintype.card V := by
          rw [← card_union_of_disjoint hdis]
          exact card_le_univ _
        change _ / n + _ / n ≤ 1
        rw [← add_div, div_le_iff₀ hnp, one_mul]
        dsimp [n]
        exact_mod_cast hle
      _ = _ := by
        simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
        rw [arc_sum_left G (fun x => (1-2*d x)^3), arc_sum_right G (fun x => (1-2*d x)^3)]
        ring
  have hd (x : V) : ((ways (G.Adj x)).card : ℝ) = n * d x := by
    dsimp [n, d, degreeRate] at *
    field_simp
  have hupper :
      (∑ r : Roots V, ((G.induce (missed G r : Set V)).edgeSet.ncard : ℝ)) ≤
      n^4 * (∑ x : V, d x*(1-2*d x)^3) / 2 := by
    rw [hE]
    have hs :
        (∑ x : V, ((ways (G.Adj x)).card : ℝ)*(1-2*d x)^3) =
        n*(∑ x : V, d x*(1-2*d x)^3) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [hd]
      ring
    rw [hs] at hmid
    have hm := mul_le_mul_of_nonneg_left hmid (show 0 ≤ n^3/2 by positivity)
    convert hm using 1 <;> ring
  change (∑ r : Roots V, price G (missed G r))/n^3 ≤
    6/125 + (∑ x : V, phi (d x))/n
  simp only [price, div_eq_mul_inv, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, nsmul_eq_mul, card_univ]
  simp only [one_mul]
  rw [hnroot, hM]
  have hsphi : (∑ x : V, phi (d x)) =
      (∑ x : V, d x*(1-2*d x)^3)/2-(12/125)*(∑ x : V, (1-d x)^3) := by
    simp only [phi, div_eq_mul_inv, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [hsphi]
  calc
    _ ≤ (n^4 * (∑ x : V, d x*(1-2*d x)^3) / 2 * (n^2)⁻¹ -
        (12/125)*(n^3*(∑ x : V, (1-d x)^3)*n⁻¹ - n^3*(1/2))) * (n^3)⁻¹ := by
      have hb := mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hupper (show 0 ≤ (n^2)⁻¹ by positivity))
          ((12/125)*(n^3*(∑ x : V, (1-d x)^3)*n⁻¹ - n^3*(1/2))))
        (show 0 ≤ (n^3)⁻¹ by positivity)
      simpa only [div_eq_mul_inv, one_mul] using hb
    _ = _ := by
      dsimp [n] at *
      field_simp [hnp.ne']
      ring

end Erdos128Release
