import clebsch.AdaptiveEndpointGain

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.AdaptiveEndpointGain

namespace Erdos128Research.Clebsch.FractionalFloorScale

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

/-- Uniform scaling to the floor preserves the exact quadratic scaling
factor in the integer rounding bound. -/
theorem round_scaled (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (f : V → ℝ) (hf : FractionalHalf f) :
    let m := N/2
    let s := 2*(m : ℝ)/(N : ℝ)
    ∃ S : Finset V, S.card=m ∧
      ((inducedEdges G S).card : ℝ) ≤ s^2*energy G f := by
  let m := N/2
  let s := 2*(m : ℝ)/(N : ℝ)
  have : Nonempty V := Fintype.card_pos_iff.mp hN
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    apply (div_le_one hnR).2
    exact_mod_cast (show 2*m ≤ N by dsimp [m]; omega)
  let y := fun v => s*f v
  have hy : Feasible (fun _ : V => (1 : ℕ)) y m := by
    constructor
    · intro v
      exact ⟨mul_nonneg hs0 (hf.1 v).1,
        by simpa only [Nat.cast_one,mul_one] using mul_le_mul hs1 (hf.1 v).2 (hf.1 v).1 zero_le_one⟩
    · simp only [y,← Finset.mul_sum,hf.2,s]
      field_simp
  have hloop : ∀ e ∈ G, e.1 ≠ e.2 := fun e he => (hG e he).ne
  obtain ⟨k,hk,hkm,hbound⟩ := integral_saturate G hloop (fun _ : V => 1) m hy
  let S := Finset.univ.filter (fun v => k v=1)
  have h01 (v : V) : k v=0 ∨ k v=1 := by have := hk v; omega
  have hC : S.card=∑ v,k v := by
    calc
      _ = ∑ _v ∈ S,(1 : ℕ) := by simp
      _ = ∑ v, if k v=1 then 1 else 0 := by simp [S]
      _ = _ := Finset.sum_congr rfl fun v _ => by rcases h01 v with h|h <;> simp [h]
  have hI : indicator S = fun v => (k v : ℝ) := by
    funext v
    rcases h01 v with h|h <;> simp [S,indicator,h]
  have hd : ((inducedEdges G S).card : ℝ)=energy G (fun v => (k v : ℝ)) := by
    rw [← SmallOrderGreedy.inside_card,inside,hI]
  have hScale : energy G y=s^2*energy G f := by
    unfold energy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by dsimp [y]; ring
  exact ⟨S,hC.trans hkm,hd.trans_le (hbound.trans_eq hScale)⟩

/-- A half with scaled cost below the first forbidden integer edge
count gives a sparse floor-half. -/
theorem sparse_half_of_scaled_cost (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (f : V → ℝ) (hf : FractionalHalf f)
    (hcost : (2*((N/2 : ℕ) : ℝ)/(N : ℝ))^2*energy G f < ((N^2/50+1 : ℕ) : ℝ)) :
    ∃ S : Finset V, S.card=N/2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  obtain ⟨S,hS,hE⟩ := round_scaled G hG hN f hf
  refine ⟨S,hS,?_⟩
  have hb : (inducedEdges G S).card < N^2/50+1 := by exact_mod_cast hE.trans_lt hcost
  have hc : 50*(inducedEdges G S).card ≤ N^2 := by omega
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<50)).2
  rw [mul_comm]
  exact_mod_cast hc

/-- Every fractional half of a counterexample clears the scaled
integer cutoff. -/
theorem scaled_cost_of_counterexample (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (hbad : Counterexample G) (f : V → ℝ) (hf : FractionalHalf f) :
    ((N^2/50+1 : ℕ) : ℝ) ≤ (2*((N/2 : ℕ) : ℝ)/(N : ℝ))^2*energy G f := by
  exact le_of_not_gt (fun h => hbad (sparse_half_of_scaled_cost G hG hN f hf h))

end Erdos128Research.Clebsch.FractionalFloorScale
