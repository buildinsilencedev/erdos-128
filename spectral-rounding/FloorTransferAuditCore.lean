import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Targets
import clebsch.FractionalFloorScale
import clebsch.SimpleGraphSparseBridge

namespace Erdos128Audit

open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.FractionalFloorScale
open Erdos128Research.Clebsch.SimpleGraphSparseBridge

/-- Exact floor-half transfer with the stronger odd-order quadratic factor.
The energy on increasing ordered pairs counts each unordered edge once. -/
theorem floorHalf_of_fractionalHalf {X : Type*} [Fintype X] [LinearOrder X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (hn : 0 < Fintype.card X)
    (f : X → ℝ) (hf : FractionalHalf f) :
    ∃ S : Set X, S.ncard = Fintype.card X / 2 ∧
      ((G.induce S).edgeSet.ncard : ℝ) ≤
        (2 * ((Fintype.card X / 2 : ℕ) : ℝ) / (Fintype.card X : ℝ))^2 *
          energy (orderedEdges G) f := by
  obtain ⟨T, hT, hcost⟩ := round_scaled (orderedEdges G) (ordered G) hn f hf
  rw [induced_ncard G] at hcost
  exact ⟨(T : Set X), by simpa only [Set.ncard_coe_finset] using hT, hcost⟩

/-- The first forbidden integer threshold preserves the exact budget on both parities. -/
theorem sparseFloorHalf_of_scaled_cost {X : Type*} [Fintype X] [LinearOrder X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (hn : 0 < Fintype.card X)
    (f : X → ℝ) (hf : FractionalHalf f)
    (hcost : (2 * ((Fintype.card X / 2 : ℕ) : ℝ) / (Fintype.card X : ℝ))^2 *
      energy (orderedEdges G) f < ((Fintype.card X ^ 2 / 50 + 1 : ℕ) : ℝ)) :
    Erdos128Release.SparseFloorHalf G := by
  obtain ⟨S, hS, hEdges⟩ := floorHalf_of_fractionalHalf G hn f hf
  have hNat : (G.induce S).edgeSet.ncard < Fintype.card X ^ 2 / 50 + 1 := by
    exact_mod_cast (hEdges.trans_lt hcost)
  exact ⟨S, hS, by omega⟩

/-- Fractional-half infimum with the original uniform vertex measure. -/
noncomputable def uniformHalfInf {X : Type*} [Fintype X] [LinearOrder X]
    (G : SimpleGraph X) [DecidableRel G.Adj] : ℝ :=
  sInf {c : ℝ | ∃ f : X → ℝ, FractionalHalf f ∧
    energy (orderedEdges G) f / (Fintype.card X : ℝ)^2 = c}

/-- Taking an infimum retains the exact scale and unordered edge count. -/
theorem floorHalf_of_uniformHalfInf {X : Type*} [Fintype X] [LinearOrder X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (hn : 0 < Fintype.card X) :
    ∃ S : Set X, S.ncard = Fintype.card X / 2 ∧
      ((G.induce S).edgeSet.ncard : ℝ) ≤
        (2 * ((Fintype.card X / 2 : ℕ) : ℝ))^2 * uniformHalfInf G := by
  classical
  let n : ℝ := Fintype.card X
  let m : ℕ := Fintype.card X / 2
  let a : ℝ := (2*(m : ℝ))^2
  let cost (f : X → ℝ) := energy (orderedEdges G) f / n^2
  let E (k : ℕ) : Prop := ∃ S : Set X, S.ncard = m ∧ (G.induce S).edgeSet.ncard = k
  let f₀ : X → ℝ := fun _ => 1/2
  have hf₀ : FractionalHalf f₀ := by
    refine ⟨fun _ => by norm_num [f₀], ?_⟩
    simp [f₀, nsmul_eq_mul, div_eq_mul_inv]
  have hE : ∃ k, E k := by
    obtain ⟨S, hs, _⟩ := floorHalf_of_fractionalHalf G hn f₀ hf₀
    exact ⟨_, S, hs, rfl⟩
  obtain ⟨S, hS, hEdges⟩ := Nat.find_spec hE
  refine ⟨S, hS, ?_⟩
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hbest (f : X → ℝ) (hf : FractionalHalf f) :
      ((G.induce S).edgeSet.ncard : ℝ) ≤ a * cost f := by
    obtain ⟨T, hT, hTedge⟩ := floorHalf_of_fractionalHalf G hn f hf
    have hNat : (G.induce S).edgeSet.ncard ≤ (G.induce T).edgeSet.ncard := by
      rw [hEdges]
      exact Nat.find_min' hE ⟨T, hT, rfl⟩
    have hScale : (2*(m : ℝ)/n)^2 * energy (orderedEdges G) f = a * cost f := by
      dsimp [a,cost]
      field_simp
    change ((G.induce T).edgeSet.ncard : ℝ) ≤
      (2*(m : ℝ)/n)^2 * energy (orderedEdges G) f at hTedge
    rw [hScale] at hTedge
    exact (show ((G.induce S).edgeSet.ncard : ℝ) ≤ (G.induce T).edgeSet.ncard by
      exact_mod_cast hNat).trans hTedge
  change ((G.induce S).edgeSet.ncard : ℝ) ≤ a * uniformHalfInf G
  by_cases hz : a = 0
  · simpa [hz] using hbest f₀ hf₀
  have ha : 0 < a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  rw [mul_comm a]
  apply (div_le_iff₀ ha).mp
  unfold uniformHalfInf
  apply le_csInf
  · exact ⟨cost f₀, f₀, hf₀, rfl⟩
  · rintro c ⟨f, hf, rfl⟩
    exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hbest f hf)

/-- Exact unordered floor-half statement from the uniform fractional optimum. -/
theorem sparseFloorHalf_of_uniformHalfInf_le {X : Type*} [Fintype X] [LinearOrder X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (hn : 0 < Fintype.card X)
    (hβ : uniformHalfInf G ≤ 1/50) : Erdos128Release.SparseFloorHalf G := by
  obtain ⟨S, hS, hcost⟩ := floorHalf_of_uniformHalfInf G hn
  let n : ℕ := Fintype.card X
  let m : ℕ := n/2
  have hm : (2 : ℝ) * m ≤ n := by
    exact_mod_cast (show 2*m ≤ n by dsimp [m]; omega)
  have hsq : ((2 : ℝ)*m)^2 ≤ (n : ℝ)^2 := by gcongr
  have hp := hcost.trans (mul_le_mul_of_nonneg_left hβ (sq_nonneg _))
  have hEdge : (50 : ℝ) * ((G.induce S).edgeSet.ncard : ℝ) ≤ (n : ℝ)^2 := by
    change ((G.induce S).edgeSet.ncard : ℝ) ≤ (2*(m : ℝ))^2*(1/50) at hp
    linarith only [hp, hsq]
  have hNat : 50*(G.induce S).edgeSet.ncard ≤ n^2 := by exact_mod_cast hEdge
  change 50*(G.induce S).edgeSet.ncard ≤ Fintype.card X^2 at hNat
  exact ⟨S, hS, by omega⟩

end Erdos128Audit
