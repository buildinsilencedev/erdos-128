import HereditaryBridge
import clebsch.SimpleGraphSparseBridge

open Finset
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.SimpleGraphSparseBridge
open OMA.R_Erdos128_erdos_128_R2

namespace Erdos128Release

variable {V : Type} [Fintype V]

/-- The energy of a uniform fractional fill outside an exact seed. -/
theorem infill_energy (G : SimpleGraph V) [LinearOrder V] [DecidableRel G.Adj]
    (A : Finset V) (t : ℝ) :
    let E := orderedEdges G
    let f : V → ℝ := fun x => if x ∈ A then 1 else t
    energy E f = (1-t)*((G.induce (A : Set V)).edgeSet.ncard : ℝ) +
      t*(G.edgeSet.ncard : ℝ) -
      t*(1-t)*((G.induce ((univ \ A : Finset V) : Set V)).edgeSet.ncard : ℝ) := by
  classical
  let E := orderedEdges G
  let C := univ \ A
  let iA : V × V → ℝ := fun e => if e.1 ∈ A ∧ e.2 ∈ A then 1 else 0
  let iC : V × V → ℝ := fun e => if e.1 ∈ C ∧ e.2 ∈ C then 1 else 0
  have hc (S : Finset V) :
      (∑ e ∈ E, (if e.1 ∈ S ∧ e.2 ∈ S then (1 : ℝ) else 0)) =
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← induced_ncard G S]
    rfl
  have he : E.card = G.edgeSet.ncard := by
    have hu := two_mul_induce_edgeSet_ncard G univ
    have hg : ∑ u : V, (univ.filter (G.Adj u)).card = 2 * G.edgeSet.ncard := by
      have h := G.sum_degrees_eq_twice_card_edges
      rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] at h
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using h
    rw [hg] at hu
    have he' := induced_ncard G (univ : Finset V)
    have hi : inducedEdges E univ = E := by
      simp [inducedEdges]
    change (inducedEdges E univ).card = _ at he'
    rw [hi] at he'
    omega
  change energy E (fun x => if x ∈ A then 1 else t) = _
  have hs :
      energy E (fun x => if x ∈ A then 1 else t) =
        ∑ e ∈ E, ((1-t)*iA e+t-t*(1-t)*iC e) := by
    unfold energy
    apply sum_congr rfl
    intro e _
    by_cases h1 : e.1 ∈ A <;> by_cases h2 : e.2 ∈ A <;>
      simp [iA, iC, C, h1, h2] <;> ring
  rw [hs, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  dsimp only [iA,iC,C]
  rw [hc, hc, sum_const, nsmul_eq_mul, he]
  ring

theorem subhalf_normalized (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hf : ¬ SparseFloorHalf G) (hn : 0 < Fintype.card V)
    (heven : 2*(Fintype.card V/2) = Fintype.card V)
    (A : Finset V) (hA : A.card ≤ Fintype.card V/2) :
    let n : ℝ := Fintype.card V
    let s := 1/2-(A.card : ℝ)/n
    let rho := 2*(G.edgeSet.ncard : ℝ)/n^2
    1/50-(rho-2/25)*s+2*s^2/25 < (G.induce (A : Set V)).edgeSet.ncard/n^2 := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let n : ℝ := Fintype.card V
  let s := 1/2-(A.card : ℝ)/n
  let rho := 2*(G.edgeSet.ncard : ℝ)/n^2
  let t := s/(1/2+s)
  let C := univ \ A
  let f : V → ℝ := fun x => if x ∈ A then 1 else t
  let q : ℝ := (G.induce (A : Set V)).edgeSet.ncard/n^2
  let c : ℝ := (G.induce (C : Set V)).edgeSet.ncard/n^2
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  have ha : 2*(A.card : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast (show 2*A.card ≤ Fintype.card V by omega)
  have hs : 0 ≤ s := by
    dsimp [s]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hnR]
    linarith
  have hden : 0 < 1/2+s := by linarith
  have ht0 : 0 ≤ t := div_nonneg hs hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hcCard : C.card = Fintype.card V - A.card := by
    simp [C, card_sdiff_of_subset (subset_univ A)]
  have hcR : (C.card : ℝ) = n-A.card := by
    rw [hcCard, Nat.cast_sub (card_le_univ A)]
  have hC : Fintype.card V/2 ≤ C.card := by rw [hcCard]; omega
  have hcS : (C.card : ℝ)/n - 1/2 = s := by
    dsimp [s]
    rw [hcR, sub_div, div_self hnR.ne']
    ring
  have hc := superhalf_normalized G ht hf hn heven C hC
  dsimp only at hc
  change 1/50+2*((C.card : ℝ)/n-1/2)/25+((C.card : ℝ)/n-1/2)^2/8 < c at hc
  rw [hcS] at hc
  have hfill : FractionalHalf f := by
    constructor
    · intro x
      by_cases h : x ∈ A <;> simp [f,h,ht0,ht1]
    · change (∑ x : V, f x) = n/2
      have he : (∑ x : V, f x) = (A.card : ℝ)+t*C.card := by
        have hp (x : V) : f x = (if x ∈ A then 1 else 0) + (if x ∈ C then t else 0) := by
          by_cases hx : x ∈ A <;> simp [f,C,hx]
        simp only [hp, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hA' : (univ.filter fun x => x ∈ A) = A := by ext x; simp
        have hC' : (univ.filter fun x => x ∈ C) = C := by ext x; simp
        rw [hA', hC']
        ring
      rw [he,hcR]
      have hcomp : n - (A.card : ℝ) = n*(1/2+s) := by
        dsimp [s]; field_simp [hnR.ne']; ring
      rw [hcomp]
      change (A.card : ℝ) + (s/(1/2+s))*(n*(1/2+s)) = n/2
      have ht : (s/(1/2+s))*(n*(1/2+s)) = n*s := by
        field_simp [hden.ne']
      rw [ht]
      dsimp [s]
      field_simp [hnR.ne']
      ring
  have hcost : n^2/50 < energy (orderedEdges G) f := by
    by_contra! he
    obtain ⟨S,hSc,hSe⟩ := transport_half G
      (round_fractional_half (orderedEdges G) (ordered G) hn f hfill he)
    exact hf ⟨S,hSc,by omega⟩
  have henergy : energy (orderedEdges G) f / n^2 =
      (1-t)*q+t*rho/2-t*(1-t)*c := by
    have h := infill_energy G A t
    dsimp only at h
    change energy (orderedEdges G) f = _ at h
    rw [h]
    dsimp [q,rho,c,C]
    ring
  have hf' : 1/50 < (1-t)*q+t*rho/2-t*(1-t)*c := by
    rw [← henergy, lt_div_iff₀ (pow_pos hnR 2)]
    linarith
  exact Erdos128Research.ThreeRootDensityScalars.complement_infill s q rho c hs hc hf'

end Erdos128Release
