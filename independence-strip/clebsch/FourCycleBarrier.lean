import clebsch.OffDiagonalCodegree

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.IndependenceBarrier

namespace Erdos128Research.Clebsch.FourCycleBarrier

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

/-- In an ordered simple graph, two distinct common neighbors of two
distinct vertices give a four-cycle, and conversely. -/
def NoFour (G : Finset (V × V)) : Prop :=
  ∀ u v, u ≠ v → (common G u v).card ≤ 1

theorem moments_of_noFour (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hfour : NoFour G) :
    D₂ G ≤ (N : ℝ)*((N : ℝ)-1) ∧ H₄ G = 2*D₂ G-2*G.card := by
  let S := OffDiagonalCodegree.pairs G
  have h (p : V × V) (hp : p ∈ S) :
      codegree G p.1 p.2 ≤ 1 ∧ (codegree G p.1 p.2)^2 = codegree G p.1 p.2 := by
    have hd : p.1 ≠ p.2 := by
      intro he
      apply (Finset.mem_sdiff.mp hp).2
      apply Finset.mem_image.mpr
      exact ⟨p.1,Finset.mem_univ _, Prod.ext rfl he⟩
    have hcard := hfour p.1 p.2 hd
    have hx : (common G p.1 p.2).card = 0 ∨ (common G p.1 p.2).card = 1 := by omega
    refine ⟨by unfold codegree; exact_mod_cast hcard,?_⟩
    unfold codegree
    rcases hx with h0 | h1 <;> simp_all
  have hs : (∑ p ∈ S, codegree G p.1 p.2) ≤ (S.card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := S) (fun p hp => (h p hp).1))
  have he : (∑ p ∈ S, (codegree G p.1 p.2)^2) = ∑ p ∈ S, codegree G p.1 p.2 :=
    Finset.sum_congr rfl (fun p hp => (h p hp).2)
  change (∑ p ∈ OffDiagonalCodegree.pairs G, codegree G p.1 p.2) ≤
    ((OffDiagonalCodegree.pairs G).card : ℝ) at hs
  change (∑ p ∈ OffDiagonalCodegree.pairs G, (codegree G p.1 p.2)^2) =
    ∑ p ∈ OffDiagonalCodegree.pairs G, codegree G p.1 p.2 at he
  rw [OffDiagonalCodegree.first_moment G hG htri,OffDiagonalCodegree.pair_count G hG] at hs
  rw [OffDiagonalCodegree.second_moment G hG htri,OffDiagonalCodegree.first_moment G hG htri] at he
  exact ⟨by nlinarith only [hs], by linarith only [he]⟩

private theorem average_bounds (n m D : ℝ) (hn0 : 0 < n) (hm : 0 < m)
    (hDlo : 4*m^2 ≤ n*D) (hDhi : D ≤ n*(n-1))
    (hstrict : 25*(2*D-2*m)+4*m*n^2 < 50*m^2) :
    (2*m/n)^2 ≤ n-1 ∧ 4*n^2/25-2 < (n-4)*(2*m/n) := by
  let d := 2*m/n
  have hd : 0 < d := div_pos (by positivity) hn0
  have hdN : d*n = 2*m := div_mul_cancel₀ _ hn0.ne'
  have hDlo' : n*d^2 ≤ D := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc
      n*(n*d^2) = (d*n)^2 := by ring
      _ = 4*m^2 := by rw [hdN]; ring
      _ ≤ _ := hDlo
  have hd2 : d^2 ≤ n-1 :=
    le_of_mul_le_mul_left (hDlo'.trans hDhi) hn0
  have hs : 50*(n*d^2)-50*m+4*m*n^2 < 50*m^2 := by
    linarith only [hDlo',hstrict]
  have hm' : m = n*d/2 := by linarith only [hdN]
  rw [hm'] at hs
  have hprod : n*d*(4*n^2/25-2) < n*d*((n-4)*d) := by
    nlinarith only [hs]
  have hline : 4*n^2/25-2 < (n-4)*d := by
    by_contra! hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hh (mul_pos hn0 hd).le)) hprod
  exact ⟨hd2,hline⟩

/-- This algebraic contradiction holds for real orders from 29 onward. -/
theorem moment_contradiction (n m D : ℝ) (hn : 29 ≤ n) (hm : 0 < m)
    (hDlo : 4*m^2 ≤ n*D) (hDhi : D ≤ n*(n-1))
    (hstrict : 25*(2*D-2*m)+4*m*n^2 < 50*m^2) : False := by
  have hn0 : 0 < n := by linarith only [hn]
  let d := 2*m/n
  obtain ⟨hd2,hline⟩ := average_bounds n m D hn0 hm hDlo hDhi hstrict
  change d^2 ≤ n-1 at hd2
  change 4*n^2/25-2 < (n-4)*d at hline
  have htan : d ≤ (n+24)/10 := by nlinarith only [hd2,sq_nonneg (d-5)]
  have hub := mul_le_mul_of_nonneg_left htan (show 0 ≤ n-4 by linarith only [hn])
  have hgap : 0 ≤ 4*n^2/25-2-(n-4)*((n+24)/10) := by
    have ht : 0 ≤ n-29 := sub_nonneg.mpr hn
    rw [show 4*n^2/25-2-(n-4)*((n+24)/10) =
      (3*(n-29)^2+74*(n-29)+3)/50 by ring]
    positivity
  linarith only [hline,hub,hgap]

/-- Every ordered triangle-free graph with no four-cycle and at least
28 vertices has a sparse floor-half. Order 28 uses edge-count integrality. -/
theorem sparse_half (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hfour : NoFour G) (hn : 28 ≤ N) :
    ∃ T : Finset V, T.card = N/2 ∧ ((inducedEdges G T).card : ℝ) ≤ (N : ℝ)^2/50 := by
  by_contra! hbad
  have hb : Counterexample G := by
    rintro ⟨T,hT,hQ⟩
    exact (hbad T hT).not_ge hQ
  have hn0 : 0 < N := by omega
  have hm0 := edge_count_restriction G hG htri hn0 hb
  have hm : 0 < (G.card : ℝ) := by exact_mod_cast (show 0 < G.card by omega)
  have ⟨hDhi,hH⟩ := moments_of_noFour G hG htri hfour
  have hstrict := strict_codegree_barrier G hG htri hn0 hb
  rw [hH] at hstrict
  by_cases h29 : 29 ≤ N
  · exact moment_contradiction _ _ _ (by exact_mod_cast h29) hm
      (degree_moment G hG) hDhi hstrict
  · have h28 : N = 28 := by omega
    obtain ⟨hsq, hlin⟩ := average_bounds _ _ _ (by exact_mod_cast hn0) hm
      (degree_moment G hG) hDhi hstrict
    rw [h28] at hsq hlin
    norm_num at hsq hlin
    have h73real : (73 : ℝ) ≤ G.card := by
      have h72real : (72 : ℝ) < G.card := by linarith only [hlin]
      have h72 : 72 < G.card := by exact_mod_cast h72real
      exact_mod_cast (show 73 ≤ G.card by omega)
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 73) h73real 2
    nlinarith only [hsq,hp]

end Erdos128Research.Clebsch.FourCycleBarrier
