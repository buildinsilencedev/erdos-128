import clebsch.CodegreeBarrier

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.CodegreeBarrier

namespace Erdos128Research.Clebsch.OffDiagonalCodegree

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

def diagonal (V : Type*) [Fintype V] [DecidableEq V] : Finset (V × V) :=
  Finset.univ.image fun v => (v,v)

def pairs (G : Finset (V × V)) : Finset (V × V) :=
  nonadjacentPairs G \ diagonal V

omit [LinearOrder V] [Fintype V] in
private theorem diagonal_injective : Function.Injective (fun v : V => (v,v)) :=
  fun _ _ h => congrArg Prod.fst h

private theorem diagonal_subset (G : Finset (V × V)) (hG : Ordered G) :
    diagonal V ⊆ nonadjacentPairs G := by
  intro z hz
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
  exact diagonal_mem_nonadjacent G hG v

theorem pair_count (G : Finset (V × V)) (hG : Ordered G) :
    ((pairs G).card : ℝ) = (N : ℝ)^2 - N - 2*G.card := by
  have hs := diagonal_subset G hG
  have hd : (diagonal V).card = N := by
    rw [diagonal, Finset.card_image_of_injective _ diagonal_injective, Finset.card_univ]
  unfold pairs
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), hd]
  linarith only [nonadjacent_count G hG]

private theorem moment_split (G : Finset (V × V)) (hG : Ordered G)
    (f : V × V → ℝ) (hz : ∀ p, Adj G p.1 p.2 → f p = 0) :
    (∑ p ∈ pairs G, f p) + (∑ v, f (v,v)) = ∑ p, f p := by
  have hd : (∑ p ∈ diagonal V, f p) = ∑ v, f (v,v) :=
    Finset.sum_image diagonal_injective.injOn
  rw [← hd, pairs, Finset.sum_sdiff (diagonal_subset G hG)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  exact hz p (by simpa [nonadjacentPairs] using hp)

theorem first_moment (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G) :
    (∑ p ∈ pairs G, codegree G p.1 p.2) = D₂ G - 2*G.card := by
  have hs := moment_split G hG (fun p => codegree G p.1 p.2)
    (fun _ h => codegree_zero_of_adj G htri h)
  simp only [codegree_diagonal,sum_degrees G hG,sum_codegrees] at hs
  linarith only [hs]

theorem second_moment (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G) :
    (∑ p ∈ pairs G, (codegree G p.1 p.2)^2) = H₄ G - D₂ G := by
  have hs := moment_split G hG (fun p => (codegree G p.1 p.2)^2)
    (fun _ h => by rw [codegree_zero_of_adj G htri h]; norm_num)
  simp only [codegree_diagonal] at hs
  change _ + D₂ G = H₄ G at hs
  linarith only [hs]

/-- Cauchy on distinct nonadjacent ordered vertex pairs. -/
theorem moment_inequality (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G) :
    (D₂ G - 2*G.card)^2 ≤ ((N : ℝ)^2 - N - 2*G.card)*(H₄ G - D₂ G) := by
  have hs : (∑ p ∈ pairs G, codegree G p.1 p.2)^2 ≤
      ((pairs G).card : ℝ) * (∑ p ∈ pairs G, (codegree G p.1 p.2)^2) := by
    simpa [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq (pairs G) (fun p => codegree G p.1 p.2)
        (fun _ => (1 : ℝ)))
  rwa [pair_count G hG,first_moment G hG htri,second_moment G hG htri] at hs

end Erdos128Research.Clebsch.OffDiagonalCodegree
