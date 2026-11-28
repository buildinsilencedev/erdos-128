import clebsch.FractionalTemplateAlignment
import clebsch.TemplateRebalance
import clebsch.TwoSidedCycleStability

open scoped BigOperators
open Erdos128Research.Clebsch.FractionalTemplateAlignment
open Erdos128Research.Clebsch.RepresentativeEdit (bit unorderedEdits)
open Erdos128Research.Clebsch.TemplateRebalance
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.PetersenHost (discrepancies)

namespace Erdos128Research.Clebsch.AlignedEqualityTransfer

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Store each unordered edge by its increasing pair. -/
noncomputable def storedEdges [LinearOrder V] (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

@[simp] theorem mem_storedEdges [LinearOrder V] (G : SimpleGraph V) (e : V × V) :
    e ∈ storedEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  classical
  simp [storedEdges]

theorem unorderedEdits_eq_discrepancies [LinearOrder V] (G H : SimpleGraph V) :
    unorderedEdits G H = (discrepancies (storedEdges G) (storedEdges H)).card := by
  classical
  unfold unorderedEdits
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, discrepancies,
    Finset.mem_union, Finset.mem_sdiff, mem_storedEdges]
  tauto

omit [Fintype I] in
private theorem stored_comap [LinearOrder V] (H : SimpleGraph I) (label : V → I) :
    storedEdges (H.comap label) = orderedTemplate H.Adj label := by
  classical
  ext e
  rw [mem_storedEdges, mem_orderedTemplate]
  rfl

omit [Fintype I] in
theorem hardMass_eq_fiber_card (label : V → I) (i : I) :
    hardMass label i = ↑(fiber label i).card := by
  classical
  unfold hardMass fiber
  rw [← Finset.sum_filter]
  simp

omit [Fintype I] in
private theorem retyping_edits_le [LinearOrder V] (G : SimpleGraph V) (H : SimpleGraph I)
    (label newLabel : V → I) :
    unorderedEdits G (H.comap newLabel) ≤ unorderedEdits G (H.comap label) +
      (movedVertices label newLabel).card * Fintype.card V := by
  rw [unorderedEdits_eq_discrepancies, unorderedEdits_eq_discrepancies,
    stored_comap, stored_comap]
  unfold discrepancies
  exact (card_symmDiff_triangle _ _ _).trans
    (Nat.add_le_add_left (card_template_discrepancies_le H.Adj label newLabel) _)

set_option maxHeartbeats 1000000 in
/-- Prescribed integer quotas can be enforced after hard alignment.
The edit cost is in unordered pairs on the original vertex set. -/
theorem exists_aligned_quotas [LinearOrder V] [Nonempty I]
    (G : SimpleGraph V) (H : SimpleGraph I) (p : V → I → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (s : ℝ) (hs : 0 < s) (hsep : ∀ i j, i ≠ j → s ≤ templateDistance (bit H) p i j)
    (quota : I → ℕ) (hq : ∑ i, quota i = Fintype.card V) :
    let D := alignmentLoss (bit G) (bit H) p
    let L := ∑ i, |labelMass p i - quota i|
    ∃ label : V → I, (∀ i, (fiber label i).card = quota i) ∧
      (unorderedEdits G (H.comap label) : ℝ) ≤ D/2 +
        3*(Fintype.card V : ℝ)*D/s + (Fintype.card V : ℝ)*L/2 := by
  classical
  obtain ⟨old, hm, he⟩ := exists_graph_alignment G H p hp hn s hs hsep
  obtain ⟨label,hcounts,hmoves⟩ := exists_rebalance old quota hq
  let D := alignmentLoss (bit G) (bit H) p
  let L := ∑ i, |labelMass p i - quota i|
  have ht :
      (∑ i, |((fiber old i).card : ℝ) - quota i|) ≤ 4*D/s + L := by
    calc
      _ ≤ ∑ i, (|hardMass old i - labelMass p i| + |labelMass p i - quota i|) :=
        Finset.sum_le_sum fun i _ => by
          rw [hardMass_eq_fiber_card]
          exact abs_sub_le _ _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add_left hm _
  rw [sum_abs_fiber_sub_quota old quota hq] at ht
  have hmovesR : ((movedVertices old label).card : ℝ) ≤ 2*D/s + L/2 := by
    have h : ((movedVertices old label).card : ℝ) ≤ excess old quota := by exact_mod_cast hmoves
    have hnorm : 4*D/s = 2*(2*D/s) := by ring
    linarith only [h, ht, hnorm]
  have hr : (unorderedEdits G (H.comap label) : ℝ) ≤
      (unorderedEdits G (H.comap old) : ℝ) +
        ((movedVertices old label).card : ℝ) * Fintype.card V := by
    exact_mod_cast retyping_edits_le G H old label
  have hmovesN := mul_le_mul_of_nonneg_right hmovesR (Nat.cast_nonneg (Fintype.card V) :
    (0 : ℝ) ≤ (Fintype.card V : ℝ))
  refine ⟨label, hcounts, ?_⟩
  change (unorderedEdits G (H.comap label) : ℝ) ≤
    D/2 + 3*(Fintype.card V : ℝ)*D/s + (Fintype.card V : ℝ)*L/2
  change _ ≤ D/2 + (Fintype.card V : ℝ)*D/s at he
  have hh : (2*D/s + L/2) * (Fintype.card V : ℝ) =
      3*(Fintype.card V : ℝ)*D/s - (Fintype.card V : ℝ)*D/s +
      (Fintype.card V : ℝ)*L/2 := by ring
  linarith only [he, hr, hmovesN, hh]

set_option maxHeartbeats 1000000 in
/-- Uniform fractional label masses give an equitable integer labeling
without a parity-dependent additive error. -/
theorem exists_aligned_equitable [LinearOrder V] {q : ℕ}
    (hq : 0 < q) (G : SimpleGraph V) (H : SimpleGraph (Fin q)) (p : V → Fin q → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hunif : ∀ i, labelMass p i = (Fintype.card V : ℝ)/q)
    (s : ℝ) (hs : 0 < s) (hsep : ∀ i j, i ≠ j → s ≤ templateDistance (bit H) p i j) :
    let D := alignmentLoss (bit G) (bit H) p
    ∃ label : V → Fin q,
      (∀ i, Fintype.card V / q ≤ (fiber label i).card ∧
        (fiber label i).card ≤ Fintype.card V / q + 1) ∧
      (unorderedEdits G (H.comap label) : ℝ) ≤ D/2 + 3*(Fintype.card V : ℝ)*D/s := by
  classical
  let _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨old, hm, he⟩ := exists_graph_alignment G H p hp hn s hs hsep
  obtain ⟨label,hcounts,hmoves⟩ := exists_equitable_rebalance old hq
  simp_rw [hardMass_eq_fiber_card, hunif] at hm
  let D := alignmentLoss (bit G) (bit H) p
  have hM : ((movedVertices old label).card : ℝ) ≤ 2*D/s := by
    change _ ≤ 4*D/s at hm
    have hh : 4*D/s = 2*(2*D/s) := by ring
    linarith only [hmoves, hm, hh]
  have hr : (unorderedEdits G (H.comap label) : ℝ) ≤
      (unorderedEdits G (H.comap old) : ℝ) +
        ((movedVertices old label).card : ℝ) * Fintype.card V := by
    exact_mod_cast retyping_edits_le G H old label
  have hMN := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (Fintype.card V) :
    (0 : ℝ) ≤ (Fintype.card V : ℝ))
  refine ⟨label, hcounts, ?_⟩
  change (unorderedEdits G (H.comap label) : ℝ) ≤ D/2 + 3*(Fintype.card V : ℝ)*D/s
  change _ ≤ D/2 + (Fintype.card V : ℝ)*D/s at he
  have hh : 2*D/s*(Fintype.card V : ℝ) =
      3*(Fintype.card V : ℝ)*D/s - (Fintype.card V : ℝ)*D/s := by ring
  linarith only [he, hr, hMN, hh]

open Erdos128Research.Clebsch.EqualityCoreRepair (cycleAdj cycleAdj_symm cycleAdj_ne cycleHost)
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)
open Erdos128Research.Clebsch.OrderedGraphTransport (adj_symm)

/-- The fixed cycle as an unordered simple graph. -/
def cycleGraph : SimpleGraph (Fin 5) where
  Adj := cycleAdj
  symm := ⟨fun {i j} h => (cycleAdj_symm i j).mp h⟩
  loopless := ⟨fun i h => cycleAdj_ne i i h rfl⟩

omit [Fintype V] in
/-- Interpret sorted edges as a simple graph without changing its adjacency. -/
def graphOfStored [LinearOrder V] (E : Finset (V × V)) (hE : Ordered E) : SimpleGraph V where
  Adj := Adj E
  symm := ⟨fun {x y} h => (adj_symm E x y).mp h⟩
  loopless := ⟨fun x hx => by
    have h := hE _ hx
    simp [orderedEdge] at h⟩

theorem storedEdges_graphOfStored [LinearOrder V] (E : Finset (V × V)) (hE : Ordered E) :
    storedEdges (graphOfStored E hE) = E := by
  classical
  ext e
  rw [mem_storedEdges]
  change (e.1 < e.2 ∧ Adj E e.1 e.2) ↔ _
  constructor
  · rintro ⟨h, ha⟩
    simpa [Adj, ordered_of_lt h, Prod.mk.eta] using ha
  · intro he
    refine ⟨hE _ he, ?_⟩
    simpa [Adj, ordered_of_lt (hE _ he), Prod.mk.eta] using he

theorem storedEdges_cycleGraph [LinearOrder V] (label : V → Fin 5) :
    storedEdges (cycleGraph.comap label) = cycleHost label := by
  classical
  ext e
  rw [mem_storedEdges]
  unfold cycleHost
  simp [cycleGraph, SimpleGraph.comap]

private theorem cycle_row_separation (p : V → Fin 5 → ℝ)
    (hunif : ∀ i, labelMass p i = (Fintype.card V : ℝ)/5)
    (i j : Fin 5) (hij : i ≠ j) :
    2*(Fintype.card V : ℝ)/5 ≤ templateDistance (bit cycleGraph) p i j := by
  classical
  have hex : ∀ a b : Fin 5, a ≠ b → ∃ k l : Fin 5, k ≠ l ∧
      ¬(cycleAdj a k ↔ cycleAdj b k) ∧ ¬(cycleAdj a l ↔ cycleAdj b l) := by
    decide +revert
  obtain ⟨k,l,hkl,hk,hl⟩ := hex i j hij
  have hval (a : Fin 5) (ha : ¬(cycleAdj i a ↔ cycleAdj j a)) :
      |bit cycleGraph i a - bit cycleGraph j a| = 1 := by
    by_cases h1 : cycleAdj i a <;> by_cases h2 : cycleAdj j a <;>
      simp_all [bit, cycleGraph]
  unfold templateDistance
  have hsub : ({k,l} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a =>
    labelMass p a * |bit cycleGraph i a - bit cycleGraph j a|) hsub
    (fun a _ _ => by rw [hunif]; positivity)
  rw [Finset.sum_insert (by simp [hkl]), Finset.sum_singleton, hval k hk, hval l hl,
    hunif k, hunif l] at h
  simp only [mul_one] at h
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- Fractional labels of equal mass on the cycle give a floor-half
under an explicit two-sided mixed-discrepancy budget, including at equality. -/
theorem sparse_floor_of_aligned_cycle [LinearOrder V]
    (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (p : V → Fin 5 → ℝ) (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hunif : ∀ i, labelMass p i = (Fintype.card V : ℝ)/5)
    (hb : 100 ≤ Fintype.card V / 5)
    (hD : 8 * alignmentLoss (bit (graphOfStored G hG)) (bit cycleGraph) p ≤
      ((Fintype.card V / 5 : ℕ) : ℝ)^2/2500) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2/50 := by
  let N := Fintype.card V
  let b := N/5
  have hN : (0:ℝ) < N := by
    dsimp [N]
    exact_mod_cast (show 0 < Fintype.card V by omega)
  obtain ⟨label, hparts, he⟩ := exists_aligned_equitable (by decide : 0 < (5:ℕ))
    (graphOfStored G hG) cycleGraph p hp hn hunif (2*(N:ℝ)/5)
    (by linarith only [hN]) (cycle_row_separation p hunif)
  rw [unorderedEdits_eq_discrepancies, storedEdges_graphOfStored, storedEdges_cycleGraph] at he
  let D := alignmentLoss (bit (graphOfStored G hG)) (bit cycleGraph) p
  change _ ≤ D/2 + 3*(N:ℝ)*D/(2*(N:ℝ)/5) at he
  have hh : D/2 + 3*(N:ℝ)*D/(2*(N:ℝ)/5) = 8*D := by
    field_simp [hN.ne']
    ring
  rw [hh] at he
  have hbnd : 5*b ≤ N ∧ N ≤ 5*b+4 := by dsimp [b]; omega
  have hpart (i : Fin 5) : b ≤ (EqualityCoreRepair.fiber label i).card ∧
      (EqualityCoreRepair.fiber label i).card ≤ b+1 := by
    have hEq : EqualityCoreRepair.fiber label i = TemplateRebalance.fiber label i := by
      classical
      ext v
      simp [EqualityCoreRepair.fiber, TemplateRebalance.fiber]
    rw [hEq]
    exact hparts i
  exact TwoSidedCycleStability.sparse_floor_cycle_of_equitable_edits_stronger
    G hG htri label b hb hbnd hpart (he.trans hD)

/-- An aligned cut-type budget on each of the 25 cycle rectangles is
sufficient for the equality certificate, with both parities. -/
theorem sparse_floor_of_cycle_block_alignment [LinearOrder V]
    (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (p : V → Fin 5 → ℝ) (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hunif : ∀ i, labelMass p i = (Fintype.card V : ℝ)/5)
    (hb : 100 ≤ Fintype.card V / 5)
    (hcut : ∀ i j, |blockError (bit (graphOfStored G hG)) (bit cycleGraph) p i j| ≤
      ((Fintype.card V / 5 : ℕ) : ℝ)^2/500000) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2/50 := by
  classical
  apply sparse_floor_of_aligned_cycle G hG htri p hp hn hunif hb
  have hA (u v : V) : 0 ≤ bit (graphOfStored G hG) u v ∧
      bit (graphOfStored G hG) u v ≤ 1 := by
    unfold bit
    split <;> norm_num
  have hB (i j : Fin 5) : bit cycleGraph i j = 0 ∨ bit cycleGraph i j = 1 := by
    unfold bit
    split <;> simp
  have h := alignmentLoss_le_of_blockErrors (bit (graphOfStored G hG)) (bit cycleGraph)
    p hp hA hB _ hcut
  norm_num at h
  linarith only [h]

end Erdos128Research.Clebsch.AlignedEqualityTransfer
