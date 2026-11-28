import StripHardLabels
import clebsch.PetersenHost
import clebsch.AlignedEqualityTransfer

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Release QuotientPairing BoundaryTests
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.FractionalTemplateAlignment (hardMass)
open Erdos128Research.Clebsch.RepresentativeEdit (bit unorderedEdits)
open Erdos128Research.Clebsch.SimpleGraphSparseBridge (orderedEdges ordered transport_half)

private abbrev μ : Measure I := volume

def stabilityPetersen : SimpleGraph PetersenLabel where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun {_ _} hab => hab.symm⟩
  loopless := ⟨fun a h => by
    have hne : a.val.Nonempty := Finset.card_pos.mp (by rw [a.property]; decide)
    obtain ⟨v,hv⟩ := hne
    exact Finset.disjoint_left.mp h hv hv⟩

instance : DecidableRel stabilityPetersen.Adj :=
  fun a b => inferInstanceAs (Decidable (Disjoint a.val b.val))

private theorem cycle_row_count : ∀ i j : Fin 5, i ≠ j →
    2 ≤ ∑ k : Fin 5, if cycleAdj i k ≠ cycleAdj j k then (1:ℕ) else 0 := by decide

private theorem petersen_row_count : ∀ i j : PetersenLabel, i ≠ j →
    4 ≤ ∑ k : PetersenLabel, if petersenAdj i k ≠ petersenAdj j k then (1:ℕ) else 0 := by decide

private theorem row_abs_eq {J} (H : SimpleGraph J) [DecidableRel H.Adj] (a b k : J) :
    |bit H a k - bit H b k| =
        if (decide (H.Adj a k) : Bool) ≠ decide (H.Adj b k) then (1:ℝ) else 0 := by
  by_cases ha : H.Adj a k <;> by_cases hb : H.Adj b k <;> norm_num [bit,ha,hb]

private theorem cycle_row_sep (i j : Fin 5) (h : i ≠ j) :
    (2/5 : ℝ) ≤ (1/5 : ℝ) * ∑ k, |bit (SimpleGraph.cycleGraph 5) i k - bit (SimpleGraph.cycleGraph 5) j k| := by
  have hs := cycle_row_count i j h
  have hs' : (2:ℝ) ≤ ∑ k : Fin 5, if cycleAdj i k ≠ cycleAdj j k then (1:ℝ) else 0 := by
    exact_mod_cast hs
  simp_rw [row_abs_eq]
  change (2/5 : ℝ) ≤ (1/5 : ℝ) * ∑ k : Fin 5, if cycleAdj i k ≠ cycleAdj j k then (1:ℝ) else 0
  linarith only [hs']

private theorem petersen_row_sep (i j : PetersenLabel) (h : i ≠ j) :
    (2/5 : ℝ) ≤ (1/10 : ℝ) * ∑ k, |bit stabilityPetersen i k - bit stabilityPetersen j k| := by
  have hs := petersen_row_count i j h
  have hs' : (4:ℝ) ≤ ∑ k : PetersenLabel, if petersenAdj i k ≠ petersenAdj j k then (1:ℝ) else 0 := by
    exact_mod_cast hs
  simp_rw [row_abs_eq]
  change (2/5 : ℝ) ≤ (1/10 : ℝ) * ∑ k : PetersenLabel, if petersenAdj i k ≠ petersenAdj j k then (1:ℝ) else 0
  linarith only [hs']

theorem cycle_hard_labels {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : GraphonI} (hU : BalancedPentagon U) (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ) :
    let d := Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U
    ∃ lab : Fin n → Fin 5,
      (∑ i, |hardMass lab i - (n : ℝ)/5|) ≤ 100 * n * d ∧
      (unorderedEdits G ((SimpleGraph.cycleGraph 5).comap lab) : ℝ) ≤ 30 * (n : ℝ)^2 * d := by
  obtain ⟨S,hm,hd,hc,hMass,hB⟩ := hU
  let B : BalancedBlocks U (fun i j => decide ((SimpleGraph.cycleGraph 5).Adj i j)) (1/5) :=
    ⟨S,hm,hd,hc,hMass,fun i j => by simpa using hB i j⟩
  obtain ⟨lab,h₁,h₂⟩ := aligned_hard_labels G (SimpleGraph.cycleGraph 5) B e he cycle_row_sep
  refine ⟨lab,?_,?_⟩
  · norm_num [Fintype.card_fin,div_eq_mul_inv] at h₁ ⊢
    exact h₁
  · norm_num [Fintype.card_fin] at h₂ ⊢
    exact h₂

theorem petersen_hard_labels {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U : GraphonI} (hU : BalancedPetersen U) (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ) :
    let d := Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U
    ∃ lab : Fin n → PetersenLabel,
      (∑ i, |hardMass lab i - (n : ℝ)/10|) ≤ 200 * n * d ∧
      (unorderedEdits G (stabilityPetersen.comap lab) : ℝ) ≤ 60 * (n : ℝ)^2 * d := by
  obtain ⟨S,hm,hd,hc,hMass,hB⟩ := hU
  let B : BalancedBlocks U (fun i j => decide (stabilityPetersen.Adj i j)) (1/10) :=
    ⟨S,hm,hd,hc,hMass,fun i j => by
      by_cases h : Disjoint i.val j.val <;> simpa [stabilityPetersen,h] using hB i j⟩
  letI : Nonempty PetersenLabel := ⟨⟨{0,1},by decide⟩⟩
  obtain ⟨lab,h₁,h₂⟩ := aligned_hard_labels G stabilityPetersen B e he petersen_row_sep
  have hcard : Fintype.card PetersenLabel = 10 := by decide
  refine ⟨lab,?_,?_⟩
  · norm_num [hcard,div_eq_mul_inv] at h₁ ⊢
    exact h₁
  · norm_num [hcard] at h₂ ⊢
    exact h₂

private theorem nonempty_pair (i : PetersenLabel) : i.val.Nonempty :=
  Finset.card_pos.mp (by rw [i.property]; decide)

private def coreCode (i : PetersenLabel) : Residual.Vertex :=
  ⟨((Residual.leaf (i.val.min' (nonempty_pair i))).val ^^^
    (Residual.leaf (i.val.max' (nonempty_pair i))).val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem coreCode_inj : Function.Injective coreCode := by decide
private theorem coreCode_core : ∀ i, coreCode i ∈ Residual.core := by decide
private theorem coreCode_surj : ∀ v ∈ Residual.core, ∃ i, coreCode i = v := by decide
private theorem coreCode_adj : ∀ a b,
    Transfer.Adj PetersenTransfer.pstarEdges (coreCode a) (coreCode b) ↔ stabilityPetersen.Adj a b := by decide

private theorem hardMass_eq_card {V J : Type*} [Fintype V] [DecidableEq J]
    (l : V → J) (i : J) :
    hardMass l i = ((Finset.univ.filter (fun v => l v = i)).card : ℝ) := by
  have h : TemplateRebalance.fiber l i = Finset.univ.filter (fun v => l v = i) := by
    ext v
    simp [TemplateRebalance.fiber]
  rw [AlignedEqualityTransfer.hardMass_eq_fiber_card,h]

/-- The pinned Petersen edit theorem, transported to disjoint two-subset labels
and the exact finite floor-half target. -/
theorem petersen_stability {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) {U : GraphonI} (hU : BalancedPetersen U)
    (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ)
    (hcut : Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U ≤ PetersenHost.delta/60) :
    SparseFloorHalf G := by
  classical
  let d := Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U
  obtain ⟨l,hm,he'⟩ := petersen_hard_labels G hU e he
  let base := coreCode ∘ l
  let E := orderedEdges G
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hbase (v : Fin n) : base v ∈ Residual.core := coreCode_core _
  have hl (i : Residual.Vertex) (hi : i ∈ Residual.core) :
      (9/100 : ℝ) * Fintype.card (Fin n) ≤ ((PetersenHost.fiber base i).card : ℝ) := by
    obtain ⟨j,hj⟩ := coreCode_surj i hi
    subst i
    have h := Finset.single_le_sum (fun k _ => abs_nonneg (hardMass l k - (n : ℝ)/10))
      (Finset.mem_univ j)
    have h' := (abs_le.mp (h.trans hm)).1
    have heq : PetersenHost.fiber base (coreCode j) = Finset.univ.filter (fun v => l v = j) := by
      ext v
      simp [PetersenHost.fiber,base,coreCode_inj.eq_iff]
    rw [heq,← hardMass_eq_card]
    have hδ : 200 * (n:ℝ) * d ≤ (1/100 : ℝ) * n := by
      have hx := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 200*(n:ℝ) by positivity)
      change 200*(n:ℝ)*d ≤ _ at hx
      norm_num [PetersenHost.delta] at hx
      linarith only [hx,hn]
    simp only [Fintype.card_fin]
    linarith only [h',hδ]
  have hdis : (PetersenHost.discrepancies E (PetersenHost.labelGraph base)).card =
      unorderedEdits G (stabilityPetersen.comap l) := by
    unfold unorderedEdits
    congr 1
    ext ⟨v,w⟩
    simp only [PetersenHost.discrepancies,E,orderedEdges,PetersenHost.labelGraph,Finset.mem_union,
      Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    change ((_ ∧ _) ∧ ¬(_ ∧ Transfer.Adj PetersenTransfer.pstarEdges (coreCode (l v)) (coreCode (l w)))) ∨
      ((_ ∧ Transfer.Adj PetersenTransfer.pstarEdges (coreCode (l v)) (coreCode (l w))) ∧ ¬(_ ∧ _)) ↔ _
    rw [coreCode_adj]
    change ((v < w ∧ G.Adj v w) ∧ ¬(v < w ∧ stabilityPetersen.Adj (l v) (l w))) ∨
      ((v < w ∧ stabilityPetersen.Adj (l v) (l w)) ∧ ¬(v < w ∧ G.Adj v w)) ↔
        v < w ∧ ¬(G.Adj v w ↔ stabilityPetersen.Adj (l v) (l w))
    tauto
  have hcost : ((PetersenHost.discrepancies E (PetersenHost.labelGraph base)).card : ℝ) ≤
      PetersenHost.delta * (Fintype.card (Fin n) : ℝ)^2 := by
    rw [hdis,Fintype.card_fin]
    have hc := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 60*(n:ℝ)^2 by positivity)
    change 60 * (n:ℝ)^2 * d ≤ _ at hc
    exact he'.trans (hc.trans_eq (by ring))
  obtain ⟨S,hS,hQ⟩ := transport_half G (PetersenHost.petersen_edit_sparse_half E (ordered G)
    (bridge_triangle G ht) (by simpa using NeZero.pos n) base hbase hl hcost)
  exact ⟨S,hS,by omega⟩

end Erdos128StripCompactness
