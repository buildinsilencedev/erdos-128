import clebsch.PetersenTransfer
import clebsch.OrderedGraphTransport

open scoped BigOperators
open Erdos128Research.Clebsch.Residual (Vertex core adjacent)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.PetersenTransfer
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)

namespace Erdos128Research.Clebsch.PetersenHost

def CoreIndependent (s : Finset Vertex) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, adjacent a b = false

instance (s : Finset Vertex) : Decidable (CoreIndependent s) :=
  decidable_of_iff (∀ a b : ↥s, adjacent a b = false) ⟨
    fun h a ha b hb => h ⟨a, ha⟩ ⟨b, hb⟩,
    fun h a b => h a a.property b b.property⟩

def CoreCovered (s : Finset Vertex) : Prop :=
  ∃ a : Vertex, a ≠ 0 ∧ ∀ i ∈ s, adjacent a i = true

instance (s : Finset Vertex) : Decidable (CoreCovered s) :=
  decidable_of_iff (∃ a : Vertex, a ≠ 0 ∧ ∀ i : ↥s, adjacent a i = true) ⟨
    fun ⟨a, ha, h⟩ => ⟨a, ha, fun i hi => h ⟨i, hi⟩⟩,
    fun ⟨a, ha, h⟩ => ⟨a, ha, fun i => h i i.property⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem core_cover (s : Finset Vertex) (hs : s ⊆ core) (hi : CoreIndependent s) :
    CoreCovered s :=
  (by decide +kernel : ∀ t : ↥core.powerset, CoreIndependent t → CoreCovered t)
    ⟨s, Finset.mem_powerset.mpr hs⟩ hi

set_option maxRecDepth 4096 in
theorem label_adjacency (a b : Vertex) :
    Adj pstarEdges a b ↔ a ≠ 0 ∧ b ≠ 0 ∧ adjacent a b = true :=
  (by decide : ∀ a b : Vertex,
    Adj pstarEdges a b ↔ a ≠ 0 ∧ b ≠ 0 ∧ adjacent a b = true) a b

private theorem core_nonzero : ∀ i ∈ core, (i : Vertex) ≠ 0 := by decide


noncomputable def eta : ℝ := 1 / 155520
noncomputable def delta : ℝ := 1 / 24186470400

theorem delta_eq : delta = eta ^ 2 := by norm_num [delta, eta]

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

def fiber (lab : V → Vertex) (i : Vertex) : Finset V :=
  Finset.univ.filter (fun v => lab v = i)

/-- Complete blowup using canonical adjacency of labels, independent of their order in V. -/
def labelGraph (lab : V → Vertex) : Finset (V × V) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ Adj pstarEdges (lab e.1) (lab e.2))

theorem labelGraph_ordered (lab : V → Vertex) : Ordered (labelGraph lab) :=
  fun _ he => (Finset.mem_filter.mp he).2.1

private theorem pstar_loopless : ∀ a : Vertex, ¬ Adj pstarEdges a a := by decide

theorem labelGraph_adj (lab : V → Vertex) (v w : V) :
    Adj (labelGraph lab) v w ↔ Adj pstarEdges (lab v) (lab w) := by
  have forward (a b : V) (h : a < b) :
      Adj (labelGraph lab) a b ↔ Adj pstarEdges (lab a) (lab b) := by
    change orderedEdge a b ∈ labelGraph lab ↔ _
    rw [ordered_of_lt h]
    exact ⟨fun hh => (Finset.mem_filter.mp hh).2.2,
      fun hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh⟩⟩
  rcases lt_trichotomy v w with h | rfl | h
  · exact forward v w h
  · exact ⟨fun hh => (adj_ne (labelGraph_ordered lab) hh rfl).elim,
      fun hh => (pstar_loopless _ hh).elim⟩
  · exact (adj_symm (labelGraph lab) v w).trans
      ((forward w v h).trans (adj_symm pstarEdges (lab w) (lab v)))

def discrepancies (G B : Finset (V × V)) : Finset (V × V) := (G \ B) ∪ (B \ G)

omit [Fintype V] in
theorem discrepancies_ordered (G B : Finset (V × V)) (hG : Ordered G) (hB : Ordered B) :
    Ordered (discrepancies G B) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact hG e (Finset.mem_sdiff.mp he).1
  · exact hB e (Finset.mem_sdiff.mp he).1

noncomputable def bad (G B : Finset (V × V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => eta * N ≤ ((incident (discrepancies G B) v).card : ℝ))

theorem bad_size (G B : Finset (V × V)) (hG : Ordered G) (hB : Ordered B) (hN : 0 < N)
    (hedit : ((discrepancies G B).card : ℝ) ≤ delta * (N : ℝ)^2) :
    ((bad G B).card : ℝ) ≤ 2 * eta * N := by
  have hη : 0 < eta := by norm_num [eta]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let d := discrepancies G B
  have hs : (∑ v : V, ((incident d v).card : ℝ)) = 2 * (d.card : ℝ) := by
    exact_mod_cast sum_incident d (discrepancies_ordered G B hG hB)
  have hc : ((bad G B).card : ℝ) * (eta * N) ≤ 2 * (d.card : ℝ) := by
    rw [← hs]
    calc
      _ = ∑ _v ∈ bad G B, eta * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad G B, ((incident d v).card : ℝ) :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  apply (le_of_mul_le_mul_right _ (mul_pos hη hNr))
  calc
    _ ≤ 2 * (d.card : ℝ) := hc
    _ ≤ 2 * (delta * (N : ℝ)^2) := by gcongr
    _ = _ := by rw [delta_eq]; ring

private theorem good_discrepancy (G B : Finset (V × V)) {v : V} (hv : v ∉ bad G B) :
    ((incident (discrepancies G B) v).card : ℝ) < eta * N := by
  apply lt_of_not_ge
  intro h
  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

def goodReach (G : Finset (V × V)) (base : V → Vertex) (J : Finset V)
    (v : V) (i : Vertex) : Finset V :=
  (neighbors G v).filter (fun z => base z = i ∧ z ∉ J)

noncomputable def largeParts (G : Finset (V × V)) (base : V → Vertex) (J : Finset V)
    (v : V) : Finset Vertex := by
  classical
  exact core.filter (fun i => eta * N < ((goodReach G base J v i).card : ℝ))

/-- The parts reached above the good-vertex discrepancy threshold form an independent set. -/
theorem largeParts_independent (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (base : V → Vertex) (v : V) :
    CoreIndependent (largeParts G base (bad G (labelGraph base)) v) := by
  let B := labelGraph base
  let J := bad G B
  intro i hi j hj
  have hi' : i ∈ core ∧ eta * N < ((goodReach G base J v i).card : ℝ) :=
    Finset.mem_filter.mp hi
  have hj' : j ∈ core ∧ eta * N < ((goodReach G base J v j).card : ℝ) :=
    Finset.mem_filter.mp hj
  by_contra! hn
  have hij : Adj pstarEdges i j :=
    (label_adjacency i j).mpr ⟨core_nonzero i hi'.1, core_nonzero j hj'.1, by simpa using hn⟩
  have hpos : 0 < ((goodReach G base J v i).card : ℝ) :=
    (by unfold eta; positivity : 0 ≤ eta * (N : ℝ)).trans_lt hi'.2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨hav, hai, haJ⟩ := Finset.mem_filter.mp ha
  have hsub : goodReach G base J v j ⊆ neighbors (discrepancies G B) a := by
    intro b hb
    obtain ⟨hbv, hbj, _⟩ := Finset.mem_filter.mp hb
    have habG : ¬ Adj G a b := fun h =>
      htri v a b ((mem_neighbors G v a).mp hav) ((mem_neighbors G v b).mp hbv) h
    have habB : Adj B a b := (labelGraph_adj base a b).mpr (by rw [hai, hbj]; exact hij)
    exact (mem_neighbors _ _ _).mpr (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨habB, habG⟩))
  have hh : ((goodReach G base J v j).card : ℝ) ≤
      ((neighbors (discrepancies G B) a).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  rw [card_neighbors _ (discrepancies_ordered G B hG (labelGraph_ordered base))] at hh
  exact (not_lt_of_ge (hh.trans (good_discrepancy G B haJ).le)) hj'.2

structure Host {V : Type*} [LinearOrder V] [Fintype V] (G : Finset (V × V))
    (base lab : V → Vertex) : Prop where
  nonroot : ∀ v, lab v ≠ 0
  keeps_good : ∀ v ∉ bad G (labelGraph base), lab v = base v
  covers_large : ∀ v ∈ bad G (labelGraph base),
    ∀ i ∈ largeParts G base (bad G (labelGraph base)) v, Adj pstarEdges (lab v) i
  bad_bound : ((bad G (labelGraph base)).card : ℝ) ≤ 2 * eta * Fintype.card V
  core_bound : ∀ i ∈ core, (9 / 100 - 2 * eta) * Fintype.card V ≤ ((fiber lab i).card : ℝ)
  core_floor : ∀ i ∈ core, (7 / 80 : ℝ) * Fintype.card V ≤ ((fiber lab i).card : ℝ)
  added_cover : Covers (bad G (labelGraph base)) (G \ labelGraph lab)
  added_degree : ∀ v, ((incident (G \ labelGraph lab) v).card : ℝ) ≤ 12 * eta * Fintype.card V

private theorem added_degree_bound (G : Finset (V × V)) (hG : Ordered G)
    (base lab : V → Vertex) (hbase : ∀ v, base v ∈ core)
    (hkeep : ∀ v ∉ bad G (labelGraph base), lab v = base v)
    (hcover : ∀ v ∈ bad G (labelGraph base),
      ∀ i ∈ largeParts G base (bad G (labelGraph base)) v, Adj pstarEdges (lab v) i)
    (hJ : ((bad G (labelGraph base)).card : ℝ) ≤ 2 * eta * N) :
    ∀ v, ((incident (G \ labelGraph lab) v).card : ℝ) ≤ 12 * eta * N := by
  classical
  let B := labelGraph base
  let H := labelGraph lab
  let J := bad G B
  let D := discrepancies G B
  intro v
  have hηN : 0 ≤ eta * (N : ℝ) := by unfold eta; positivity
  rw [← card_neighbors _ (ordered_sdiff G H hG)]
  change ((neighbors (G \ H) v).card : ℝ) ≤ 12 * eta * N
  by_cases hv : v ∈ J
  · let small := core \ largeParts G base J v
    have hsmall (i : Vertex) (hi : i ∈ small) :
        ((goodReach G base J v i).card : ℝ) ≤ eta * N := by
      obtain ⟨hic, hil⟩ := Finset.mem_sdiff.mp hi
      exact le_of_not_gt (fun ht => hil (Finset.mem_filter.mpr ⟨hic, ht⟩))
    have hsub : neighbors (G \ H) v ⊆ J ∪ small.biUnion (goodReach G base J v) := by
      intro w hw
      by_cases hwJ : w ∈ J
      · exact Finset.mem_union_left _ hwJ
      have he := Finset.mem_sdiff.mp ((mem_neighbors _ _ _).mp hw)
      have hmiss : base w ∉ largeParts G base J v := by
        intro hi
        apply he.2
        apply (labelGraph_adj lab v w).mpr
        rw [hkeep w hwJ]
        exact hcover v hv (base w) hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨base w, Finset.mem_sdiff.mpr ⟨hbase w, hmiss⟩,
          Finset.mem_filter.mpr ⟨(mem_neighbors G v w).mpr he.1, rfl, hwJ⟩⟩)
    have hu : ((neighbors (G \ H) v).card : ℝ) ≤
        (J.card : ℝ) + ((small.biUnion (goodReach G base J v)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb : ((small.biUnion (goodReach G base J v)).card : ℝ) ≤ 10 * (eta * N) := by
      calc
        _ ≤ ∑ i ∈ small, ((goodReach G base J v i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ small, eta * (N : ℝ) := Finset.sum_le_sum hsmall
        _ = (small.card : ℝ) * (eta * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hηN
          exact_mod_cast (Finset.card_le_card (show small ⊆ core from Finset.sdiff_subset)).trans
            (by decide : core.card ≤ 10)
    linarith
  · have hsub : neighbors (G \ H) v ⊆ J ∪ neighbors D v := by
      intro w hw
      by_cases hwJ : w ∈ J
      · exact Finset.mem_union_left _ hwJ
      have he := Finset.mem_sdiff.mp ((mem_neighbors _ _ _).mp hw)
      have hn : ¬ Adj B v w := fun h => he.2 ((labelGraph_adj lab v w).mpr (by
        rw [hkeep v hv, hkeep w hwJ]
        exact (labelGraph_adj base v w).mp h))
      exact Finset.mem_union_right _ ((mem_neighbors _ _ _).mpr
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, hn⟩)))
    have hu : ((neighbors (G \ H) v).card : ℝ) ≤
        (J.card : ℝ) + ((neighbors D v).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd : ((neighbors D v).card : ℝ) < eta * N := by
      rw [card_neighbors _ (discrepancies_ordered G B hG (labelGraph_ordered base))]
      exact good_discrepancy G B hv
    linarith

/-- An edge between two good vertices must already be present in the original blowup. -/
theorem good_edges_original (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (base : V → Vertex) (hbase : ∀ v, base v ∈ core)
    (hparts : ∀ i ∈ core, (9 / 100 : ℝ) * N ≤ ((fiber base i).card : ℝ))
    (v w : V) (hv : v ∉ bad G (labelGraph base)) (hw : w ∉ bad G (labelGraph base))
    (he : Adj G v w) : Adj (labelGraph base) v w := by
  let B := labelGraph base
  let D := discrepancies G B
  by_contra hb
  obtain ⟨c, hc, hvc, hwc⟩ := common_core (base v) (base w)
    (core_nonzero _ (hbase v)) (core_nonzero _ (hbase w)) (fun h => hb ((labelGraph_adj base _ _).mpr h))
  have hs : fiber base c ⊆ neighbors D v ∪ neighbors D w := by
    intro z hz
    have hz' : base z = c := (Finset.mem_filter.mp hz).2
    have hbv : Adj B v z := (labelGraph_adj base _ _).mpr (by rw [hz']; exact hvc)
    have hbw : Adj B w z := (labelGraph_adj base _ _).mpr (by rw [hz']; exact hwc)
    by_cases h : Adj G v z
    · exact Finset.mem_union_right _ ((mem_neighbors D w z).mpr
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbw, htri v w z he h⟩)))
    · exact Finset.mem_union_left _ ((mem_neighbors D v z).mpr
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbv, h⟩)))
  have hcard : ((fiber base c).card : ℝ) ≤ ((neighbors D v).card : ℝ) + ((neighbors D w).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [card_neighbors _ (discrepancies_ordered G B hG (labelGraph_ordered base)),
      card_neighbors _ (discrepancies_ordered G B hG (labelGraph_ordered base))] at hcard
  have hgv := good_discrepancy G B hv
  have hgw := good_discrepancy G B hw
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold eta at hgv hgw
  linarith [hparts c hc]

/-- Construct the round-six host using only the original partition and edit hypothesis. -/
theorem construct_host (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (base : V → Vertex) (hbase : ∀ v, base v ∈ core)
    (hparts : ∀ i ∈ core, (9 / 100 : ℝ) * N ≤ ((fiber base i).card : ℝ))
    (hedit : ((discrepancies G (labelGraph base)).card : ℝ) ≤ delta * (N : ℝ)^2) :
    ∃ lab : V → Vertex, Host G base lab := by
  classical
  let B := labelGraph base
  let J := bad G B
  have hJ : (J.card : ℝ) ≤ 2 * eta * N := bad_size G B hG (labelGraph_ordered base) hN hedit
  have hchoose (v : V) : ∃ a : Vertex, a ≠ 0 ∧
      ∀ i ∈ largeParts G base J v, Adj pstarEdges a i := by
    obtain ⟨a, ha, hc⟩ := core_cover _ (Finset.filter_subset _ _)
      (largeParts_independent G hG htri base v)
    exact ⟨a, ha, fun i hi => (label_adjacency _ _).mpr
      ⟨ha, core_nonzero i (Finset.mem_filter.mp hi).1, hc i hi⟩⟩
  choose newLabel hnon hnew using hchoose
  let lab := fun v => if v ∈ J then newLabel v else base v
  have hkeep : ∀ v ∉ J, lab v = base v := fun v hv => by simp [lab, hv]
  have hcover : ∀ v ∈ J, ∀ i ∈ largeParts G base J v, Adj pstarEdges (lab v) i :=
    fun v hv i hi => by simpa [lab, hv] using hnew v i hi
  have hcore (i : Vertex) (hi : i ∈ core) :
      (9 / 100 - 2 * eta) * N ≤ ((fiber lab i).card : ℝ) := by
    have hs : fiber base i \ J ⊆ fiber lab i := by
      intro v hv
      obtain ⟨hf, hj⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep v hj).trans (Finset.mem_filter.mp hf).2⟩
    have hcard : (fiber base i).card ≤ (fiber lab i).card + J.card := by
      calc
        _ ≤ (fiber base i \ J).card + J.card := by
          rw [Finset.card_sdiff_add_card]
          exact Finset.card_le_card Finset.subset_union_left
        _ ≤ _ := Nat.add_le_add_right (Finset.card_le_card hs) _
    have hp : ((fiber base i).card : ℝ) ≤ ((fiber lab i).card : ℝ) + J.card := by exact_mod_cast hcard
    rw [sub_mul]
    linarith [hparts i hi]
  refine ⟨lab, ⟨?_, hkeep, hcover, hJ, hcore, ?_, ?_, added_degree_bound G hG base lab hbase hkeep hcover hJ⟩⟩
  · intro v
    by_cases hv : v ∈ J
    · simpa [lab, hv] using hnon v
    · simpa [lab, hv] using core_nonzero (base v) (hbase v)
  · intro i hi
    exact (mul_le_mul_of_nonneg_right (by norm_num [eta] : (7 / 80 : ℝ) ≤ 9 / 100 - 2 * eta)
      (by positivity)).trans (hcore i hi)
  · intro e he
    by_contra! hn
    obtain ⟨hg, hh⟩ := Finset.mem_sdiff.mp he
    have hl := hG e hg
    have hAdj : Adj G e.1 e.2 := by unfold Adj; rw [ordered_of_lt hl]; exact hg
    have hB := good_edges_original G hG htri hN base hbase hparts e.1 e.2 hn.1 hn.2 hAdj
    apply hh
    have h' : Adj (labelGraph lab) e.1 e.2 := (labelGraph_adj lab _ _).mpr (by
      rw [hkeep _ hn.1, hkeep _ hn.2]
      exact (labelGraph_adj base _ _).mp hB)
    simpa only [Adj, ordered_of_lt hl] using h'


private def fiberEquiv (lab : V → Vertex) (i : Vertex) :
    {v : V // lab v = i} ≃ ↥(fiber lab i) where
  toFun v := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
  invFun v := ⟨v, (Finset.mem_filter.mp v.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify each fiber with a copy class of the same cardinality, including empty fibers. -/
noncomputable def copiesEquiv (lab : V → Vertex) :
    V ≃ Copies (fun i => (fiber lab i).card) :=
  (Equiv.sigmaFiberEquiv lab).symm.trans (Equiv.sigmaCongrRight fun i =>
    (fiberEquiv lab i).trans (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber lab i))))

omit [LinearOrder V] in
theorem copies_label (lab : V → Vertex) (v : V) :
    (copiesEquiv lab v).1 = lab v := rfl

theorem map_labelGraph (lab : V → Vertex) :
    mapGraph (copiesEquiv lab) (labelGraph lab) = blowupH (fun i => (fiber lab i).card) := by
  let e := copiesEquiv lab
  have hl := map_ordered e (labelGraph_ordered lab)
  have hr := blowup_ordered (fun i => (fiber lab i).card)
  ext p
  by_cases hp : p.1 < p.2
  · obtain ⟨a, ha⟩ := e.surjective p.1
    obtain ⟨b, hb⟩ := e.surjective p.2
    have h :
        Adj (mapGraph e (labelGraph lab)) (e a) (e b) ↔ Adj (blowupH _) (e a) (e b) := by
      rw [map_adj e (labelGraph_ordered lab), labelGraph_adj, blowup_adj,
        copies_label, copies_label]
    rw [ha, hb] at h
    simpa only [Adj, ordered_of_lt hp, Prod.mk.eta] using h
  · exact ⟨fun h => (hp (hl p h)).elim, fun h => (hp (hr p h)).elim⟩

/-- The edit hypothesis yields a floor-half with at most (N^2/50) induced edges. -/
theorem petersen_edit_sparse_half (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (base : V → Vertex) (hbase : ∀ v, base v ∈ core)
    (hparts : ∀ i ∈ core, (9 / 100 : ℝ) * N ≤ ((fiber base i).card : ℝ))
    (hedit : ((discrepancies G (labelGraph base)).card : ℝ) ≤ delta * (N : ℝ)^2) :
    ∃ S : Finset V, S.card = N / 2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2 / 50 := by
  obtain ⟨lab, hh⟩ := construct_host G hG htri hN base hbase hparts hedit
  let cap := fun i => (fiber lab i).card
  let e : V ≃ Copies cap := copiesEquiv lab
  let J := bad G (labelGraph base)
  let H := labelGraph lab
  have hcount : Fintype.card (Copies cap) = N := (Fintype.card_congr e).symm
  have hroot : cap 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    ext v
    simp [fiber, hh.nonroot v]
  have hcore (i : Vertex) (hi : i ∈ core) : 7 * Fintype.card (Copies cap) ≤ 80 * cap i := by
    rw [hcount]
    have h : 7 * (N : ℝ) ≤ 80 * (cap i : ℝ) := by linarith [hh.core_floor i hi]
    exact_mod_cast h
  have hmap : mapGraph e (G \ H) = mapGraph e G \ blowupH cap := by
    rw [map_sdiff e hG (labelGraph_ordered lab), map_labelGraph lab]
    rfl
  have hC : Covers (J.map e.toEmbedding) (mapGraph e G \ blowupH cap) := by
    rw [← hmap]
    exact map_covers e hh.added_cover
  have hs : ((J.map e.toEmbedding).card : ℝ) ≤ (Fintype.card (Copies cap) : ℝ) / 12960 := by
    rw [Finset.card_map, hcount]
    have hb := hh.bad_bound
    unfold eta at hb
    have hn : 0 ≤ (N : ℝ) := by positivity
    linarith
  have hd (x : Copies cap) :
      ((incident (mapGraph e G \ blowupH cap) x).card : ℝ) ≤
        (Fintype.card (Copies cap) : ℝ) / 12960 := by
    obtain ⟨v, rfl⟩ := e.surjective x
    have ho : Ordered (incident (G \ H) v) := fun p hp =>
      hG p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    rw [← hmap, map_incident, map_card e ho, hcount]
    have hb := hh.added_degree v
    unfold eta at hb
    linarith
  obtain ⟨T, hT, hc⟩ := petersen_transfer cap hroot (hcount.symm ▸ hN) hcore
    (mapGraph e G) (map_ordered e hG) (map_triangleFree e hG htri) (J.map e.toEmbedding) hC hs hd
  let S := T.map e.symm.toEmbedding
  have hS : S.map e.toEmbedding = T := by
    ext x
    simp [S]
  have ho : Ordered (inducedEdges G S) := fun p hp => hG p (Finset.mem_filter.mp hp).1
  rw [← hS, map_induced, map_card e ho, hcount] at hc
  exact ⟨S, (show S.card = T.card by simp [S]).trans (hT.trans (congrArg (fun k : ℕ => k / 2) hcount)), hc⟩

end Erdos128Research.Clebsch.PetersenHost
