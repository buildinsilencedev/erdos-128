import clebsch.SparseHalfTransfer

open scoped BigOperators
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)
open Erdos128Research.Clebsch.Transfer

namespace Erdos128Research.Clebsch.OrderedGraphTransport

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

theorem ordered_swap (a b : V) : orderedEdge a b = orderedEdge b a := by
  simp [orderedEdge, min_comm, max_comm]

theorem sorted_edge (a b : V) : (orderedEdge a b).1 < (orderedEdge a b).2 ↔ a ≠ b := by
  rcases lt_trichotomy a b with h | h | h
  · simp [ordered_of_lt h, h, h.ne]
  · subst b
    simp [orderedEdge]
  · rw [ordered_swap, ordered_of_lt h]
    simp [h, h.ne.symm]

theorem ordered_ends (a b : V) : ends (orderedEdge a b) = {a, b} := by
  rcases le_total a b with h | h
  · simp [orderedEdge, ends, min_eq_left h, max_eq_right h]
  · simp [orderedEdge, ends, min_eq_right h, max_eq_left h, Finset.pair_comm]

theorem adj_symm (E : Finset (V × V)) (a b : V) : Adj E a b ↔ Adj E b a := by
  simp only [Adj, ordered_swap a b]

theorem adj_ne {E : Finset (V × V)} (hE : Ordered E) {a b : V} (h : Adj E a b) :
    a ≠ b := (sorted_edge a b).mp (hE _ h)

def mapEdge (e : V ≃ W) (p : V × V) : W × W := orderedEdge (e p.1) (e p.2)

theorem map_orderedEdge (e : V ≃ W) (a b : V) :
    mapEdge e (orderedEdge a b) = orderedEdge (e a) (e b) := by
  rcases le_total a b with h | h
  · simp [mapEdge, orderedEdge, min_eq_left h, max_eq_right h]
  · simpa only [orderedEdge, min_eq_right h, max_eq_left h, mapEdge] using ordered_swap (e b) (e a)

theorem map_edge_mem_ends (e : V ≃ W) (p : V × V) (v : V) :
    e v ∈ ends (mapEdge e p) ↔ v ∈ ends p := by
  rw [mapEdge, ordered_ends]
  simp [ends]

theorem map_inverse (e : V ≃ W) (p : V × V) :
    mapEdge e.symm (mapEdge e p) = orderedEdge p.1 p.2 := by
  change mapEdge e.symm (orderedEdge (e p.1) (e p.2)) = _
  rw [map_orderedEdge]
  simp

theorem map_edge_injOn (e : V ≃ W) {E : Finset (V × V)} (hE : Ordered E) :
    Set.InjOn (mapEdge e) (↑E : Set (V × V)) := by
  intro a ha b hb h
  have hh := congrArg (mapEdge e.symm) h
  simpa [map_inverse, ordered_of_lt (hE a ha), ordered_of_lt (hE b hb)] using hh

def mapGraph (e : V ≃ W) (E : Finset (V × V)) : Finset (W × W) := E.image (mapEdge e)

theorem map_ordered (e : V ≃ W) {E : Finset (V × V)} (hE : Ordered E) :
    Ordered (mapGraph e E) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact (sorted_edge _ _).mpr (fun h => (hE p hp).ne (e.injective h))

theorem map_card (e : V ≃ W) {E : Finset (V × V)} (hE : Ordered E) :
    (mapGraph e E).card = E.card :=
  Finset.card_image_of_injOn (map_edge_injOn e hE)

theorem map_adj (e : V ≃ W) {E : Finset (V × V)} (hE : Ordered E) (a b : V) :
    Adj (mapGraph e E) (e a) (e b) ↔ Adj E a b := by
  change orderedEdge (e a) (e b) ∈ E.image (mapEdge e) ↔ orderedEdge a b ∈ E
  rw [← map_orderedEdge]
  constructor
  · intro ha
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp ha
    have hh := congrArg (mapEdge e.symm) heq
    have hn : a ≠ b := by
      intro h
      subst b
      have hs := map_ordered e hE _ ha
      rw [map_orderedEdge] at hs
      exact (sorted_edge _ _).mp hs rfl
    rw [map_inverse, map_inverse, ordered_of_lt (hE p hp),
      ordered_of_lt ((sorted_edge a b).mpr hn)] at hh
    have heq' : p = orderedEdge a b := hh
    exact heq' ▸ hp
  · exact Finset.mem_image_of_mem _

theorem map_triangleFree (e : V ≃ W) {E : Finset (V × V)} (hE : Ordered E)
    (ht : TriangleFree E) : TriangleFree (mapGraph e E) := by
  intro a b c hab hac hbc
  exact ht (e.symm a) (e.symm b) (e.symm c)
    ((map_adj e hE _ _).mp (by simpa using hab))
    ((map_adj e hE _ _).mp (by simpa using hac))
    ((map_adj e hE _ _).mp (by simpa using hbc))

theorem ordered_sdiff (E F : Finset (V × V)) (hE : Ordered E) : Ordered (E \ F) :=
  fun p hp => hE p (Finset.mem_sdiff.mp hp).1

theorem map_sdiff (e : V ≃ W) {E F : Finset (V × V)} (hE : Ordered E) (hF : Ordered F) :
    mapGraph e (E \ F) = mapGraph e E \ mapGraph e F := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpE, hpF⟩ := Finset.mem_sdiff.mp hp
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image_of_mem _ hpE, ?_⟩
    intro hf
    obtain ⟨q, hqF, hq⟩ := Finset.mem_image.mp hf
    have hh := congrArg (mapEdge e.symm) hq
    rw [map_inverse, map_inverse, ordered_of_lt (hF q hqF), ordered_of_lt (hE p hpE)] at hh
    have heq : q = p := hh
    exact hpF (heq ▸ hqF)
  · intro hq
    obtain ⟨hqe, hqf⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqe
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨hp, fun hf => hqf (Finset.mem_image_of_mem _ hf)⟩)

theorem map_covers (e : V ≃ W) {E : Finset (V × V)} {C : Finset V} (hC : Covers C E) :
    Covers (C.map e.toEmbedding) (mapGraph e E) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain hp' | hp' := hC p hp
  · have h : e p.1 ∈ ends (mapEdge e p) := (map_edge_mem_ends e p p.1).mpr (by simp [ends])
    have hc : e p.1 ∈ C.map e.toEmbedding := Finset.mem_map.mpr ⟨p.1, hp', rfl⟩
    rcases (show e p.1 = (mapEdge e p).1 ∨ e p.1 = (mapEdge e p).2 from by simpa [ends] using h) with h | h
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)
  · have h : e p.2 ∈ ends (mapEdge e p) := (map_edge_mem_ends e p p.2).mpr (by simp [ends])
    have hc : e p.2 ∈ C.map e.toEmbedding := Finset.mem_map.mpr ⟨p.2, hp', rfl⟩
    rcases (show e p.2 = (mapEdge e p).1 ∨ e p.2 = (mapEdge e p).2 from by simpa [ends] using h) with h | h
    · exact Or.inl (h ▸ hc)
    · exact Or.inr (h ▸ hc)

theorem map_incident (e : V ≃ W) (E : Finset (V × V)) (v : V) :
    incident (mapGraph e E) (e v) = mapGraph e (incident E v) := by
  ext q
  constructor
  · intro hq
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, (map_edge_mem_ends e p v).mp hv⟩)
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he, (map_edge_mem_ends e p v).mpr hv⟩

theorem map_induced (e : V ≃ W) (E : Finset (V × V)) (S : Finset V) :
    inducedEdges (mapGraph e E) (S.map e.toEmbedding) = mapGraph e (inducedEdges E S) := by
  have h (p : V × V) : (mapEdge e p).1 ∈ S.map e.toEmbedding ∧ (mapEdge e p).2 ∈ S.map e.toEmbedding ↔
      p.1 ∈ S ∧ p.2 ∈ S := by
    rcases le_total (e p.1) (e p.2) with h | h
    · simp [mapEdge, orderedEdge, min_eq_left h, max_eq_right h]
    · simp [mapEdge, orderedEdge, min_eq_right h, max_eq_left h, and_comm]
  ext q
  constructor
  · intro hq
    obtain ⟨he, hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, (h p).mp hs⟩)
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨he, hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he, (h p).mpr hs⟩

variable [Fintype V]

def neighbors (E : Finset (V × V)) (v : V) : Finset V :=
  Finset.univ.filter (fun w => Adj E v w)

theorem mem_neighbors (E : Finset (V × V)) (v w : V) : w ∈ neighbors E v ↔ Adj E v w := by
  simp [neighbors]

theorem card_neighbors (E : Finset (V × V)) (hE : Ordered E) (v : V) :
    (neighbors E v).card = (incident E v).card := by
  have hv : (neighbors E v).image (orderedEdge v) = incident E v := by
    ext p
    constructor
    · intro hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨(mem_neighbors E v w).mp hw, by simp [ordered_ends]⟩
    · intro hp
      obtain ⟨hpE, hpv⟩ := Finset.mem_filter.mp hp
      rcases (show v = p.1 ∨ v = p.2 by simpa [ends] using hpv) with h | h
      · have he : orderedEdge v p.2 = p := by rw [h, ordered_of_lt (hE p hpE)]
        exact Finset.mem_image.mpr ⟨p.2, (mem_neighbors E v _).mpr (by unfold Adj; rw [he]; exact hpE), he⟩
      · have he : orderedEdge v p.1 = p := by rw [h, ordered_swap, ordered_of_lt (hE p hpE)]
        exact Finset.mem_image.mpr ⟨p.1, (mem_neighbors E v _).mpr (by unfold Adj; rw [he]; exact hpE), he⟩
  rw [← hv, Finset.card_image_of_injOn]
  intro a ha b hb h
  have h' := congrArg ends h
  rw [ordered_ends, ordered_ends] at h'
  have hm : a ∈ ({v, b} : Finset V) := h' ▸ Finset.mem_insert_of_mem (by simp)
  have hne := adj_ne hE ((mem_neighbors E v a).mp ha)
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left hne.symm)

theorem sum_incident (E : Finset (V × V)) (hE : Ordered E) :
    ∑ v, (incident E v).card = 2 * E.card := by
  calc
    _ = ∑ v : V, ∑ p ∈ E, if v ∈ ends p then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simp [incident]
    _ = ∑ p ∈ E, ∑ v : V, if v ∈ ends p then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      have h (p : V × V) (hp : p ∈ E) :
          (∑ v : V, if v ∈ ends p then (1 : ℕ) else 0) = 2 := by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun v : V => v ∈ ends p) = ends p := by ext v; simp
        rw [he, Finset.sum_const, nsmul_eq_mul]
        have hn : p.1 ∉ ({p.2} : Finset V) := by simpa using (hE p hp).ne
        simp [ends, Finset.card_insert_of_notMem hn]
      rw [Finset.sum_congr rfl h]
      simp [Nat.mul_comm]

end Erdos128Research.Clebsch.OrderedGraphTransport
