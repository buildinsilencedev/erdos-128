import clebsch.MassTransfer

open scoped BigOperators

namespace Erdos128Research.Clebsch.TemplateCoverage

variable {V : Type*} [Fintype V] [DecidableEq V]

def guard (w : V → ℝ) (m : ℝ) (J : Finset V) (r : V) : Prop :=
  (∑ v ∈ J, w v) ≤ m ∧ m ≤ (∑ v ∈ J, w v) + w r

/-- The exact guard, including both endpoint equalities. -/
theorem feasible_iff_guard (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (m : ℝ) (J : Finset V) (r : V) (hr : r ∉ J) :
    Feasible w (candidate w m J r) m ↔ guard w m J r := by
  constructor
  · intro h
    have hcap := h.1 r
    simp only [candidate, ite_true] at hcap
    exact ⟨by linarith [hcap.1], by linarith [hcap.2]⟩
  · intro h
    have hc : 0 ≤ m - (∑ v ∈ J, w v) ∧ m - (∑ v ∈ J, w v) ≤ w r :=
      ⟨by linarith [h.1], by linarith [h.2]⟩
    refine ⟨?_, ?_⟩
    · intro v
      by_cases hvr : v = r
      · subst v
        simpa [candidate] using hc
      · by_cases hv : v ∈ J <;> simp [candidate, hvr, hv, hw v]
    · have h (v : V) : candidate w m J r v =
          (if v = r then m - (∑ u ∈ J, w u) else 0) + (if v ∈ J then w v else 0) := by
        by_cases hvr : v = r
        · subst v
          simp [candidate, hr]
        · simp [candidate, hvr]
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      rw [← Finset.sum_filter]
      simp

omit [Fintype V] in
/-- Transporting a saturated template reindexes its witness by the same vertex permutation. -/
theorem candidate_transport (σ : V ≃ V) (w : V → ℝ) (m : ℝ) (J : Finset V) (r v : V) :
    candidate (fun i => w (σ i)) m J r v =
      candidate w m (J.map σ.toEmbedding) (σ r) (σ v) := by
  have hmem : σ v ∈ J.map σ.toEmbedding ↔ v ∈ J := by
    rw [Finset.mem_map]
    exact ⟨fun ⟨i, hi, he⟩ => σ.injective he ▸ hi, fun hv => ⟨v, hv, rfl⟩⟩
  simp only [candidate, σ.injective.eq_iff, hmem, Finset.sum_map, Equiv.toEmbedding_apply]

omit [Fintype V] [DecidableEq V] in
theorem guard_transport (σ : V ≃ V) (w : V → ℝ) (m : ℝ) (J : Finset V) (r : V) :
    guard (fun i => w (σ i)) m J r ↔ guard w m (J.map σ.toEmbedding) (σ r) := by
  simp only [guard, Finset.sum_map, Equiv.toEmbedding_apply]

section Edges
variable [LinearOrder V]

def orderedEdge (i j : V) : V × V := (min i j, max i j)

omit [Fintype V] [DecidableEq V] in
private theorem ordered_eq {i j k l : V} :
    orderedEdge i j = orderedEdge k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  intro h
  have h' := Prod.mk.inj h
  rcases le_total i j with hi | hi <;> rcases le_total k l with hk | hk
  · exact Or.inl (by simpa [min_eq_left hi, max_eq_right hi, min_eq_left hk, max_eq_right hk] using h')
  · exact Or.inr (by simpa [min_eq_left hi, max_eq_right hi, min_eq_right hk, max_eq_left hk] using h')
  · exact Or.inr (by simpa [min_eq_right hi, max_eq_left hi, min_eq_left hk, max_eq_right hk, and_comm] using h')
  · exact Or.inl (by simpa [min_eq_right hi, max_eq_left hi, min_eq_right hk, max_eq_left hk, and_comm] using h')

omit [Fintype V] [DecidableEq V] in
private theorem ordered_injective (r : V) : Function.Injective (orderedEdge r) := by
  intro v w h
  rcases ordered_eq h with ⟨_, hv⟩ | ⟨hr, hv⟩
  · exact hv
  · exact hv.trans hr

def internal (E : Finset (V × V)) (J : Finset V) : Finset (V × V) :=
  E.filter (fun e => e.1 ∈ J ∧ e.2 ∈ J)

def splitNeighbors (E : Finset (V × V)) (J : Finset V) (r : V) : Finset V :=
  J.filter (fun v => orderedEdge r v ∈ E)

omit [Fintype V] in
private theorem edge_partition (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 < e.2)
    (J : Finset V) (r : V) :
    internal E (insert r J) =
      internal E J ∪ (splitNeighbors E J r).image (orderedEdge r) := by
  ext e
  rcases e with ⟨a, b⟩
  constructor
  · intro h
    have he := (Finset.mem_filter.mp h).1
    have hab := hE (a,b) he
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp h).2
    change a ∈ insert r J at ha
    change b ∈ insert r J at hb
    by_cases haR : a = r
    · subst a
      have hb' := (Finset.mem_insert.mp hb).resolve_left (ne_of_gt hab)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨hb', by simpa [orderedEdge, min_eq_left hab.le, max_eq_right hab.le] using he⟩,
        by simp [orderedEdge, min_eq_left hab.le, max_eq_right hab.le]⟩)
    · have haJ : a ∈ J := (Finset.mem_insert.mp ha).resolve_left haR
      by_cases hbR : b = r
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,
          Finset.mem_filter.mpr ⟨haJ, by simpa [orderedEdge, min_eq_right hab.le, max_eq_left hab.le] using he⟩,
          by simp [orderedEdge, min_eq_right hab.le, max_eq_left hab.le]⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨he, haJ, (Finset.mem_insert.mp hb).resolve_left hbR⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨he, ha, hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨he, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
    · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
      obtain ⟨hvJ, hvE⟩ := Finset.mem_filter.mp hv
      rw [← he]
      have hmem := Finset.mem_insert_of_mem (b := r) hvJ
      rcases le_total r v with hh | hh
      · exact Finset.mem_filter.mpr ⟨hvE, by
          simp [orderedEdge, min_eq_left hh, max_eq_right hh, hmem]⟩
      · exact Finset.mem_filter.mpr ⟨hvE, by
          simp [orderedEdge, min_eq_right hh, max_eq_left hh, hmem]⟩

omit [Fintype V] in
private theorem edge_partition_disjoint (E : Finset (V × V)) (J : Finset V) (r : V)
    (hr : r ∉ J) : Disjoint (internal E J) ((splitNeighbors E J r).image (orderedEdge r)) := by
  apply Finset.disjoint_left.mpr
  intro e he hv
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp he
  rcases le_total r v with h | h
  · exact hr (by simpa [orderedEdge, min_eq_left h] using h₁)
  · exact hr (by simpa [orderedEdge, max_eq_left h] using h₂)

omit [Fintype V] [DecidableEq V] in
private theorem ordered_product (x : V → ℝ) (i j : V) :
    x (orderedEdge i j).1 * x (orderedEdge i j).2 = x i * x j := by
  rcases le_total i j with h | h
  · simp [orderedEdge, min_eq_left h, max_eq_right h]
  · simp [orderedEdge, min_eq_right h, max_eq_left h, mul_comm]

omit [Fintype V] in
/-- Energy of a saturated/split witness as an internal sum and the split contribution. -/
theorem candidate_energy (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 < e.2)
    (w : V → ℝ) (m : ℝ) (J : Finset V) (r : V) (hr : r ∉ J) :
    energy E (candidate w m J r) =
      energy (internal E J) w + (m - (∑ v ∈ J, w v)) * ∑ v ∈ splitNeighbors E J r, w v := by
  let x := candidate w m J r
  let f := fun e : V × V => x e.1 * x e.2
  have hz (v : V) (hv : v ∉ insert r J) : x v = 0 := by
    have h : v ≠ r ∧ v ∉ J := by simpa [not_or] using hv
    simp [x, candidate, h.1, h.2]
  have hsupport : ∑ e ∈ internal E (insert r J), f e = energy E x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hn
    by_cases h₁ : e.1 ∈ insert r J
    · have h₂ : e.2 ∉ insert r J := fun h => hn (Finset.mem_filter.mpr ⟨he, h₁, h⟩)
      simp [f, hz e.2 h₂]
    · simp [f, hz e.1 h₁]
  change energy E x = _
  rw [← hsupport, edge_partition E hE, Finset.sum_union (edge_partition_disjoint E J r hr),
    Finset.sum_image (ordered_injective r).injOn]
  congr 1
  · unfold energy
    apply Finset.sum_congr rfl
    intro e he
    have h := (Finset.mem_filter.mp he).2
    have h₁ : e.1 ≠ r := fun hh => hr (hh ▸ h.1)
    have h₂ : e.2 ≠ r := fun hh => hr (hh ▸ h.2)
    simp [f, x, candidate, h.1, h.2, h₁, h₂]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have h := (Finset.mem_filter.mp hv).1
    have hvn : v ≠ r := fun hh => hr (hh ▸ h)
    exact (ordered_product x r v).trans (by simp [x, candidate, h, hvn])

def imageEdge (σ : V ≃ V) (e : V × V) : V × V := orderedEdge (σ e.1) (σ e.2)

omit [Fintype V] [DecidableEq V] in
private theorem imageEdge_injOn (σ : V ≃ V) (E : Finset (V × V))
    (hE : ∀ e ∈ E, e.1 < e.2) : Set.InjOn (imageEdge σ) (E : Set (V × V)) := by
  intro a ha b hb h
  rcases ordered_eq h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext (σ.injective h₁) (σ.injective h₂)
  · have ha' := hE a ha
    rw [σ.injective h₁, σ.injective h₂] at ha'
    exact False.elim ((hE b hb).not_gt ha')

omit [Fintype V] in
/-- An automorphism preserves witness energy. Its image is sorted to count each edge once. -/
theorem energy_transport (σ : V ≃ V) (E : Finset (V × V))
    (hE : ∀ e ∈ E, e.1 < e.2) (hσ : E.image (imageEdge σ) = E)
    (w : V → ℝ) (m : ℝ) (J : Finset V) (r : V) :
    energy E (candidate (fun i => w (σ i)) m J r) =
      energy E (candidate w m (J.map σ.toEmbedding) (σ r)) := by
  let x := candidate w m (J.map σ.toEmbedding) (σ r)
  change energy E _ = energy E x
  have h : energy E x = ∑ e ∈ E.image (imageEdge σ), x e.1 * x e.2 := by
    rw [hσ]
    rfl
  rw [h, Finset.sum_image (imageEdge_injOn σ E hE)]
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  simp only [candidate_transport]
  exact (ordered_product x (σ e.1) (σ e.2)).symm

end Edges

#print axioms feasible_iff_guard
#print axioms candidate_energy
#print axioms candidate_transport
#print axioms guard_transport
#print axioms energy_transport

end Erdos128Research.Clebsch.TemplateCoverage
