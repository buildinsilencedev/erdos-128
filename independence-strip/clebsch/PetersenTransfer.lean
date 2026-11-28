import clebsch.SparseHalfTransfer
import clebsch.PetersenResidual
import Mathlib.Data.Sigma.Order

open scoped BigOperators
open Erdos128Research.Clebsch.Residual Erdos128Research.Clebsch.Transfer

namespace Erdos128Research.Clebsch.PetersenTransfer

def pstarEdges : Finset (Vertex × Vertex) :=
  clebschEdges.filter (fun e => e.1 ≠ 0 ∧ e.2 ≠ 0)

private theorem joint_core (p : Leaf × Leaf) : joint p ⊆ core :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

private theorem rest_core (p : Leaf × Leaf) : rest p ⊆ core :=
  Finset.sdiff_subset.trans (Finset.filter_subset _ _)

private theorem leaf_outside_core : ∀ i : Leaf, leaf i ∉ core := by decide
private theorem leaf_injective : Function.Injective leaf :=
  (by decide : ∀ i j : Leaf, leaf i = leaf j → i = j)

theorem rest_surplus (u : Vertex → ℝ) (hu : normalized u)
    (p : Leaf × Leaf) (hp : p ∈ pairs) (v : Vertex) (hv : v ∈ rest p) :
    1 / 40 ≤ R u p - u v := by
  have hvJ := (Finset.mem_sdiff.mp hv).2
  have hsub : insert v (joint p) ⊆ core := Finset.insert_subset_iff.mpr
    ⟨rest_core p hv, joint_core p⟩
  have hJ : (joint p).card = 3 :=
    (by decide : ∀ p : Leaf × Leaf, p ∈ pairs → (joint p).card = 3) p hp
  have hc : (core \ insert v (joint p)).card = 6 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hvJ, hJ]
    decide
  have hlow : (6 : ℝ) * (7 / 80) ≤ ∑ a ∈ core \ insert v (joint p), u a := by
    calc
      _ = ∑ _a ∈ core \ insert v (joint p), (7 / 80 : ℝ) := by simp [hc]
      _ ≤ _ := Finset.sum_le_sum fun a ha => hu.2.2.2 a (Finset.mem_sdiff.mp ha).1
  have hparts := Finset.sum_sdiff (f := u) hsub
  rw [Finset.sum_insert hvJ] at hparts
  have hleaves : (∑ a ∈ clebschCenter, u a) = leafMass u := by
    have hs : (Finset.univ : Finset Leaf).image leaf = clebschLeaves := by decide
    rw [clebschCenter, Finset.sum_insert (by decide : (0 : Vertex) ∉ clebschLeaves),
      hu.2.1, zero_add, ← hs, Finset.sum_image leaf_injective.injOn]
    rfl
  have htotal := Finset.sum_add_sum_compl clebschCenter u
  rw [hleaves, hu.2.2.1] at htotal
  change leafMass u + (∑ a ∈ core, u a) = 1 at htotal
  have hIJ : u (leaf p.1) + u (leaf p.2) ≤ leafMass u := by
    calc
      _ = ∑ i ∈ ({p.1, p.2} : Finset Leaf), u (leaf i) := by simp [(Finset.mem_filter.mp hp).2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu.1 _)
  unfold R A
  linarith [hu.1 (leaf p.2)]

def QuarterRest (e : Vertex × Vertex) (p : Leaf × Leaf) : Prop :=
  (e.1 = leaf p.2 ∧ e.2 ∈ rest p) ∨ (e.2 = leaf p.2 ∧ e.1 ∈ rest p)

def FullRest (e : Vertex × Vertex) (p : Leaf × Leaf) : Prop :=
  (e.1 ∈ joint p ∧ e.2 ∈ rest p) ∨ (e.2 ∈ joint p ∧ e.1 ∈ rest p)

instance (e : Vertex × Vertex) (p : Leaf × Leaf) : Decidable (QuarterRest e p) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (e : Vertex × Vertex) (p : Leaf × Leaf) : Decidable (FullRest e p) :=
  inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quarter_rest_count :
    ∀ e : Vertex × Vertex, e ∈ pstarEdges → ¬ (e.1 ∈ core ∧ e.2 ∈ core) →
      (pairs.filter (QuarterRest e)).card = 3 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem full_rest_count :
    ∀ e : Vertex × Vertex, e ∈ pstarEdges → e.1 ∈ core ∧ e.2 ∈ core →
      (pairs.filter (FullRest e)).card = 4 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem common_core :
    ∀ a b : Vertex, a ≠ 0 → b ≠ 0 → ¬ Adj pstarEdges a b →
      ∃ c : Vertex, c ∈ core ∧ Adj pstarEdges a c ∧ Adj pstarEdges b c := by decide +kernel

abbrev Index := ↥pairs

instance : Nonempty Index := ⟨⟨(0, 1), by decide⟩⟩

theorem index_card : Fintype.card Index = 20 := by decide

noncomputable def ratio (u : Vertex → ℝ) (p : Leaf × Leaf) (v : Vertex) : ℝ :=
  if 0 < u v then witness u p v / u v else 0

theorem ratio_bounds (u : Vertex → ℝ) (hu : normalized u) (p : Index) (v : Vertex) :
    0 ≤ ratio u p v ∧ ratio u p v ≤ 1 := by
  have hw := (witness_feasible u hu p p.property).1 v
  unfold ratio
  split_ifs with h
  · exact ⟨div_nonneg hw.1 h.le, (div_le_iff₀ h).mpr (by simpa using hw.2)⟩
  · norm_num

theorem ratio_mass (u : Vertex → ℝ) (hu : normalized u) (p : Index) (v : Vertex) :
    u v * ratio u p v = witness u p v := by
  unfold ratio
  split_ifs with h
  · field_simp [h.ne']
  · have hu0 : u v = 0 := le_antisymm (le_of_not_gt h) (hu.1 v)
    have hw := (witness_feasible u hu p p.property).1 v
    linarith

private theorem ratio_rest (u : Vertex → ℝ) (hu : normalized u) (p : Index) (v : Vertex)
    (hv : v ∈ rest p) : 1 / 3 ≤ ratio u p v := by
  have hc := rest_core p.val hv
  have hpos : 0 < u v := by linarith [hu.2.2.2 v hc]
  have h1 : v ≠ leaf p.val.1 := fun eq => leaf_outside_core _ (eq ▸ hc)
  have h2 : v ≠ leaf p.val.2 := fun eq => leaf_outside_core _ (eq ▸ hc)
  simp [ratio, hpos, witness, h1, h2, hv, (Finset.mem_sdiff.mp hv).2]
  apply (le_div_iff₀ hpos).mpr
  linarith [rest_surplus u hu p p.property v hv]

private theorem ratio_joint (u : Vertex → ℝ) (hu : normalized u) (p : Index) (v : Vertex)
    (hv : v ∈ joint p) : ratio u p v = 1 := by
  have hc := joint_core p.val hv
  have hpos : 0 < u v := by linarith [hu.2.2.2 v hc]
  have h1 : v ≠ leaf p.val.1 := fun eq => leaf_outside_core _ (eq ▸ hc)
  have h2 : v ≠ leaf p.val.2 := fun eq => leaf_outside_core _ (eq ▸ hc)
  simp [ratio, hpos, hpos.ne', witness, h1, h2, hv]

private theorem ratio_quarter (u : Vertex → ℝ) (p : Index) (h : 0 < u (leaf p.val.2)) :
    ratio u p (leaf p.val.2) = 1 / 4 := by
  have hp : leaf p.val.2 ≠ leaf p.val.1 :=
    fun eq => (Finset.mem_filter.mp p.property).2 (leaf_injective eq.symm)
  simp [ratio, h, witness, hp]
  field_simp [h.ne']

private theorem lower_mean {P : Leaf × Leaf → Prop} [DecidablePred P]
    (f : Index → ℝ) (hpos : ∀ i, 0 ≤ f i) (q : ℝ) (hq : ∀ i : Index, P i → q ≤ f i) :
    ((pairs.filter P).card : ℝ) * q / 20 ≤ average f := by
  have hcard : ((Finset.univ.filter fun i : Index => P i).card) = (pairs.filter P).card := by
    let emb : Index ↪ (Leaf × Leaf) := ⟨Subtype.val, Subtype.val_injective⟩
    have he : (Finset.univ.filter fun i : Index => P i).map emb = pairs.filter P := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
      · intro hi
        have hh := Finset.mem_filter.mp hi
        exact Finset.mem_map.mpr ⟨⟨i, hh.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩, rfl⟩
    rw [← he, Finset.card_map]
  unfold average
  rw [index_card]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Index => P i), q := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Index => P i), f i :=
      Finset.sum_le_sum fun i hi => hq i (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hpos i)

/-- Every residual edge with positive endpoint weights receives the required average credit. -/
theorem residual_edge_uniform (u : Vertex → ℝ) (hu : normalized u)
    (e : Vertex × Vertex) (he : e ∈ pstarEdges) (h1 : 0 < u e.1) (h2 : 0 < u e.2) :
    1 / 80 ≤ edgeAverage (fun p : Index => ratio u p) e := by
  let f := fun p : Index => ratio u p e.1 * ratio u p e.2
  have hpos (p : Index) : 0 ≤ f p :=
    mul_nonneg (ratio_bounds u hu p e.1).1 (ratio_bounds u hu p e.2).1
  by_cases hc : e.1 ∈ core ∧ e.2 ∈ core
  · have hmin (p : Index) (hp : FullRest e p) : 1 / 3 ≤ f p := by
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa [f, ratio_joint u hu p e.1 ha] using ratio_rest u hu p e.2 hb
      · simpa [f, ratio_joint u hu p e.2 ha] using ratio_rest u hu p e.1 hb
    have h := lower_mean f hpos (1 / 3) hmin
    rw [full_rest_count e he hc] at h
    change 1 / 80 ≤ average f
    norm_num at h ⊢
    linarith
  · have hmin (p : Index) (hp : QuarterRest e p) : 1 / 12 ≤ f p := by
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hq : ratio u p e.1 = 1 / 4 := ha ▸ ratio_quarter u p (ha ▸ h1)
        dsimp [f]
        rw [hq]
        linarith [ratio_rest u hu p e.2 hb]
      · have hq : ratio u p e.2 = 1 / 4 := ha ▸ ratio_quarter u p (ha ▸ h2)
        dsimp [f]
        rw [hq]
        linarith [ratio_rest u hu p e.1 hb]
    have h := lower_mean f hpos (1 / 12) hmin
    rw [quarter_rest_count e he hc] at h
    change 1 / 80 ≤ average f
    norm_num at h ⊢
    linarith


abbrev Copies (cap : Vertex → ℕ) := Σₗ i : Vertex, Fin (cap i)

instance (cap : Vertex → ℕ) : Fintype (Copies cap) :=
  inferInstanceAs (Fintype (Σ i : Vertex, Fin (cap i)))

theorem copies_card (cap : Vertex → ℕ) : Fintype.card (Copies cap) = ∑ i, cap i := by
  change Fintype.card (Σ i : Vertex, Fin (cap i)) = _
  simp

def blowupH (cap : Vertex → ℕ) : Finset (Copies cap × Copies cap) :=
  Finset.univ.filter (fun e => (e.1.1, e.2.1) ∈ pstarEdges)

set_option maxRecDepth 4096 in
private theorem pstar_ordered : Ordered pstarEdges := by
  exact (by decide : ∀ e : Vertex × Vertex, e ∈ pstarEdges → e.1 < e.2)

theorem blowup_ordered (cap : Vertex → ℕ) : Ordered (blowupH cap) := by
  intro e he
  exact Sigma.Lex.lt_def.mpr (Or.inl (pstar_ordered _ (Finset.mem_filter.mp he).2))

private theorem label_le {cap : Vertex → ℕ} {a b : Copies cap} (h : a ≤ b) :
    a.1 ≤ b.1 := by
  rcases Sigma.Lex.le_def.mp h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem blowup_adj {cap : Vertex → ℕ} (a b : Copies cap) :
    Adj (blowupH cap) a b ↔ Adj pstarEdges a.1 b.1 := by
  rcases le_total a b with h | h
  · simp [Adj, TemplateCoverage.orderedEdge, blowupH, min_eq_left h, max_eq_right h,
      min_eq_left (label_le h), max_eq_right (label_le h)]
  · simp [Adj, TemplateCoverage.orderedEdge, blowupH, min_eq_right h, max_eq_left h,
      min_eq_right (label_le h), max_eq_left (label_le h)]

private theorem label_nonzero {cap : Vertex → ℕ} (hroot : cap 0 = 0) (v : Copies cap) :
    v.1 ≠ 0 := by
  intro h
  have hv : 0 < cap v.1 := Nat.zero_lt_of_lt v.2.isLt
  exact (Nat.ne_of_gt hv) ((congrArg cap h).trans hroot)

theorem blowup_common (cap : Vertex → ℕ) (hroot : cap 0 = 0)
    (hcore : ∀ i ∈ core, 7 * Fintype.card (Copies cap) ≤ 80 * cap i) :
    CommonFloor (blowupH cap) := by
  intro a b _ hab
  obtain ⟨c, hc, ha, hb⟩ := common_core a.1 b.1 (label_nonzero hroot a)
    (label_nonzero hroot b) (fun h => hab ((blowup_adj a b).mpr h))
  let emb : Fin (cap c) ↪ Copies cap := ⟨fun k => ⟨c, k⟩, by
    intro x y h
    cases h
    rfl⟩
  have hh : Finset.univ.map emb ⊆ common (blowupH cap) a b := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blowup_adj a (emb k)).mpr ha, (blowup_adj b (emb k)).mpr hb⟩
  have hcard := Finset.card_le_card hh
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  have hcard' : (cap c : ℝ) ≤ ((common (blowupH cap) a b).card : ℝ) := by exact_mod_cast hcard
  have hfloor : 7 * (Fintype.card (Copies cap) : ℝ) ≤ 80 * (cap c : ℝ) := by
    exact_mod_cast hcore c hc
  have hN : 0 ≤ (Fintype.card (Copies cap) : ℝ) := by positivity
  linarith

noncomputable def weights (cap : Vertex → ℕ) (v : Vertex) : ℝ :=
  (cap v : ℝ) / Fintype.card (Copies cap)

theorem weights_normalized (cap : Vertex → ℕ) (hroot : cap 0 = 0)
    (hN : 0 < Fintype.card (Copies cap))
    (hcore : ∀ i ∈ core, 7 * Fintype.card (Copies cap) ≤ 80 * cap i) :
    normalized (weights cap) := by
  have hNr : 0 < (Fintype.card (Copies cap) : ℝ) := by exact_mod_cast hN
  refine ⟨fun i => div_nonneg (by positivity) hNr.le, by simp [weights, hroot], ?_, ?_⟩
  · unfold weights
    rw [← Finset.sum_div, ← Nat.cast_sum, ← copies_card]
    exact div_self hNr.ne'
  · intro i hi
    apply (le_div_iff₀ hNr).mpr
    have hh : 7 * (Fintype.card (Copies cap) : ℝ) ≤ 80 * (cap i : ℝ) := by
      exact_mod_cast hcore i hi
    linarith

noncomputable def lifted (cap : Vertex → ℕ) (p : Index) (v : Copies cap) : ℝ :=
  ratio (weights cap) p v.1

private theorem weighted_ratio (cap : Vertex → ℕ) (hu : normalized (weights cap))
    (p : Index) (i : Vertex) :
    (cap i : ℝ) * ratio (weights cap) p i =
      (Fintype.card (Copies cap) : ℝ) * witness (weights cap) p i := by
  have hh := ratio_mass (weights cap) hu p i
  have hN : (Fintype.card (Copies cap) : ℝ) ≠ 0 := by
    intro hzero
    have hs := hu.2.2.1
    simp [weights, hzero] at hs
  unfold weights at hh
  have hh' : (cap i : ℝ) / ↑(Fintype.card (Copies cap)) * ratio (weights cap) p i =
      witness (weights cap) p i := hh
  rw [← hh']
  field_simp [hN]

private theorem sum_by_label (cap : Vertex → ℕ) (g : Vertex → ℝ) :
    (∑ v : Copies cap, g v.1) = ∑ i, (cap i : ℝ) * g i := by
  change (∑ v : Σ i : Vertex, Fin (cap i), g v.1) = _
  rw [Fintype.sum_sigma]
  simp

theorem lifted_half (cap : Vertex → ℕ) (hu : normalized (weights cap)) (p : Index) :
    FractionalHalf (lifted cap p) := by
  refine ⟨fun v => ratio_bounds (weights cap) hu p v.1, ?_⟩
  change (∑ v : Copies cap, ratio (weights cap) p v.1) = _
  rw [sum_by_label]
  simp_rw [weighted_ratio cap hu p]
  rw [← Finset.mul_sum, (witness_feasible (weights cap) hu p p.property).2]
  ring

private theorem blowup_energy (cap : Vertex → ℕ) (g : Vertex → ℝ) :
    energy (blowupH cap) (fun v => g v.1) =
      energy pstarEdges (fun i => (cap i : ℝ) * g i) := by
  let term := fun a b : Vertex => if (a, b) ∈ pstarEdges then g a * g b else 0
  calc
    _ = ∑ a : Copies cap, ∑ b : Copies cap, term a.1 b.1 := by
      simp [energy, blowupH, Finset.sum_filter, Fintype.sum_prod_type, term]
    _ = ∑ a : Copies cap, ∑ j : Vertex, (cap j : ℝ) * term a.1 j := by
      simp_rw [sum_by_label]
    _ = ∑ i : Vertex, (cap i : ℝ) * ∑ j : Vertex, (cap j : ℝ) * term i j :=
      sum_by_label cap (fun i => ∑ j : Vertex, (cap j : ℝ) * term i j)
    _ = _ := by
      have hf : pstarEdges = Finset.univ.filter (fun e : Vertex × Vertex => e ∈ pstarEdges) := by simp
      conv_rhs => unfold energy; rw [hf]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (cap i : ℝ) * ((cap j : ℝ) * term i j) =
        if (i, j) ∈ pstarEdges then (cap i : ℝ) * g i * ((cap j : ℝ) * g j) else 0
      dsimp [term]
      split_ifs <;> ring

private theorem base_energy (u : Vertex → ℝ) (hu : normalized u) (p : Index) :
    energy pstarEdges (witness u p) = energy clebschEdges (witness u p) := by
  have hzero : witness u p 0 = 0 := by
    have hw := (witness_feasible u hu p p.property).1 0
    rw [hu.2.1] at hw
    exact le_antisymm hw.2 hw.1
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  have h : e.1 = 0 ∨ e.2 = 0 := by
    by_contra! hh
    exact hn (Finset.mem_filter.mpr ⟨he, hh⟩)
  rcases h with h | h <;> simp [h, hzero]

theorem lifted_energy (cap : Vertex → ℕ) (hu : normalized (weights cap)) (p : Index) :
    energy (blowupH cap) (lifted cap p) =
      (Fintype.card (Copies cap) : ℝ)^2 * energy clebschEdges (witness (weights cap) p) := by
  change energy (blowupH cap) (fun v => ratio (weights cap) p v.1) = _
  rw [blowup_energy, ← base_energy (weights cap) hu p]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [weighted_ratio cap hu p e.1, weighted_ratio cap hu p e.2]
  ring

theorem lifted_mean (cap : Vertex → ℕ) (hu : normalized (weights cap)) :
    average (fun p : Index => energy (blowupH cap) (lifted cap p)) ≤
      (Fintype.card (Copies cap) : ℝ)^2 / 50 := by
  have hh := mean_witness_energy (weights cap) hu
  have hbase : (∑ p ∈ pairs, energy clebschEdges (witness (weights cap) p)) / 20 ≤ (1 : ℝ) / 50 := by
    linarith [sq_nonneg (leafMass (weights cap))]
  unfold average
  rw [index_card]
  simp_rw [lifted_energy cap hu]
  rw [← Finset.mul_sum, mul_div_assoc]
  have hsum : (∑ p : Index, energy clebschEdges (witness (weights cap) p)) =
      ∑ p ∈ pairs, energy clebschEdges (witness (weights cap) p) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach pairs (fun p => energy clebschEdges (witness (weights cap) p))
  rw [hsum, div_eq_mul_inv _ 50]
  exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hbase) (sq_nonneg _)

theorem lifted_edge_uniform (cap : Vertex → ℕ) (hN : 0 < Fintype.card (Copies cap))
    (hu : normalized (weights cap)) (e : Copies cap × Copies cap) (he : e ∈ blowupH cap) :
    1 / 80 ≤ edgeAverage (lifted cap) e := by
  have hweights (v : Copies cap) : 0 < weights cap v.1 := by
    have hcap : 0 < cap v.1 := Nat.zero_lt_of_lt v.2.isLt
    exact div_pos (by exact_mod_cast hcap) (by exact_mod_cast hN)
  exact residual_edge_uniform (weights cap) hu (e.1.1, e.2.1)
    (Finset.mem_filter.mp he).2 (hweights e.1) (hweights e.2)

/-- Transfer from a root-empty blowup of the residual Clebsch graph. -/
theorem petersen_transfer (cap : Vertex → ℕ) (hroot : cap 0 = 0)
    (hN : 0 < Fintype.card (Copies cap))
    (hcore : ∀ i ∈ core, 7 * Fintype.card (Copies cap) ≤ 80 * cap i)
    (G : Finset (Copies cap × Copies cap)) (hG : Ordered G) (htriangle : TriangleFree G)
    (C : Finset (Copies cap)) (hC : Covers C (G \ blowupH cap))
    (hsize : (C.card : ℝ) ≤ (Fintype.card (Copies cap) : ℝ) / 12960)
    (hdeg : ∀ v, ((incident (G \ blowupH cap) v).card : ℝ) ≤
      (Fintype.card (Copies cap) : ℝ) / 12960) :
    ∃ S : Finset (Copies cap), S.card = Fintype.card (Copies cap) / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card (Copies cap) : ℝ)^2 / 50 := by
  have hu := weights_normalized cap hroot hN hcore
  exact finite_transfer hN (blowupH cap) G hG htriangle (blowup_common cap hroot hcore)
    C hC hsize hdeg (lifted cap) (lifted_half cap hu) (lifted_mean cap hu)
    (lifted_edge_uniform cap hN hu)

end Erdos128Research.Clebsch.PetersenTransfer
