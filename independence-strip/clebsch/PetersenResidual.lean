import clebsch.PetersenCone

open scoped BigOperators

namespace Erdos128Research.Clebsch.Residual

abbrev Vertex := Fin 16
abbrev Leaf := Fin 5

def leaf : Leaf → Vertex := ![1, 2, 4, 8, 15]
def core : Finset Vertex := clebschCenterᶜ
def pairs : Finset (Leaf × Leaf) := Finset.univ.filter (fun p => p.1 ≠ p.2)

def adjacent (v w : Vertex) : Bool :=
  decide ((v.val ^^^ w.val) ∈ ({1, 2, 4, 8, 15} : Finset ℕ))

def good (i : Leaf) : Finset Vertex := core.filter (fun v => adjacent (leaf i) v = false)
def joint (p : Leaf × Leaf) : Finset Vertex :=
  (good p.1).filter (fun v => adjacent (leaf p.2) v = false)
def rest (p : Leaf × Leaf) : Finset Vertex := good p.1 \ joint p

def support (p : Leaf × Leaf) : Finset Vertex := insert (leaf p.1) (insert (leaf p.2) (good p.1))

def leafMass (u : Vertex → ℝ) : ℝ := ∑ i : Leaf, u (leaf i)
def A (u : Vertex → ℝ) (p : Leaf × Leaf) : ℝ := ∑ v ∈ joint p, u v
noncomputable def R (u : Vertex → ℝ) (p : Leaf × Leaf) : ℝ :=
  1 / 2 - A u p - u (leaf p.1) - u (leaf p.2) / 4

noncomputable def witness (u : Vertex → ℝ) (p : Leaf × Leaf) (v : Vertex) : ℝ :=
  if v = leaf p.1 then u v else
  if v = leaf p.2 then u v / 4 else
  if v ∈ joint p then u v else
  if v ∈ rest p then R u p / 3 else 0

def normalized (u : Vertex → ℝ) : Prop :=
  (∀ v, 0 ≤ u v) ∧ u 0 = 0 ∧ (∑ v, u v) = 1 ∧ (∀ v ∈ core, 7 / 80 ≤ u v)

private theorem leaf_inj : Function.Injective leaf := by
  exact (by decide : ∀ i j : Leaf, leaf i = leaf j → i = j)

private theorem leaf_nonzero (i : Leaf) : leaf i ≠ 0 :=
  (by decide : ∀ i : Leaf, leaf i ≠ 0) i

private theorem leaf_not_core (i : Leaf) : leaf i ∉ core :=
  (by decide : ∀ i : Leaf, leaf i ∉ core) i

private theorem leaf_set : (Finset.univ : Finset Leaf).image leaf = clebschLeaves := by decide

private theorem core_card : core.card = 10 := by decide
private theorem pairs_card : pairs.card = 20 := by decide

private theorem joint_sub (p : Leaf × Leaf) : joint p ⊆ core :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

private theorem rest_sub (p : Leaf × Leaf) : rest p ⊆ core :=
  (Finset.sdiff_subset).trans (Finset.filter_subset _ _)

private theorem joint_card (p : Leaf × Leaf) (hp : p ∈ pairs) : (joint p).card = 3 :=
  (by decide : ∀ p : Leaf × Leaf, p ∈ pairs → (joint p).card = 3) p hp

private theorem rest_card (p : Leaf × Leaf) (hp : p ∈ pairs) : (rest p).card = 3 :=
  (by decide : ∀ p : Leaf × Leaf, p ∈ pairs → (rest p).card = 3) p hp

private theorem core_incidence (v : Vertex) (hv : v ∈ core) :
    (pairs.filter (fun p => v ∈ joint p)).card = 6 :=
  (by decide : ∀ v : Vertex, v ∈ core →
    (pairs.filter (fun p => v ∈ joint p)).card = 6) v hv

private theorem joint_rest_disjoint (p : Leaf × Leaf) : Disjoint (joint p) (rest p) := by
  apply Finset.disjoint_left.mpr
  intro v hv hr
  exact (Finset.mem_sdiff.mp hr).2 hv

private theorem root_not_support (p : Leaf × Leaf) : (0 : Vertex) ∉ support p :=
  (by decide : ∀ p : Leaf × Leaf, (0 : Vertex) ∉ support p) p

private theorem good_partition (p : Leaf × Leaf) : joint p ∪ rest p = good p.1 :=
  Finset.union_sdiff_of_subset (Finset.filter_subset _ _)

private theorem split_mass (u : Vertex → ℝ) (h0 : u 0 = 0) (hm : ∑ v, u v = 1) :
    (∑ v ∈ core, u v) + leafMass u = 1 := by
  have hs := Finset.sum_add_sum_compl clebschCenter u
  have hh : (∑ v ∈ clebschCenter, u v) = leafMass u := by
    rw [clebschCenter, Finset.sum_insert (by decide : (0 : Vertex) ∉ clebschLeaves),
      h0, zero_add, ← leaf_set, Finset.sum_image leaf_inj.injOn]
    rfl
  rw [hh, hm] at hs
  exact (add_comm _ _).trans hs

private theorem pair_members {p : Leaf × Leaf} (hp : p ∈ pairs) : leaf p.1 ≠ leaf p.2 :=
  fun h => (Finset.mem_filter.mp hp).2 (leaf_inj h)

private theorem witness_first (u : Vertex → ℝ) (p : Leaf × Leaf) :
    witness u p (leaf p.1) = u (leaf p.1) := by simp [witness]

private theorem witness_second (u : Vertex → ℝ) (p : Leaf × Leaf) (hp : p ∈ pairs) :
    witness u p (leaf p.2) = u (leaf p.2) / 4 := by
  simp [witness, (pair_members hp).symm]

private theorem witness_joint (u : Vertex → ℝ) (p : Leaf × Leaf) {v : Vertex}
    (h : v ∈ joint p) : witness u p v = u v := by
  have hv := joint_sub p h
  have h1 : v ≠ leaf p.1 := fun eq => leaf_not_core p.1 (eq ▸ hv)
  have h2 : v ≠ leaf p.2 := fun eq => leaf_not_core p.2 (eq ▸ hv)
  simp [witness, h1, h2, h]

private theorem witness_rest (u : Vertex → ℝ) (p : Leaf × Leaf) {v : Vertex}
    (h : v ∈ rest p) : witness u p v = R u p / 3 := by
  have hv := rest_sub p h
  have h1 : v ≠ leaf p.1 := fun eq => leaf_not_core p.1 (eq ▸ hv)
  have h2 : v ≠ leaf p.2 := fun eq => leaf_not_core p.2 (eq ▸ hv)
  simp [witness, h1, h2, h, (Finset.mem_sdiff.mp h).2]

private theorem witness_outside (u : Vertex → ℝ) (p : Leaf × Leaf) {v : Vertex}
    (h : v ∉ support p) : witness u p v = 0 := by
  have hh : v ≠ leaf p.1 ∧ v ≠ leaf p.2 ∧ v ∉ good p.1 := by
    simpa [support, not_or] using h
  have hJ : v ∉ joint p := fun hv => hh.2.2 (Finset.mem_filter.mp hv).1
  have hD : v ∉ rest p := fun hv => hh.2.2 (Finset.mem_sdiff.mp hv).1
  simp [witness, hh.1, hh.2.1, hJ, hD]

private theorem R_bounds (u : Vertex → ℝ) (hu : normalized u)
    (p : Leaf × Leaf) (hp : p ∈ pairs) : 9 / 80 ≤ R u p ∧ R u p ≤ 19 / 80 := by
  have hlow : (3 : ℝ) * (7 / 80) ≤ A u p := by
    calc
      _ = ∑ _v ∈ joint p, (7 / 80 : ℝ) := by simp [joint_card p hp]
      _ ≤ _ := Finset.sum_le_sum fun v hv => hu.2.2.2 v (joint_sub p hv)
  have hcompl : (core \ joint p).card = 7 := by
    rw [Finset.card_sdiff_of_subset (joint_sub p), core_card, joint_card p hp]
  have hout : (7 : ℝ) * (7 / 80) ≤ ∑ v ∈ core \ joint p, u v := by
    calc
      _ = ∑ _v ∈ core \ joint p, (7 / 80 : ℝ) := by simp [hcompl]
      _ ≤ _ := Finset.sum_le_sum fun v hv => hu.2.2.2 v (Finset.mem_sdiff.mp hv).1
  have hparts := Finset.sum_sdiff (f := u) (joint_sub p)
  have h1 : u (leaf p.1) + u (leaf p.2) ≤ leafMass u := by
    have hpair : ∑ i ∈ ({p.1, p.2} : Finset Leaf), u (leaf i) =
        u (leaf p.1) + u (leaf p.2) := by simp [(Finset.mem_filter.mp hp).2]
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu.1 _)
  have := split_mass u hu.2.1 hu.2.2.1
  unfold R A
  unfold A at hlow
  constructor <;> linarith [hu.1 (leaf p.1), hu.1 (leaf p.2)]

/-- Every ordered pair of distinct leaves gives a feasible residual half. -/
theorem witness_feasible (u : Vertex → ℝ) (hu : normalized u)
    (p : Leaf × Leaf) (hp : p ∈ pairs) : Feasible u (witness u p) (1 / 2) := by
  have hR := R_bounds u hu p hp
  have hgood₁ : leaf p.1 ∉ good p.1 := fun h => leaf_not_core _ (Finset.mem_filter.mp h).1
  have hgood₂ : leaf p.2 ∉ good p.1 := fun h => leaf_not_core _ (Finset.mem_filter.mp h).1
  refine ⟨?_, ?_⟩
  · intro v
    by_cases h1 : v = leaf p.1
    · subst v
      rw [witness_first]
      exact ⟨hu.1 _, le_rfl⟩
    by_cases h2 : v = leaf p.2
    · subst v
      rw [witness_second u p hp]
      constructor <;> linarith [hu.1 (leaf p.2)]
    by_cases hJ : v ∈ joint p
    · rw [witness_joint u p hJ]
      exact ⟨hu.1 _, le_rfl⟩
    by_cases hD : v ∈ rest p
    · rw [witness_rest u p hD]
      constructor <;> linarith [hu.2.2.2 v (rest_sub p hD)]
    · simp [witness, h1, h2, hJ, hD, hu.1 v]
  · have hsup : (∑ v ∈ support p, witness u p v) = ∑ v, witness u p v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv => witness_outside u p hv
    rw [← hsup, support, Finset.sum_insert, Finset.sum_insert]
    · rw [witness_first, witness_second u p hp, ← good_partition p,
        Finset.sum_union (joint_rest_disjoint p)]
      have hJ : ∑ v ∈ joint p, witness u p v = A u p :=
        Finset.sum_congr rfl fun v hv => witness_joint u p hv
      have hD : ∑ v ∈ rest p, witness u p v = R u p := by
        calc
          _ = ∑ _v ∈ rest p, R u p / 3 :=
            Finset.sum_congr rfl fun v hv => witness_rest u p hv
          _ = _ := by simp [rest_card p hp]; ring
      rw [hJ, hD]
      unfold R
      ring
    · exact hgood₂
    · simp [pair_members hp, hgood₁]


private def orderedEdge (v w : Vertex) : Vertex × Vertex := (min v w, max v w)
private def mate (i : Leaf) (v : Vertex) : Vertex := Fin.ofNat 16 (v.val ^^^ (leaf i).val)
private def matchedEdge (i : Leaf) (v : Vertex) := orderedEdge v (mate i v)
private def leafEdge (j : Leaf) (v : Vertex) := orderedEdge (leaf j) v

private theorem mate_rest (p : Leaf × Leaf) (hp : p ∈ pairs) (v : Vertex) (hv : v ∈ joint p) :
    mate p.1 v ∈ rest p :=
  (by decide : ∀ (p : Leaf × Leaf) (v : Vertex), p ∈ pairs → v ∈ joint p →
      mate p.1 v ∈ rest p) p v hp hv

private theorem matched_inj (p : Leaf × Leaf) (hp : p ∈ pairs) :
    Set.InjOn (matchedEdge p.1) (joint p : Set Vertex) := by
  have h : ∀ (p : Leaf × Leaf) (u v : Vertex), p ∈ pairs → u ∈ joint p → v ∈ joint p →
      matchedEdge p.1 u = matchedEdge p.1 v → u = v := by decide
  exact fun _ hu _ hv heq => h p _ _ hp hu hv heq

private theorem leaf_edge_inj (j : Leaf) : Function.Injective (leafEdge j) := by
  have h : ∀ (j : Leaf) (u v : Vertex), leafEdge j u = leafEdge j v → u = v := by decide
  exact h j

private theorem supported_edges (p : Leaf × Leaf) (hp : p ∈ pairs) :
    clebschEdges.filter (fun e => e.1 ∈ support p ∧ e.2 ∈ support p) =
      (joint p).image (matchedEdge p.1) ∪ (rest p).image (leafEdge p.2) := by
  have h : ∀ p : Leaf × Leaf, p ∈ pairs →
      clebschEdges.filter (fun e => e.1 ∈ support p ∧ e.2 ∈ support p) =
        (joint p).image (matchedEdge p.1) ∪ (rest p).image (leafEdge p.2) := by decide +kernel
  exact h p hp

private theorem supported_edges_disjoint (p : Leaf × Leaf) (hp : p ∈ pairs) :
    Disjoint ((joint p).image (matchedEdge p.1)) ((rest p).image (leafEdge p.2)) :=
  (by decide : ∀ p : Leaf × Leaf, p ∈ pairs →
    Disjoint ((joint p).image (matchedEdge p.1)) ((rest p).image (leafEdge p.2))) p hp

private theorem ordered_product (x : Vertex → ℝ) (v w : Vertex) :
    x (orderedEdge v w).1 * x (orderedEdge v w).2 = x v * x w := by
  rcases le_total v w with h | h
  · simp [orderedEdge, min_eq_left h, max_eq_right h]
  · simp [orderedEdge, min_eq_right h, max_eq_left h, mul_comm]

/-- Exact energy of each of the twenty residual witnesses. -/
theorem witness_energy (u : Vertex → ℝ) (p : Leaf × Leaf) (hp : p ∈ pairs) :
    energy clebschEdges (witness u p) = R u p * (A u p / 3 + u (leaf p.2) / 4) := by
  let x := witness u p
  let cost := fun e : Vertex × Vertex => x e.1 * x e.2
  let eS := clebschEdges.filter (fun e => e.1 ∈ support p ∧ e.2 ∈ support p)
  have hS : ∑ e ∈ eS, cost e = energy clebschEdges x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hn
    by_cases h1 : e.1 ∈ support p
    · have h2 : e.2 ∉ support p := fun h2 => hn (Finset.mem_filter.mpr ⟨he, h1, h2⟩)
      simp [cost, x, witness_outside u p h2]
    · simp [cost, x, witness_outside u p h1]
  change energy clebschEdges x = _
  rw [← hS, show eS = _ from supported_edges p hp, Finset.sum_union (supported_edges_disjoint p hp),
    Finset.sum_image (matched_inj p hp), Finset.sum_image (leaf_edge_inj p.2).injOn]
  have hJ : (∑ v ∈ joint p, cost (matchedEdge p.1 v)) = A u p * (R u p / 3) := by
    unfold A
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    exact (ordered_product x v (mate p.1 v)).trans (by
      simp [x, witness_joint u p hv, witness_rest u p (mate_rest p hp v hv)])
  have hD : (∑ v ∈ rest p, cost (leafEdge p.2 v)) = (u (leaf p.2) / 4) * R u p := by
    calc
      _ = ∑ _v ∈ rest p, (u (leaf p.2) / 4) * (R u p / 3) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (ordered_product x (leaf p.2) v).trans (by
          rw [show x = witness u p from rfl, witness_second u p hp, witness_rest u p hv])
      _ = _ := by simp [rest_card p hp]; ring
  rw [hJ, hD]
  ring


private theorem sum_pairs (f : Leaf × Leaf → ℝ) :
    (∑ p ∈ pairs, f p) = (∑ p, f p) - ∑ i : Leaf, f (i, i) := by
  let diag : Leaf → Leaf × Leaf := fun i => (i, i)
  have hdiag : Finset.univ.filter (fun p : Leaf × Leaf => ¬p.1 ≠ p.2) =
      Finset.univ.image diag := by
    exact (by decide : Finset.univ.filter (fun p : Leaf × Leaf => ¬p.1 ≠ p.2) =
      Finset.univ.image (fun i : Leaf => (i, i)))
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : Leaf × Leaf => p.1 ≠ p.2) (f := f)
  have hi : Function.Injective diag := fun _ _ hh => congrArg Prod.fst hh
  rw [hdiag, Finset.sum_image hi.injOn] at h
  change (∑ p ∈ pairs, f p) + (∑ i : Leaf, f (i, i)) = ∑ p, f p at h
  linarith

private theorem sum_first (f : Leaf → ℝ) :
    (∑ p ∈ pairs, f p.1) = 4 * ∑ i, f i := by
  rw [sum_pairs, Fintype.sum_prod_type]
  simp [← Finset.mul_sum]
  ring

private theorem sum_second (f : Leaf → ℝ) :
    (∑ p ∈ pairs, f p.2) = 4 * ∑ i, f i := by
  rw [sum_pairs, Fintype.sum_prod_type_right]
  simp [← Finset.mul_sum]
  ring

private theorem sum_A (u : Vertex → ℝ) (hu : normalized u) :
    (∑ p ∈ pairs, A u p) = 6 * (1 - leafMass u) := by
  classical
  calc
    _ = ∑ p ∈ pairs, ∑ v ∈ core, if v ∈ joint p then u v else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      have h : core.filter (· ∈ joint p) = joint p := by
        ext v
        exact Finset.mem_filter.trans ⟨And.right, fun hv => ⟨joint_sub p hv, hv⟩⟩
      rw [← Finset.sum_filter, h]
      rfl
    _ = ∑ v ∈ core, ∑ p ∈ pairs, if v ∈ joint p then u v else 0 := Finset.sum_comm
    _ = ∑ v ∈ core, 6 * u v := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_filter]
      simp [core_incidence v hv]
    _ = _ := by
      rw [← Finset.mul_sum]
      linarith [split_mass u hu.2.1 hu.2.2.1]

private theorem sum_A_sq (u : Vertex → ℝ) (hu : normalized u) :
    3 / 5 * (1 - leafMass u)^2 ≤ (∑ p ∈ pairs, (A u p)^2) / 3 := by
  let μ := 3 / 10 * (1 - leafMass u)
  have h :
      0 ≤ ∑ p ∈ pairs, ((A u p)^2 - (2 * μ) * A u p + μ^2) := by
    apply Finset.sum_nonneg
    intro p _
    nlinarith [sq_nonneg (A u p - μ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, pairs_card, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [sum_A u hu] at h
  dsimp [μ] at h
  nlinarith

private theorem sum_mixed (u : Vertex → ℝ) (hu : normalized u) :
    7 / 10 * leafMass u ≤
      (∑ p ∈ pairs, A u p * (u (leaf p.1) + u (leaf p.2))) / 3 := by
  let y := fun i => u (leaf i)
  have hh : ∀ p ∈ pairs, 21 / 80 ≤ A u p := by
    intro p hp
    calc
      _ = ∑ _v ∈ joint p, (7 / 80 : ℝ) := by norm_num [joint_card p hp]
      _ ≤ _ := Finset.sum_le_sum fun v hv => hu.2.2.2 v (joint_sub p hv)
  have hh' : (∑ p ∈ pairs, (21 / 80 : ℝ) * (y p.1 + y p.2)) ≤
      ∑ p ∈ pairs, A u p * (y p.1 + y p.2) :=
    Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (hh p hp) (add_nonneg (hu.1 _) (hu.1 _))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_first, sum_second] at hh'
  change 7 / 10 * (∑ i, y i) ≤ (∑ p ∈ pairs, A u p * (y p.1 + y p.2)) / 3
  linarith

private theorem sum_leaf_quad (y : Leaf → ℝ) :
    (∑ p ∈ pairs, (y p.1 + y p.2 / 4) * (y p.2 / 4)) = (∑ i, y i)^2 / 4 := by
  have hterm (p : Leaf × Leaf) :
      (y p.1 + y p.2 / 4) * (y p.2 / 4) =
        (y p.1 * y p.2) * (1 / 4) + (y p.2 * y p.2) * (1 / 16) := by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_second (fun i => y i * y i), sum_pairs (fun p => y p.1 * y p.2)]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The energy mean of the twenty residual witnesses has the stated quadratic slack. -/
theorem mean_witness_energy (u : Vertex → ℝ) (hu : normalized u) :
    (∑ p ∈ pairs, energy clebschEdges (witness u p)) / 20 ≤
      1 / 50 - 17 * (leafMass u)^2 / 400 := by
  let y := fun i => u (leaf i)
  have hY : (∑ i, y i) = leafMass u := rfl
  have hterm (p : Leaf × Leaf) (hp : p ∈ pairs) :
      energy clebschEdges (witness u p) =
        A u p / 6 + y p.2 / 8 - (A u p)^2 / 3 -
        A u p * (y p.1 + y p.2) / 3 - (y p.1 + y p.2 / 4) * (y p.2 / 4) := by
    rw [witness_energy u p hp, R]
    dsimp [y]
    ring
  have hsplit :
      (∑ p ∈ pairs, energy clebschEdges (witness u p)) =
      (∑ p ∈ pairs, A u p) / 6 + (∑ p ∈ pairs, y p.2) / 8 -
      (∑ p ∈ pairs, (A u p)^2) / 3 -
      (∑ p ∈ pairs, A u p * (y p.1 + y p.2)) / 3 -
      ∑ p ∈ pairs, (y p.1 + y p.2 / 4) * (y p.2 / 4) := by
    calc
      _ = ∑ p ∈ pairs, (A u p / 6 + y p.2 / 8 - (A u p)^2 / 3 -
          A u p * (y p.1 + y p.2) / 3 - (y p.1 + y p.2 / 4) * (y p.2 / 4)) :=
        Finset.sum_congr rfl hterm
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsplit, sum_A u hu, sum_second y, sum_leaf_quad y, hY]
  have hmix := sum_mixed u hu
  change 7 / 10 * leafMass u ≤
    (∑ p ∈ pairs, A u p * (y p.1 + y p.2)) / 3 at hmix
  nlinarith [sum_A_sq u hu]

/-- Each leaf contributes exactly one fourth of its cap in the uniform witness mean. -/
theorem mean_witness_leaf (u : Vertex → ℝ) (i : Leaf) :
    (∑ p ∈ pairs, witness u p (leaf i)) / 20 = u (leaf i) / 4 := by
  have hterm (p : Leaf × Leaf) (hp : p ∈ pairs) :
      witness u p (leaf i) = (if p.1 = i then u (leaf i) else 0) +
        (if p.2 = i then u (leaf i) / 4 else 0) := by
    have hn := (Finset.mem_filter.mp hp).2
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ i := fun h => hn (h1.trans h.symm)
      simp [witness, h1, h2]
    by_cases h2 : p.2 = i
    · have h1' : leaf i ≠ leaf p.1 := fun h => h1 (leaf_inj h).symm
      simp [witness, h1, h1', h2]
    · have h1' : leaf i ≠ leaf p.1 := fun h => h1 (leaf_inj h).symm
      have h2' : leaf i ≠ leaf p.2 := fun h => h2 (leaf_inj h).symm
      have hJ : leaf i ∉ joint p := fun h => leaf_not_core i (joint_sub p h)
      have hD : leaf i ∉ rest p := fun h => leaf_not_core i (rest_sub p h)
      simp [witness, h1, h2, h1', h2', hJ, hD]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_first (fun j => if j = i then u (leaf i) else 0),
    sum_second (fun j => if j = i then u (leaf i) / 4 else 0)]
  simp
  ring


noncomputable def residual (w : Vertex → ℝ) (v : Vertex) : ℝ :=
  if v = 0 then 0 else w v / (1 - w 0)

noncomputable def restore (s : ℝ) (x : Vertex → ℝ) (v : Vertex) : ℝ :=
  if v = 0 then s / 2 else (1 - s) * x v

noncomputable def restoredWitness (w : Vertex → ℝ) (p : Leaf × Leaf) : Vertex → ℝ :=
  restore (w 0) (witness (residual w) p)

private theorem T_mul_residual (w : Vertex → ℝ) (hs : w 0 < 1) {v : Vertex} (hv : v ≠ 0) :
    (1 - w 0) * residual w v = w v := by
  rw [residual, ite_eq_right hv, mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')]

/-- Deleting the root and normalizing puts the weights in the residual regime. -/
theorem normalize_residual (w : Vertex → ℝ) (hw : ∀ v, 0 ≤ w v)
    (htotal : ∑ v, w v = 1) (hs : w 0 < 1)
    (hcore : ∀ v ∈ core, 7 * (1 - w 0) ≤ 80 * w v) :
    normalized (residual w) := by
  let T := 1 - w 0
  have hT : 0 < T := sub_pos.mpr hs
  have hroot : residual w 0 = 0 := by simp [residual]
  refine ⟨?_, hroot, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · simp [residual, hv]
    · rw [residual, ite_eq_right hv]
      exact div_nonneg (hw v) hT.le
  · have hErase (f : Vertex → ℝ) :
        (∑ v ∈ Finset.univ.erase (0 : Vertex), f v) + f 0 = ∑ v, f v :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    have hscaled : T * (∑ v, residual w v) = T * 1 := by
      rw [← hErase (residual w), hroot, add_zero, Finset.mul_sum, mul_one]
      calc
        _ = ∑ v ∈ Finset.univ.erase (0 : Vertex), w v :=
          Finset.sum_congr rfl fun v hv => T_mul_residual w hs (Finset.mem_erase.mp hv).1
        _ = _ := by
          have h := hErase w
          rw [htotal] at h
          dsimp [T]
          linarith
    exact mul_left_cancel₀ hT.ne' hscaled
  · intro v hv
    have hv0 : v ≠ 0 := by
      intro hh
      subst v
      exact (by decide : (0 : Vertex) ∉ core) hv
    rw [residual, ite_eq_right hv0]
    apply (le_div_iff₀ hT).2
    linarith [hcore v hv]

private theorem witness_root_zero (u : Vertex → ℝ) (p : Leaf × Leaf) :
    witness u p 0 = 0 :=
  witness_outside u p (root_not_support p)

/-- Restoring half of the root mass gives a feasible half at original scale. -/
theorem restored_feasible (w : Vertex → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : w 0 < 1)
    (hu : normalized (residual w)) (p : Leaf × Leaf) (hp : p ∈ pairs) :
    Feasible w (restoredWitness w p) (1 / 2) := by
  let T := 1 - w 0
  let x := witness (residual w) p
  have hT : 0 < T := sub_pos.mpr hs
  have hx := witness_feasible (residual w) hu p hp
  have hx0 : x 0 = 0 := witness_root_zero _ _
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · subst v
      simp only [restoredWitness, restore, ite_true]
      constructor <;> linarith [hw 0]
    · rw [restoredWitness, restore, ite_eq_right hv]
      exact ⟨mul_nonneg hT.le (hx.1 v).1, (mul_le_mul_of_nonneg_left (hx.1 v).2 hT.le).trans_eq
        (T_mul_residual w hs hv)⟩
  · have hy (v : Vertex) :
        restoredWitness w p v = T * x v + (if v = 0 then w 0 / 2 else 0) := by
      by_cases hv : v = 0
      · subst v
        simp [restoredWitness, restore, hx0]
      · simp [restoredWitness, restore, hv, T, x]
    simp_rw [hy]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change T * (∑ v, x v) + _ = _
    rw [show (∑ v, x v) = 1 / 2 from hx.2]
    simp [T]
    ring

private theorem root_edges :
    clebschEdges.filter (fun e => e.1 = 0) =
      clebschLeaves.image (fun v => ((0 : Vertex), v)) := by decide

/-- The root restoration adds exactly its products with the selected leaf masses. -/
theorem restore_energy (s : ℝ) (x : Vertex → ℝ) (hx : x 0 = 0) :
    energy clebschEdges (restore s x) =
      (1 - s)^2 * energy clebschEdges x + (s * (1 - s) / 2) * leafMass x := by
  have hterm (e : Vertex × Vertex) (he : e ∈ clebschEdges) :
      restore s x e.1 * restore s x e.2 =
        (1 - s)^2 * (x e.1 * x e.2) +
          (if e.1 = 0 then (s * (1 - s) / 2) * x e.2 else 0) := by
    have hlt := (Finset.mem_filter.mp he).2.1
    have hsecond : e.2 ≠ 0 := by
      intro hh
      rw [hh] at hlt
      exact not_lt_zero hlt
    by_cases hfirst : e.1 = 0
    · simp [restore, hfirst, hsecond, hx]
      ring
    · simp [restore, hfirst, hsecond]
      ring
  unfold energy
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, root_edges, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h),
    ← Finset.mul_sum]
  congr 1

private theorem mul_leafMass (w : Vertex → ℝ) (hs : w 0 < 1) :
    (1 - w 0) * leafMass (residual w) = leafMass w := by
  unfold leafMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => T_mul_residual w hs (leaf_nonzero i))

/-- Mean energy at the original scale, before the final comparison with 1/50. -/
theorem restored_mean (w : Vertex → ℝ) (hs : w 0 < 1)
    (hu : normalized (residual w)) :
    (∑ p ∈ pairs, energy clebschEdges (restoredWitness w p)) / 20 ≤
      (1 - w 0)^2 / 50 - 17 * (leafMass w)^2 / 400 + w 0 * leafMass w / 8 := by
  let u := residual w
  let s := w 0
  let T := 1 - s
  have hleaf : (∑ p ∈ pairs, leafMass (witness u p)) = 5 * leafMass u := by
    unfold leafMass
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    linarith [mean_witness_leaf u i]
  have hsum : (∑ p ∈ pairs, energy clebschEdges (restoredWitness w p)) =
      T^2 * (∑ p ∈ pairs, energy clebschEdges (witness u p)) +
        (s * T / 2) * (5 * leafMass u) := by
    simp_rw [restoredWitness, restore_energy _ _ (witness_root_zero _ _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hleaf]
  rw [hsum, ← mul_leafMass w hs]
  change (T^2 * (∑ p ∈ pairs, energy clebschEdges (witness u p)) +
        s * T / 2 * (5 * leafMass u)) / 20 ≤
      T^2 / 50 - 17 * (T * leafMass u)^2 / 400 + s * (T * leafMass u) / 8
  have h := mul_le_mul_of_nonneg_left (mean_witness_energy u hu) (sq_nonneg T)
  linarith only [h]

theorem restored_bound (w : Vertex → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hs : w 0 < 1) (hu : normalized (residual w)) :
    (1 - w 0)^2 / 50 - 17 * (leafMass w)^2 / 400 + w 0 * leafMass w / 8 ≤ 1 / 50 := by
  let u := residual w
  let T := 1 - w 0
  have hT : 0 ≤ T := (sub_pos.mpr hs).le
  have hcore : (10 : ℝ) * (7 / 80) ≤ ∑ v ∈ core, u v := by
    calc
      _ = ∑ _v ∈ core, (7 / 80 : ℝ) := by simp [core_card]
      _ ≤ _ := Finset.sum_le_sum hu.2.2.2
  have hY : leafMass u ≤ 1 / 8 := by
    linarith [split_mass u hu.2.1 hu.2.2.1]
  have hW : leafMass w ≤ T / 8 := by
    rw [← mul_leafMass w hs]
    exact (mul_le_mul_of_nonneg_left hY hT).trans_eq (by ring)
  have hW' := mul_le_mul_of_nonneg_left hW (hw 0)
  have hneg : 0 ≤ 17 * (leafMass w)^2 / 400 := by positivity
  have hst := mul_nonneg (hw 0) hT
  change T^2 / 50 - 17 * (leafMass w)^2 / 400 + w 0 * leafMass w / 8 ≤ 1 / 50
  dsimp [T] at *
  nlinarith [hw 0]

/-- Clebsch weights with the specified residual core floor have a sparse half. -/
theorem petersen_residual_half (w : Vertex → ℝ) (hw : ∀ v, 0 ≤ w v)
    (htotal : ∑ v, w v = 1) (hcore : ∀ v ∈ core, 80 * w v ≥ 7 * (1 - w 0)) :
    ∃ x, Feasible w x (1 / 2) ∧ energy clebschEdges x ≤ 1 / 50 := by
  have hroot : w 0 ≤ 1 := by
    calc
      _ ≤ ∑ v, w v := Finset.single_le_sum (fun v _ => hw v) (Finset.mem_univ 0)
      _ = _ := htotal
  rcases lt_or_eq_of_le hroot with hs | hs
  · have hu := normalize_residual w hw htotal hs hcore
    have hmean := (restored_mean w hs hu).trans (restored_bound w hw hs hu)
    have hwitness : ∃ p ∈ pairs, energy clebschEdges (restoredWitness w p) ≤ 1 / 50 := by
      by_contra! hbad
      have hpos : pairs.Nonempty := by decide
      have hsum : (∑ _p ∈ pairs, (1 / 50 : ℝ)) <
          ∑ p ∈ pairs, energy clebschEdges (restoredWitness w p) :=
        Finset.sum_lt_sum_of_nonempty hpos hbad
      norm_num [pairs_card] at hsum
      linarith
    obtain ⟨p, hp, hc⟩ := hwitness
    exact ⟨restoredWitness w p, restored_feasible w hw hs hu p hp, hc⟩
  · let x := restore 1 (fun _ => 0)
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro v
      by_cases hv : v = 0
      · subst v
        simp [x, restore, hs]
        norm_num
      · simp [x, restore, hv, hw v]
    · simp [x, restore]
    · rw [show energy clebschEdges x = _ from restore_energy 1 (fun _ => 0) rfl]
      norm_num

/-- The same regime gives a sparse floor-half in the finite integer blowup. -/
theorem petersen_residual_blowup (cap : Vertex → ℕ) (N : ℕ) (hN : 0 < N)
    (htotal : ∑ v, cap v = N)
    (hcore : ∀ v ∈ core, 80 * (cap v : ℝ) ≥ 7 * ((N : ℝ) - cap 0)) :
    ∃ k : Vertex → ℕ, (∀ v, k v ≤ cap v) ∧ (∑ v, k v) = N / 2 ∧
      (Fintype.card (Σ e : ↥clebschEdges, Fin (k e.val.1) × Fin (k e.val.2)) : ℝ) ≤
        (N : ℝ)^2 / 50 := by
  let w : Vertex → ℝ := fun v => (cap v : ℝ) / N
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : ∑ v, w v = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, htotal]
    exact mul_inv_cancel₀ hNr.ne'
  have hc : ∀ v ∈ core, 80 * w v ≥ 7 * (1 - w 0) := by
    intro v hv
    apply (mul_le_mul_iff_right₀ hNr).mp
    dsimp [w]
    calc
      _ = 7 * ((N : ℝ) - cap 0) := by
        rw [mul_left_comm (N : ℝ) 7, mul_sub, mul_one,
          mul_comm (N : ℝ), div_mul_cancel₀ _ hNr.ne']
      _ ≤ 80 * (cap v : ℝ) := hcore v hv
      _ = _ := by
        rw [mul_left_comm (N : ℝ) 80, mul_comm (N : ℝ), div_mul_cancel₀ _ hNr.ne']
  obtain ⟨x, hx, hbound⟩ := petersen_residual_half w (fun v => by dsimp [w]; positivity) hw hc
  have hloop : ∀ e ∈ clebschEdges, e.1 ≠ e.2 :=
    fun e h => ne_of_lt (Finset.mem_filter.mp h).2.1
  obtain ⟨k, hk, hm, hround⟩ := round_blowup_half clebschEdges hloop cap N (N / 2)
    hN (by omega) hx
  refine ⟨k, hk, hm, ?_⟩
  rw [blowup_edge_count]
  exact hround.trans (by
    simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hbound (sq_nonneg (N : ℝ)))

#print axioms witness_feasible
#print axioms witness_energy
#print axioms mean_witness_energy
#print axioms mean_witness_leaf
#print axioms normalize_residual
#print axioms restored_feasible
#print axioms restore_energy
#print axioms restored_mean
#print axioms restored_bound
#print axioms petersen_residual_half
#print axioms petersen_residual_blowup

end Erdos128Research.Clebsch.Residual
