import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos128Research.Clebsch.RepresentativeEdit

private theorem expect_product_univ {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    (𝔼 p : A × B, f p.1 p.2) = 𝔼 a, 𝔼 b, f a b := by
  classical
  simpa [Finset.univ_product_univ] using
    (Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset B) f)

private theorem expect_eval {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : I) (f : A i → ℝ) :
    (𝔼 p : ((i : I) → A i), f (p i)) = 𝔼 a, f a := by
  classical
  let e := Equiv.piSplitAt i A
  rw [Fintype.expect_equiv e (fun p => f (p i)) (fun p => f p.1) (fun _ => rfl),
    expect_product_univ (fun a (_ : (j : { j // j ≠ i }) → A j) => f a)]
  simp only [Fintype.expect_const]

private theorem expect_eval₂ {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i j : I) (hij : j ≠ i)
    (f : A i → A j → ℝ) :
    (𝔼 p : ((i : I) → A i), f (p i) (p j)) = 𝔼 a, 𝔼 b, f a b := by
  classical
  let e := Equiv.piSplitAt i A
  rw [Fintype.expect_equiv e (fun p => f (p i) (p j))
    (fun p => f p.1 (p.2 ⟨j, hij⟩)) (fun _ => rfl),
    expect_product_univ (fun a (p : (j : { j // j ≠ i }) → A j) =>
      f a (p ⟨j, hij⟩))]
  exact Finset.expect_congr rfl fun a _ => expect_eval (A := fun k : { k // k ≠ i } => A k.val) ⟨j, hij⟩ (f a)

variable {V I : Type*} [Fintype V] [Fintype I]

/-- A type of representatives of the fiber with label `i`. -/
abbrev Fiber (label : V → I) (i : I) := {v : V // label v = i}

noncomputable local instance fiberFintype (label : V → I) (i : I) :
    Fintype (Fiber label i) := Fintype.ofFinite _

/-- The adjacency indicator, viewed as a real number for finite averaging. -/
noncomputable def bit (G : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact if G.Adj x y then 1 else 0

omit [Fintype V] in
private theorem bit_symm (G : SimpleGraph V) (x y : V) :
    bit G x y = bit G y x := by
  classical
  simp [bit, G.adj_comm]

/-- Average within-fiber row disagreement, summed over original vertices. -/
noncomputable def dispersion (G : SimpleGraph V) (label : V → I) : ℝ :=
  ∑ x, 𝔼 a : Fiber label (label x), ∑ y, |bit G x y - bit G a y|

/-- Ordered disagreement count. For simple graphs each changed unordered edge
contributes exactly two. -/
noncomputable def orderedEdits (G H : SimpleGraph V) : ℝ :=
  ∑ x, ∑ y, |bit G x y - bit H x y|

/-- Pull back the induced graph on one actual representative of each label. -/
def representativeGraph (G : SimpleGraph V) (label : V → I)
    (p : ∀ i, Fiber label i) : SimpleGraph V :=
  G.comap (fun x => (p (label x)).val)

private theorem sum_expect_fiber (label : V → I) (f : V → ℝ) :
    (∑ x, 𝔼 a : Fiber label (label x), f a) = ∑ x, f x := by
  classical
  let e : V ≃ (i : I) × Fiber label i :=
    { toFun := fun x => ⟨label x, ⟨x, rfl⟩⟩
      invFun := fun a => a.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨i, v, rfl⟩; rfl }
  calc
    _ = ∑ p : (i : I) × Fiber label i, 𝔼 a : Fiber label p.1, f a :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ p : (i : I) × Fiber label i, f p.2 := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : Nonempty (Fiber label i)
      · let _ := h
        have hc : (Fintype.card (Fiber label i) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        change (∑ _x : Fiber label i, 𝔼 a : Fiber label i, f a) = _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.expect_univ,
          NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, ← mul_assoc,
          mul_inv_cancel₀ hc, one_mul]
      · let _ : IsEmpty (Fiber label i) := not_nonempty_iff.mp h
        simp
    _ = _ := (Fintype.sum_equiv e f _ (fun _ => rfl)).symm

private theorem expect_mono_real {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : (𝔼 a, f a) ≤ 𝔼 a, g a := by
  simp only [Finset.expect, NNRat.smul_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (NNRat.cast_nonneg _)

private theorem exists_le_expect {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, f a ≤ 𝔼 b, f b := by
  classical
  obtain ⟨a, _, h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, ?_⟩
  have hh := expect_mono_real (f := fun _ : A => f a) (g := f)
    (fun b => h b (Finset.mem_univ b))
  simpa only [Fintype.expect_const] using hh

private theorem two_steps [DecidableEq I] (G : SimpleGraph V) (label : V → I)
    [∀ i, Nonempty (Fiber label i)]
    (hind : ∀ x y, label x = label y → ¬G.Adj x y) (x y : V) :
    (𝔼 p : ((i : I) → Fiber label i), |bit G x y - bit (representativeGraph G label p) x y|) ≤
      (𝔼 a : Fiber label (label x), |bit G x y - bit G a y|) +
      (𝔼 a : Fiber label (label x), 𝔼 b : Fiber label (label y), |bit G a y - bit G a b|) := by
  classical
  by_cases h : label y = label x
  · have hxy := hind x y h.symm
    have ha (a : Fiber label (label x)) : ¬G.Adj a.val y :=
      hind _ _ (a.property.trans h.symm)
    have hab (a : Fiber label (label x)) (b : Fiber label (label y)) :
        ¬G.Adj a.val b.val := hind _ _ (a.property.trans (h.symm.trans b.property.symm))
    have hp (p : (i : I) → Fiber label i) : ¬(representativeGraph G label p).Adj x y :=
      hab _ _
    simp [bit, hxy, ha, hab, hp]
  · have hbit (p : (i : I) → Fiber label i) :
        bit (representativeGraph G label p) x y = bit G (p (label x)) (p (label y)) := rfl
    simp_rw [hbit]
    rw [expect_eval₂ (label x) (label y) h
      (fun (a : Fiber label (label x)) (b : Fiber label (label y)) =>
        |bit G x y - bit G a.val b.val|), ← Finset.expect_add_distrib]
    apply expect_mono_real
    intro a
    rw [← Fintype.expect_const (ι := Fiber label (label y))
      (|bit G x y - bit G a.val y|), ← Finset.expect_add_distrib]
    exact expect_mono_real fun b => abs_sub_le _ _ _

set_option maxHeartbeats 600000 in
/-- Some actual representatives give a quotient blowup whose two-sided unordered edit
count is at most the average within-cluster row disagreement, summed over all vertices.
The ordered count in the conclusion is twice the unordered count. -/
theorem exists_representatives_edits_le (G : SimpleGraph V) (label : V → I)
    (hsurj : Function.Surjective label)
    (hind : ∀ x y, label x = label y → ¬G.Adj x y) :
    ∃ p : (i : I) → Fiber label i,
      orderedEdits G (representativeGraph G label p) ≤ 2 * dispersion G label := by
  classical
  let (i : I) : Nonempty (Fiber label i) := by
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨⟨x, hx⟩⟩
  have hmean :
      (𝔼 p : ((i : I) → Fiber label i), orderedEdits G (representativeGraph G label p)) ≤
        2 * dispersion G label := by
    unfold orderedEdits dispersion
    simp_rw [Finset.expect_sum_comm]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      Finset.sum_le_sum (s := Finset.univ) fun y _ => two_steps G label hind x y
    apply hsum.trans
    simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ x, ∑ y, 𝔼 a : Fiber label (label x),
          𝔼 b : Fiber label (label y), |bit G a.val y - bit G a.val b.val|) =
          ∑ y, 𝔼 b : Fiber label (label y), ∑ x, |bit G y x - bit G b.val x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [Finset.expect_comm (Finset.univ : Finset (Fiber label (label _)))
        (Finset.univ : Finset (Fiber label (label y))), ← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro b _
      rw [sum_expect_fiber label (fun x => |bit G x y - bit G x b.val|)]
      exact Finset.sum_congr rfl fun x _ => by rw [bit_symm G x y, bit_symm G x b.val]
    rw [hswap]
    simp_rw [Finset.expect_sum_comm]
    exact (two_mul _).symm.le
  obtain ⟨p, hp⟩ := exists_le_expect (fun p : (i : I) → Fiber label i =>
    orderedEdits G (representativeGraph G label p))
  exact ⟨p, hp.trans hmean⟩

omit [Fintype V] [Fintype I] in
/-- Pullback to a blowup of an actual induced quotient preserves triangle-freeness. -/
theorem representative_triangle_free (G : SimpleGraph V) (label : V → I)
    (p : ∀ i, Fiber label i)
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) :
    ∀ x y z, (representativeGraph G label p).Adj x y →
      (representativeGraph G label p).Adj y z → ¬(representativeGraph G label p).Adj x z := by
  intro x y z hxy hyz
  exact hG (p (label x)) (p (label y)) (p (label z)) hxy hyz

/-- Number of changed unordered edges, storing each pair by its increasing endpoints. -/
noncomputable def unorderedEdits [LinearOrder V] (G H : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : V × V =>
    e.1 < e.2 ∧ ¬(G.Adj e.1 e.2 ↔ H.Adj e.1 e.2))).card

/-- The ordered disagreement count is exactly twice the number of edge edits. -/
theorem orderedEdits_eq_twice_unordered [LinearOrder V] (G H : SimpleGraph V) :
    orderedEdits G H = 2 * (unorderedEdits G H : ℝ) := by
  classical
  let a := fun x y => |bit G x y - bit H x y|
  have ha (x y : V) : a x y = a y x := by
    simp only [a, bit_symm G x y, bit_symm H x y]
  have hdiag (x : V) : a x x = 0 := by simp [a, bit, SimpleGraph.irrefl]
  have hsplit (x y : V) :
      a x y = (if x < y then a x y else 0) + (if y < x then a x y else 0) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.asymm]
    · simp [hdiag]
    · simp [h, h.asymm]
  have hf (x y : V) :
      (if x < y then a x y else 0) =
        if x < y ∧ ¬(G.Adj x y ↔ H.Adj x y) then (1 : ℝ) else 0 := by
    by_cases hxy : x < y <;> by_cases hg : G.Adj x y <;> by_cases hh : H.Adj x y <;>
      simp [hxy, hg, hh, a, bit]
  have hs :
      (∑ x, ∑ y, if x < y then a x y else 0) = (unorderedEdits G H : ℝ) := by
    simp_rw [hf]
    unfold unorderedEdits
    rw [← Fintype.sum_prod_type (fun e : V × V =>
      if e.1 < e.2 ∧ ¬(G.Adj e.1 e.2 ↔ H.Adj e.1 e.2) then (1 : ℝ) else 0)]
    simp
  change ∑ x, ∑ y, a x y = _
  rw [show (∑ x, ∑ y, a x y) =
      (∑ x, ∑ y, ((if x < y then a x y else 0) + (if y < x then a x y else 0))) from
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y]
  simp_rw [Finset.sum_add_distrib]
  -- Rewrite the reverse orientation as the increasing one.
  have hswap :
      (∑ x, ∑ y, if y < x then a x y else 0) = ∑ x, ∑ y, if x < y then a x y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by rw [ha y x]
  rw [hswap, hs, two_mul]

/-- Two-sided unordered edit bound for an independent partition. -/
theorem exists_representatives_unordered_edits_le [LinearOrder V] (G : SimpleGraph V)
    (label : V → I) (hsurj : Function.Surjective label)
    (hind : ∀ x y, label x = label y → ¬G.Adj x y) :
    ∃ p : (i : I) → Fiber label i,
      (unorderedEdits G (representativeGraph G label p) : ℝ) ≤ dispersion G label := by
  obtain ⟨p, hp⟩ := exists_representatives_edits_le G label hsurj hind
  rw [orderedEdits_eq_twice_unordered] at hp
  exact ⟨p, le_of_mul_le_mul_left hp (zero_lt_two : (0 : ℝ) < 2)⟩

/-- Neighborhood symmetric-difference distance, counting each position once. -/
noncomputable def rowDistance (G : SimpleGraph V) (x y : V) : ℝ :=
  ∑ z, |bit G x z - bit G y z|

/-- A maximal separated set of centers yields independent fibers, provided adjacent
rows are too far apart to share a fiber. The bound on each ball is a hypothesis. -/
theorem independent_partition_of_large_balls (G : SimpleGraph V)
    (r : ℝ) (hr : 0 ≤ r) (m : ℕ)
    (hball : ∀ v, m ≤ (Finset.univ.filter (fun x => rowDistance G v x ≤ r)).card)
    (hsep : ∀ x y, G.Adj x y → 4 * r < rowDistance G x y) :
    ∃ centers : Finset V, ∃ label : V → centers,
      Function.Surjective label ∧ centers.card * m ≤ Fintype.card V ∧
      (∀ x y, label x = label y → ¬G.Adj x y) ∧
      (∀ x y, label x = label y → rowDistance G x y ≤ 4 * r) := by
  classical
  have hd (x : V) : rowDistance G x x = 0 := by simp [rowDistance]
  have hsym (x y : V) : rowDistance G x y = rowDistance G y x := by
    exact Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
  have htri (x y z : V) : rowDistance G x z ≤ rowDistance G x y + rowDistance G y z := by
    unfold rowDistance
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _
  let separated := fun S : Finset V =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r < rowDistance G x y
  let candidates := (Finset.univ : Finset V).powerset.filter separated
  have hc : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image candidates Finset.card hc
  have hCsep : separated C := (Finset.mem_filter.mp hC).2
  have hcover (v : V) : ∃ x : C, rowDistance G v x.val ≤ 2 * r := by
    by_cases hv : v ∈ C
    · exact ⟨⟨v, hv⟩, by rw [hd]; linarith⟩
    · by_contra! hnone
      have hn : separated (insert v C) := by
        intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst x
          rcases Finset.mem_insert.mp hy with hy | hy
          · exact (hne hy.symm).elim
          · exact hnone ⟨y, hy⟩
        · rcases Finset.mem_insert.mp hy with hy | hy
          · subst y
            rw [hsym]
            exact hnone ⟨x, hx⟩
          · exact hCsep _ hx _ hy hne
      have hnew : insert v C ∈ candidates :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hn⟩
      have hle := hmax _ hnew
      rw [Finset.card_insert_of_notMem hv] at hle
      omega
  let label : V → C := fun v => (hcover v).choose
  have hlabel (v : V) : rowDistance G v (label v).val ≤ 2 * r := (hcover v).choose_spec
  have hsurj : Function.Surjective label := by
    intro x
    refine ⟨x.val, Subtype.ext ?_⟩
    by_contra hn
    exact (not_lt_of_ge (hlabel x.val)) (hCsep _ x.property _ (label x.val).property (Ne.symm hn))
  let ball := fun v => Finset.univ.filter (fun x => rowDistance G v x ≤ r)
  have hdisj : (C : Set V).PairwiseDisjoint ball := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    have h1 := (Finset.mem_filter.mp hxz).2
    have h2 := (Finset.mem_filter.mp hyz).2
    have ht := htri x z y
    rw [hsym z y] at ht
    have hs := hCsep x hx y hy hne
    linarith
  have hcount : C.card * m ≤ Fintype.card V := by
    calc
      _ = ∑ _v ∈ C, m := by simp
      _ ≤ ∑ v ∈ C, (ball v).card := Finset.sum_le_sum fun v _ => hball v
      _ = (C.biUnion ball).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_univ _
  have hdiam (x y : V) (h : label x = label y) : rowDistance G x y ≤ 4 * r := by
    have ht := htri x (label x).val y
    rw [hsym (label x).val y, h] at ht
    have hx := hlabel x
    rw [h] at hx
    linarith only [ht, hx, hlabel y]
  exact ⟨C, label, hsurj, hcount, fun x y h ha => (not_lt_of_ge (hdiam x y h)) (hsep x y ha),
    hdiam⟩

/-- A pointwise within-fiber row radius gives an unordered edit upper bound. -/
theorem exists_representatives_of_diameter [LinearOrder V] (G : SimpleGraph V) (label : V → I)
    (hsurj : Function.Surjective label) (hind : ∀ x y, label x = label y → ¬G.Adj x y)
    (s : ℝ) (hdiam : ∀ x y, label x = label y → rowDistance G x y ≤ s) :
    ∃ p : (i : I) → Fiber label i,
      (unorderedEdits G (representativeGraph G label p) : ℝ) ≤ Fintype.card V * s := by
  classical
  obtain ⟨p, hp⟩ := exists_representatives_unordered_edits_le G label hsurj hind
  refine ⟨p, hp.trans ?_⟩
  unfold dispersion
  calc
    _ ≤ ∑ _x : V, s := by
      apply Finset.sum_le_sum
      intro x _
      let _ : Nonempty (Fiber label (label x)) := ⟨⟨x, rfl⟩⟩
      apply le_trans (expect_mono_real (g := fun _ => s) _)
      · rw [Fintype.expect_const]
      · exact fun a => hdiam x a.val a.property.symm
    _ = _ := by simp

/-- For adjacent vertices in a triangle-free graph, the two neighborhoods
are disjoint, so the row distance is the sum of their degrees. -/
theorem adjacent_rowDistance (G : SimpleGraph V)
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    {x y : V} (hxy : G.Adj x y) :
    rowDistance G x y = (∑ z, bit G x z) + ∑ z, bit G y z := by
  classical
  rw [rowDistance, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hyz : G.Adj y z
  · simp [bit, hyz, hG x y z hxy hyz]
  · by_cases hxz : G.Adj x z <;> simp [bit, hyz, hxz]

/-- Dense near-neighborhood balls give a bounded independent partition and
a same-order triangle-free quotient blowup with explicit two-sided edit budget. -/
theorem exists_triangle_free_blowup_of_large_balls [LinearOrder V] (G : SimpleGraph V)
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (r : ℝ) (hr : 0 ≤ r) (m : ℕ)
    (hball : ∀ v, m ≤ (Finset.univ.filter (fun x => rowDistance G v x ≤ r)).card)
    (hdeg : ∀ x, 2 * r < ∑ z, bit G x z) :
    ∃ centers : Finset V, ∃ label : V → centers, ∃ p : (i : centers) → Fiber label i,
      Function.Surjective label ∧ centers.card * m ≤ Fintype.card V ∧
      (unorderedEdits G (representativeGraph G label p) : ℝ) ≤ (Fintype.card V : ℝ) * (4 * r) ∧
      (∀ x y z, (representativeGraph G label p).Adj x y →
        (representativeGraph G label p).Adj y z → ¬(representativeGraph G label p).Adj x z) := by
  have hsep (x y : V) (hxy : G.Adj x y) : 4 * r < rowDistance G x y := by
    rw [adjacent_rowDistance G hG hxy]
    linarith only [hdeg x, hdeg y]
  obtain ⟨C, label, hsurj, hcount, hind, hdiam⟩ :=
    independent_partition_of_large_balls G r hr m hball hsep
  obtain ⟨p, hp⟩ := exists_representatives_of_diameter G label hsurj hind (4 * r) hdiam
  exact ⟨C, label, p, hsurj, hcount, hp, representative_triangle_free G label p hG⟩

/-- Average adjacency on each ordered rectangle of the supplied partition. -/
noncomputable def blockDensity (G : SimpleGraph V) (label : V → I) (i j : I) : ℝ :=
  𝔼 a : Fiber label i, 𝔼 b : Fiber label j, bit G a b

private theorem sum_by_fibers (label : V → I) (f : V → ℝ) :
    (∑ x, f x) = ∑ i, ∑ a : Fiber label i, f a.val := by
  classical
  let e : V ≃ (i : I) × Fiber label i :=
    { toFun := fun x => ⟨label x, ⟨x, rfl⟩⟩
      invFun := fun a => a.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨i, v, rfl⟩; rfl }
  let g := fun p : (i : I) × Fiber label i => f p.2.val
  exact (Fintype.sum_equiv e f g (fun _ => rfl)).trans (Fintype.sum_sigma g)

private theorem card_mul_expect {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (Fintype.card A : ℝ) * (𝔼 x, f x) = ∑ x, f x := by
  have h : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
    ← mul_assoc, mul_inv_cancel₀ h, one_mul]

omit [Fintype I] in
private theorem block_sum_eq_density (G : SimpleGraph V) (label : V → I)
    [∀ i, Nonempty (Fiber label i)] (i j : I) :
    (∑ a : Fiber label i, ∑ b : Fiber label j, bit G a b) =
      (Fintype.card (Fiber label i) : ℝ) * Fintype.card (Fiber label j) *
        blockDensity G label i j := by
  unfold blockDensity
  simp_rw [← card_mul_expect (fun b : Fiber label j => bit G _ b)]
  rw [← Finset.mul_sum, ← card_mul_expect (fun a : Fiber label i =>
    𝔼 b : Fiber label j, bit G a b)]
  ring

private theorem avg_projected_pair [DecidableEq I] (G : SimpleGraph V) (label : V → I)
    [∀ i, Nonempty (Fiber label i)] (x y : V) :
    (𝔼 p : ((i : I) → Fiber label i), |bit G x y - bit (representativeGraph G label p) x y|) =
      if label x = label y then bit G x y else
        bit G x y + (1 - 2 * bit G x y) * blockDensity G label (label x) (label y) := by
  classical
  by_cases h : label x = label y
  · have hp (p : (i : I) → Fiber label i) : ¬(representativeGraph G label p).Adj x y := by
      change ¬G.Adj (p (label x)).val (p (label y)).val
      rw [h]
      exact G.irrefl
    have hnonneg : 0 ≤ bit G x y := by unfold bit; split <;> norm_num
    simp [h, abs_of_nonneg hnonneg, show ∀ p : (i : I) → Fiber label i,
      bit (representativeGraph G label p) x y = 0 from fun p => by simp [bit, hp p]]
  · have hbit (p : (i : I) → Fiber label i) :
        bit (representativeGraph G label p) x y = bit G (p (label x)) (p (label y)) := rfl
    simp_rw [hbit]
    rw [ite_eq_right h, expect_eval₂ (label x) (label y) (Ne.symm h)
      (fun (a : Fiber label (label x)) (b : Fiber label (label y)) =>
        |bit G x y - bit G a.val b.val|)]
    have hlin (u v : V) : |bit G x y - bit G u v| =
        bit G x y + (1 - 2 * bit G x y) * bit G u v := by
      by_cases hxy : G.Adj x y <;> by_cases huv : G.Adj u v <;> norm_num [bit, hxy, huv]
    unfold blockDensity
    simp_rw [hlin, Finset.expect_add_distrib, Fintype.expect_const,
      ← Finset.mul_expect]

set_option maxHeartbeats 1000000 in
/-- For a supplied partition whose internal adjacency densities are at most a
half, a representative blowup has at most the summed block variances in
unordered edits. The input classes may contain edges. -/
theorem exists_representatives_edits_le_block_variance [LinearOrder V] (G : SimpleGraph V)
    (label : V → I) (hsurj : Function.Surjective label)
    (hdiag : ∀ i, blockDensity G label i i ≤ 1/2) :
    ∃ p : (i : I) → Fiber label i,
      (unorderedEdits G (representativeGraph G label p) : ℝ) ≤
        ∑ x, ∑ y, blockDensity G label (label x) (label y) *
          (1 - blockDensity G label (label x) (label y)) := by
  classical
  let (i : I) : Nonempty (Fiber label i) := by
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨⟨x, hx⟩⟩
  let w := blockDensity G label
  let A := fun x y => 𝔼 p : ((i : I) → Fiber label i),
    |bit G x y - bit (representativeGraph G label p) x y|
  let variance := fun x y => w (label x) (label y) * (1 - w (label x) (label y))
  have hpair (i j : I) :
      (∑ a : Fiber label i, ∑ b : Fiber label j, A a.val b.val) ≤
        2 * ∑ a : Fiber label i, ∑ b : Fiber label j, variance a.val b.val := by
    have hform (a : Fiber label i) (b : Fiber label j) :
        A a.val b.val = if i = j then bit G a.val b.val else
          bit G a.val b.val + (1 - 2 * bit G a.val b.val) * w i j := by
      unfold A
      rw [avg_projected_pair, a.property, b.property]
    have hvar (a : Fiber label i) (b : Fiber label j) :
        variance a.val b.val = w i j * (1 - w i j) := by simp [variance, a.property, b.property]
    simp_rw [hform, hvar]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    let ni := (Fintype.card (Fiber label i) : ℝ)
    let nj := (Fintype.card (Fiber label j) : ℝ)
    have hsum := block_sum_eq_density G label i j
    change (∑ a : Fiber label i, ∑ b : Fiber label j, bit G a b) = ni * nj * w i j at hsum
    have hn : 0 ≤ ni * nj := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      rw [hsum]
      have hp : 0 ≤ w i j := Finset.expect_nonneg fun a _ =>
        Finset.expect_nonneg fun b _ => by unfold bit; split <;> norm_num
      have h := mul_nonneg hn (mul_nonneg hp (sub_nonneg.mpr
        (show 2 * w i j ≤ 1 by
          rw [hij]
          linarith only [hdiag j])))
      nlinarith only [h]
    · simp only [ite_eq_right hij]
      have hlocal (a : Fiber label i) (b : Fiber label j) :
          bit G a b + (1 - 2 * bit G a b) * w i j =
            (1 - 2*w i j) * bit G a b + w i j := by ring
      simp_rw [hlocal, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change (1 - 2*w i j) * (∑ a : Fiber label i, ∑ b : Fiber label j, bit G a b)
        + ni * (nj * w i j) ≤ 2 * (ni * (nj * (w i j * (1 - w i j))))
      rw [hsum]
      ring_nf
      exact le_rfl
  have hexp :
      (𝔼 p : ((i : I) → Fiber label i), orderedEdits G (representativeGraph G label p))
        ≤ 2 * ∑ x, ∑ y, variance x y := by
    unfold orderedEdits
    simp_rw [Finset.expect_sum_comm]
    change (∑ x, ∑ y, A x y) ≤ 2 * ∑ x, ∑ y, variance x y
    rw [sum_by_fibers label (fun x => ∑ y, A x y),
      sum_by_fibers label (fun x => ∑ y, variance x y)]
    simp_rw [sum_by_fibers label (fun y => A _ y), sum_by_fibers label (fun y => variance _ y)]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fiber label i)))]
    apply Finset.sum_le_sum
    intro j _
    simpa only [Finset.mul_sum] using hpair i j
  obtain ⟨p, hp⟩ := exists_le_expect (fun p : (i : I) → Fiber label i =>
    orderedEdits G (representativeGraph G label p))
  have h := hp.trans hexp
  rw [orderedEdits_eq_twice_unordered] at h
  exact ⟨p, le_of_mul_le_mul_left h (zero_lt_two : (0 : ℝ) < 2)⟩

end Erdos128Research.Clebsch.RepresentativeEdit
