import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Erdos128Research.Clebsch.TemplateRebalance

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The original vertices assigned to one template label. -/
noncomputable def fiber (label : V → I) (i : I) : Finset V := by
  classical
  exact Finset.univ.filter fun v => label v = i

omit [Fintype I] in
@[simp] theorem mem_fiber (label : V → I) (i : I) (v : V) :
    v ∈ fiber label i ↔ label v = i := by
  classical
  simp [fiber]

/-- The number of vertices exceeding their label's prescribed quota. -/
noncomputable def excess (label : V → I) (quota : I → ℕ) : ℕ :=
  ∑ i, ((fiber label i).card - quota i)

/-- The vertices whose template label changes. -/
noncomputable def movedVertices (label newLabel : V → I) : Finset V := by
  classical
  exact Finset.univ.filter fun v => label v ≠ newLabel v

omit [Fintype I] in
@[simp] theorem mem_movedVertices (label newLabel : V → I) (v : V) :
    v ∈ movedVertices label newLabel ↔ label v ≠ newLabel v := by
  classical
  simp [movedVertices]

theorem sum_card_fiber (label : V → I) :
    (∑ i, (fiber label i).card) = Fintype.card V := by
  classical
  simpa only [fiber, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := label) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

/-- Integer quotas can be attained by moving at most the total excess, even
when either old or prescribed classes are empty. -/
theorem exists_rebalance (label : V → I) (quota : I → ℕ)
    (hquota : ∑ i, quota i = Fintype.card V) :
    ∃ newLabel : V → I, (∀ i, (fiber newLabel i).card = quota i) ∧
      (movedVertices label newLabel).card ≤ excess label quota := by
  classical
  suffices h : ∀ k (lab : V → I), excess lab quota = k →
      ∃ newLab : V → I, (∀ i, (fiber newLab i).card = quota i) ∧
        (movedVertices lab newLab).card ≤ k by
    exact h _ label rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro lab hk
    by_cases hfit : ∀ i, (fiber lab i).card = quota i
    · refine ⟨lab, hfit, ?_⟩
      simp [movedVertices]
    have htot : (∑ i, (fiber lab i).card) = ∑ i, quota i := by
      rw [sum_card_fiber, hquota]
    obtain ⟨a, ha⟩ : ∃ a, quota a < (fiber lab a).card := by
      by_contra! hnone
      exact hfit fun i =>
        (Finset.sum_eq_sum_iff_of_le (fun j _ => hnone j)).mp htot i (Finset.mem_univ _)
    obtain ⟨b, hb⟩ : ∃ b, (fiber lab b).card < quota b := by
      by_contra! hnone
      exact hfit fun i =>
        ((Finset.sum_eq_sum_iff_of_le (fun j _ => hnone j)).mp htot.symm i
          (Finset.mem_univ _)).symm
    have hab : a ≠ b := fun eq => by subst b; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
    have hlabel : lab v = a := (mem_fiber _ _ _).mp hv
    let step := Function.update lab v b
    have hstepv : step v = b := Function.update_self _ _ _
    have hstep_other {u : V} (hu : u ≠ v) : step u = lab u :=
      Function.update_of_ne hu _ _
    have haSet : fiber step a = (fiber lab a).erase v := by
      ext u
      by_cases hu : u = v
      · subst u
        simp [hstepv, hab.symm]
      · simp [Finset.mem_erase, hu, hstep_other hu]
    have hbSet : fiber step b = insert v (fiber lab b) := by
      ext u
      by_cases hu : u = v
      · subst u
        simp [hstepv]
      · simp [Finset.mem_insert, hu, hstep_other hu]
    have hnotb : v ∉ fiber lab b := by simpa [hlabel] using hab
    have haCard : (fiber step a).card + 1 = (fiber lab a).card := by
      rw [haSet, Finset.card_erase_add_one hv]
    have hbCard : (fiber step b).card = (fiber lab b).card + 1 := by
      rw [hbSet, Finset.card_insert_of_notMem hnotb]
    have hunchanged (i : I) (hia : i ≠ a) (hib : i ≠ b) :
        fiber step i = fiber lab i := by
      ext u
      by_cases hu : u = v
      · subst u
        simp [hstepv, hlabel, hia.symm, hib.symm]
      · simp [hstep_other hu]
    have haloss : ((fiber step a).card - quota a) + 1 = (fiber lab a).card - quota a := by
      omega
    have hrest :
        (∑ i ∈ Finset.univ.erase a, ((fiber step i).card - quota i)) =
        ∑ i ∈ Finset.univ.erase a, ((fiber lab i).card - quota i) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases e : i = b
      · subst i
        omega
      · rw [hunchanged i (Finset.ne_of_mem_erase hi) e]
    have hnext : excess step quota + 1 = k := by
      rw [← hk]
      unfold excess
      rw [← Finset.sum_erase_add _ (fun i => (fiber step i).card - quota i)
        (Finset.mem_univ a), ← Finset.sum_erase_add _ (fun i => (fiber lab i).card - quota i)
        (Finset.mem_univ a), hrest]
      omega
    obtain ⟨newLab, hnew, hmov⟩ := ih (excess step quota) (by omega) step rfl
    have hsub : movedVertices lab newLab ⊆ insert v (movedVertices step newLab) := by
      intro u hu
      by_cases hu' : u = v
      · simp [hu']
      · have hu'' := (mem_movedVertices _ _ _).mp hu
        simp [Finset.mem_insert, hu', hstep_other hu', hu'']
    refine ⟨newLab, hnew, ?_⟩
    have hc := Finset.card_le_card hsub
    have hi := Finset.card_insert_le v (movedVertices step newLab)
    omega

/-- For equal total mass, the real L1 deviation of integer quotas is twice
the number of vertices in excess of their current quota. -/
theorem sum_abs_fiber_sub_quota (label : V → I) (quota : I → ℕ)
    (hquota : ∑ i, quota i = Fintype.card V) :
    (∑ i, |((fiber label i).card : ℝ) - quota i|) = 2 * (excess label quota : ℝ) := by
  have hpoint (i : I) :
      |((fiber label i).card : ℝ) - quota i| =
        2 * ((↑((fiber label i).card - quota i)) : ℝ) -
          (((fiber label i).card : ℝ) - quota i) := by
    by_cases h : quota i ≤ (fiber label i).card
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      linarith
    · have h' : (fiber label i).card ≤ quota i := by omega
      rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h'))]
      linarith
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, sum_card_fiber, hquota]
  simp [excess]

/-- A vertex cover of the discrepancy pairs costs at most one vertex's
incident-pair budget per moved vertex. Pairs are stored in increasing order. -/
theorem card_pairs_le_mul_card_cover [LinearOrder V] (E : Finset (V × V)) (D : Finset V)
    (hsorted : ∀ e ∈ E, e.1 < e.2)
    (hcover : ∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) :
    E.card ≤ D.card * Fintype.card V := by
  classical
  let orient := fun e : V × V => if e.1 ∈ D then e else e.swap
  let sort := fun e : V × V => (min e.1 e.2, max e.1 e.2)
  have hsort e (he : e ∈ E) : sort (orient e) = e := by
    have h := (hsorted e he).le
    by_cases hd : e.1 ∈ D
    · simp [sort, orient, hd, min_eq_left h, max_eq_right h]
    · simp [sort, orient, hd, min_eq_right h, max_eq_left h]
  have hmap : Set.MapsTo orient ↑E ↑(D ×ˢ (Finset.univ : Finset V)) := by
    intro e he
    have h := hcover e he
    by_cases hd : e.1 ∈ D
    · simp [orient, hd]
    · simp [orient, hd, h.resolve_left hd]
  have hinj : Set.InjOn orient ↑E := by
    intro e he f hf h
    exact (hsort e he).symm.trans ((congrArg sort h).trans (hsort f hf))
  simpa only [Finset.card_product, Finset.card_univ] using
    (Finset.card_le_card_of_injOn orient hmap hinj)

/-- Equitable quotas for a template whose labels are `Fin q`. The first
`n % q` classes receive one extra vertex. -/
def equitableQuota (n q : ℕ) (i : Fin q) : ℕ :=
  n / q + if i.val < n % q then 1 else 0

theorem equitableQuota_bounds (n q : ℕ) (i : Fin q) :
    n / q ≤ equitableQuota n q i ∧ equitableQuota n q i ≤ n / q + 1 := by
  unfold equitableQuota
  split <;> omega

theorem sum_equitableQuota (n q : ℕ) (hq : 0 < q) :
    (∑ i : Fin q, equitableQuota n q i) = n := by
  have hr := Nat.mod_lt n hq
  unfold equitableQuota
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Fin.card_filter_val_lt, min_eq_right hr.le]
  exact Nat.div_add_mod n q

section EdgeRetype

variable [LinearOrder V]

/-- The complete template blowup on a labeled vertex set, storing edges in
increasing order. -/
noncomputable def orderedTemplate (B : I → I → Prop) (label : V → I) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ B (label e.1) (label e.2)

omit [Fintype I] in
@[simp] theorem mem_orderedTemplate (B : I → I → Prop) (label : V → I) (e : V × V) :
    e ∈ orderedTemplate B label ↔ e.1 < e.2 ∧ B (label e.1) (label e.2) := by
  classical
  simp [orderedTemplate]

omit [Fintype I] in
/-- Relabeling can affect only edges incident to vertices which moved, so
at most one incident-pair budget per moved vertex is incurred. -/
theorem card_template_discrepancies_le (B : I → I → Prop) (label newLabel : V → I) :
    (((orderedTemplate B label) \ (orderedTemplate B newLabel)) ∪
      ((orderedTemplate B newLabel) \ (orderedTemplate B label))).card ≤
      (movedVertices label newLabel).card * Fintype.card V := by
  classical
  apply card_pairs_le_mul_card_cover
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (mem_orderedTemplate _ _ _ |>.mp (Finset.mem_sdiff.mp he).1).1
    · exact (mem_orderedTemplate _ _ _ |>.mp (Finset.mem_sdiff.mp he).1).1
  · intro e he
    by_contra! h
    have h₁ : label e.1 = newLabel e.1 := by simpa using h.1
    have h₂ : label e.2 = newLabel e.2 := by simpa using h.2
    have heq : e ∈ orderedTemplate B label ↔ e ∈ orderedTemplate B newLabel := by
      simp only [mem_orderedTemplate, h₁, h₂]
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_sdiff.mp he).2 (heq.mp (Finset.mem_sdiff.mp he).1)
    · exact (Finset.mem_sdiff.mp he).2 (heq.mpr (Finset.mem_sdiff.mp he).1)

end EdgeRetype

/-- The cardinality of symmetric difference satisfies the triangle inequality. -/
theorem card_symmDiff_triangle {A : Type*} [DecidableEq A] (x y z : Finset A) :
    ((x \ z) ∪ (z \ x)).card ≤ ((x \ y) ∪ (y \ x)).card + ((y \ z) ∪ (z \ y)).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  by_cases h : a ∈ y <;> simp_all only [Finset.mem_union, Finset.mem_sdiff] <;> tauto

set_option maxHeartbeats 1200000 in
/-- The quota rounding can favor already large classes. Its move count
is then bounded by half the L1 deviation from the real uniform masses,
with no additional rounding charge. -/
theorem exists_equitable_rebalance {q : ℕ} (label : V → Fin q) (hq : 0 < q) :
    ∃ newLabel : V → Fin q,
      (∀ i, Fintype.card V / q ≤ (fiber newLabel i).card ∧
        (fiber newLabel i).card ≤ Fintype.card V / q + 1) ∧
      ((movedVertices label newLabel).card : ℝ) ≤
        (∑ i, |((fiber label i).card : ℝ) - (Fintype.card V : ℝ) / q|) / 2 := by
  classical
  let n := Fintype.card V
  let b := n / q
  let r := n % q
  let c := fun i => (fiber label i).card
  let large := (Finset.univ : Finset (Fin q)).filter (fun i => b < c i)
  have hright (i : Fin q) : i ∈ large ↔ b < c i := by simp [large]
  have hr : r < q := Nat.mod_lt _ hq
  have hc : ∑ i, c i = n := sum_card_fiber label
  have hl : large.card ≤ q := by simpa using Finset.card_le_univ large
  have hrv : r ≤ (Finset.univ : Finset (Fin q)).card := by simpa using hr.le
  obtain ⟨up, hup, hinter⟩ : ∃ up : Finset (Fin q),
      up.card = r ∧ (large ∩ up).card = min large.card r := by
    by_cases hsub : r ≤ large.card
    · obtain ⟨up, hle, hcard⟩ := Finset.exists_subset_card_eq hsub
      exact ⟨up, hcard, by rwa [Finset.inter_eq_right.mpr hle, min_eq_right hsub]⟩
    · have hsub' : large.card ≤ r := by omega
      obtain ⟨up, hup, _, hcard⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ large) hsub' hrv
      exact ⟨up, hcard, by rw [Finset.inter_eq_left.mpr hup, min_eq_left hsub']⟩
  let round := fun i : Fin q => b + (if i ∈ up then 1 else 0)
  have hround (i : Fin q) : b ≤ round i ∧ round i ≤ b+1 := by
    unfold round
    split <;> omega
  have hrnd : ∑ i, round i = n := by
    unfold round
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_filter]
    have hu : (Finset.univ.filter fun i => i ∈ up) = up := by ext i; simp
    rw [hu, Finset.sum_const, smul_eq_mul, mul_one, hup]
    exact Nat.div_add_mod n q
  let h : ℝ := (n : ℝ) / q
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  have hnr : (n : ℝ) = (q : ℝ)*b + r := by exact_mod_cast (Nat.div_add_mod n q).symm
  have hquot : h = (b:ℝ) + (r : ℝ) / q := by
    dsimp [h]
    rw [hnr, add_div, mul_comm (q : ℝ), mul_div_cancel_right₀ _ hqr.ne']
  have hrcap : (r : ℝ) / q ≤ 1 := (div_le_one hqr).mpr hrq
  have hrnon : 0 ≤ (r : ℝ) / q := div_nonneg (Nat.cast_nonneg _) hqr.le
  have hlt : (b : ℝ) ≤ h ∧ h ≤ b+1 := by rw [hquot]; exact ⟨by linarith, by linarith⟩
  let excessMean := fun i : Fin q => max ((c i : ℝ)-h) 0
  have hex (i : Fin q) :
      (↑(c i - round i) : ℝ) = excessMean i +
        (if i ∈ large then (r : ℝ) / q else 0) -
          (if i ∈ large ∩ up then 1 else 0) := by
    by_cases hil : i ∈ large
    · have ha : b+1 ≤ c i := by have := (hright i).mp hil; omega
      have h' : round i ≤ c i := le_trans (hround i).2 ha
      have h'' : (b : ℝ)+1 ≤ (c i : ℝ) := by exact_mod_cast ha
      have hpos : 0 ≤ (c i : ℝ)-h := by linarith only [hlt.2, h'']
      rw [Nat.cast_sub h', show excessMean i = (c i : ℝ)-h by exact max_eq_left hpos,
        hquot, ite_eq_left hil]
      by_cases hiu : i ∈ up <;> simp [round, hiu, hil] <;> linarith
    · have ha : c i ≤ b := Nat.not_lt.mp (fun hh => hil ((hright i).mpr hh))
      have h' : c i ≤ round i := le_trans ha (hround i).1
      have h'' : (c i : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha
      have hneg : (c i : ℝ)-h ≤ 0 := by linarith only [hlt.1, h'']
      rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
        show excessMean i = 0 by exact max_eq_right hneg]
      simp [hil]
  have htotal :
      (excess label round : ℝ) = (∑ i, excessMean i) +
        (large.card : ℝ)*((r : ℝ) / q) - (min large.card r : ℕ) := by
    unfold excess
    rw [Nat.cast_sum]
    change (∑ i, (↑(c i - round i) : ℝ)) = _
    simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hl' : (Finset.univ.filter fun i => i ∈ large) = large := by ext i; simp
    have hi' : (Finset.univ.filter fun i => i ∈ large ∩ up) = large ∩ up := by ext i; simp
    rw [hl', hi', Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hinter]
  have hmin : (large.card : ℝ)*((r : ℝ) / q) ≤ (min large.card r : ℕ) := by
    by_cases hh : large.card ≤ r
    · rw [min_eq_left hh]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hrcap
    · have hh' : r ≤ large.card := by omega
      rw [min_eq_right hh']
      have h' : (large.card : ℝ) ≤ q := by exact_mod_cast hl
      calc
        _ ≤ (q : ℝ)*((r : ℝ)/q) := mul_le_mul_of_nonneg_right h' hrnon
        _ = r := by rw [mul_comm, div_mul_cancel₀ _ hqr.ne']
  have hl1 : (∑ i, excessMean i) = (∑ i, |(c i : ℝ)-h|) / 2 := by
    have h' (i : Fin q) : excessMean i = (|(c i : ℝ)-h| + ((c i : ℝ)-h))/2 := by
      unfold excessMean
      by_cases hz : 0 ≤ (c i : ℝ)-h
      · rw [max_eq_left hz, abs_of_nonneg hz]; linarith
      · have hz' : (c i : ℝ)-h ≤ 0 := by by_contra! hh; exact hz hh.le
        rw [max_eq_right hz', abs_of_nonpos hz']; linarith
    have hz : (∑ i, ((c i : ℝ)-h)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hc, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [h]
      rw [mul_comm, div_mul_cancel₀ _ hqr.ne', sub_self]
    simp_rw [h', div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hz, add_zero]
  obtain ⟨newLabel, hnew, hmove⟩ := exists_rebalance label round hrnd
  refine ⟨newLabel, fun i => by rw [hnew i]; exact hround i, ?_⟩
  change ((movedVertices label newLabel).card : ℝ) ≤ (∑ i, |(c i : ℝ)-h|) / 2
  exact (show ((movedVertices label newLabel).card : ℝ) ≤ (excess label round : ℝ) by
    exact_mod_cast hmove).trans (by linarith only [htotal, hmin, hl1])

end Erdos128Research.Clebsch.TemplateRebalance
