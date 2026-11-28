import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos128Research.Clebsch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each oriented representative of an unordered edge contributes once. -/
def energy (edges : Finset (V × V)) (x : V → ℝ) : ℝ :=
  ∑ e ∈ edges, x e.1 * x e.2

def Feasible (w x : V → ℝ) (mass : ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ w v) ∧ ∑ v, x v = mass

noncomputable def interior (w x : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < x v ∧ x v < w v)

private def direction (i j : V) (v : V) : ℝ :=
  if v = i then 1 else if v = j then -1 else 0

omit [Fintype V] in
private theorem edge_direction_nonpos {i j : V} {e : V × V} (he : e.1 ≠ e.2) :
    direction i j e.1 * direction i j e.2 ≤ 0 := by
  by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;>
    by_cases h3 : e.1 = j <;> by_cases h4 : e.2 = j <;>
    simp_all [direction]

omit [Fintype V] [DecidableEq V] in
private theorem transfer_energy (edges : Finset (V × V)) (x d : V → ℝ) (t : ℝ) :
    energy edges (fun v => x v + t * d v) =
      energy edges x + t * (∑ e ∈ edges, (d e.1 * x e.2 + x e.1 * d e.2)) +
        t ^ 2 * energy edges d := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem transfer_step (edges : Finset (V × V))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) {w x : V → ℝ} {mass : ℝ}
    (hx : Feasible w x mass) {i j : V} (hij : i ≠ j)
    (hi : i ∈ interior w x) (hj : j ∈ interior w x) :
    ∃ y, Feasible w y mass ∧ energy edges y ≤ energy edges x ∧
      interior w y ⊂ interior w x := by
  simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  let d := direction i j
  let lower := max (-x i) (x j - w j)
  let upper := min (w i - x i) (x j)
  let slope := ∑ e ∈ edges, (d e.1 * x e.2 + x e.1 * d e.2)
  let t := if 0 ≤ slope then lower else upper
  have hlo : lower < 0 := max_lt (by linarith [hi.1]) (by linarith [hj.2])
  have hup : 0 < upper := lt_min (by linarith [hi.2]) hj.1
  have htlo : lower ≤ t := by
    dsimp [t]
    split <;> linarith
  have htup : t ≤ upper := by
    dsimp [t]
    split <;> linarith
  let y := fun v => x v + t * d v
  have hdi : d i = 1 := by simp [d, direction]
  have hdj : d j = -1 := by simp [d, direction, hij.symm]
  have hother : ∀ v, v ≠ i → v ≠ j → d v = 0 := by
    intro v vi vj
    simp [d, direction, vi, vj]
  have hyi : y i = x i + t := by simp [y, hdi]
  have hyj : y j = x j - t := by simp [y, hdj, sub_eq_add_neg]
  have hcoeff : energy edges d ≤ 0 :=
    Finset.sum_nonpos (fun e he => edge_direction_nonpos (hloop e he))
  have hlinear : t * slope ≤ 0 := by
    dsimp [t]
    split
    · exact mul_nonpos_of_nonpos_of_nonneg hlo.le ‹0 ≤ slope›
    · exact mul_nonpos_of_nonneg_of_nonpos hup.le (le_of_not_ge ‹¬ 0 ≤ slope›)
  refine ⟨y, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases vi : v = i
    · subst v
      rw [hyi]
      have := (le_max_left (-x i) (x j - w j)).trans htlo
      have := htup.trans (min_le_left (w i - x i) (x j))
      constructor <;> linarith
    by_cases vj : v = j
    · subst v
      rw [hyj]
      have := (le_max_right (-x i) (x j - w j)).trans htlo
      have := htup.trans (min_le_right (w i - x i) (x j))
      constructor <;> linarith
    simpa [y, hother v vi vj] using hx.1 v
  · have hsum : ∑ v, d v = 0 := by
      have hd : d = fun v => (if v = i then 1 else 0) + (if v = j then -1 else 0) := by
        funext v
        by_cases vi : v = i
        · subst v
          simp [hdi, hij]
        by_cases vj : v = j
        · subst v
          simp [hdj, hij.symm]
        simp [hother v vi vj, vi, vj]
      simp [hd, Finset.sum_add_distrib]
    simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hsum]
  · rw [show energy edges y = _ from transfer_energy edges x d t]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hcoeff]
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro v hv
      simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_cases vi : v = i
      · simpa [vi] using hi
      by_cases vj : v = j
      · simpa [vj] using hj
      simpa [y, hother v vi vj] using hv
    · intro heq
      have hiy : 0 < y i ∧ y i < w i := by
        have hm : i ∈ interior w y := by rw [heq]; simpa [interior] using hi
        simpa [interior] using hm
      have hjy : 0 < y j ∧ y j < w j := by
        have hm : j ∈ interior w y := by rw [heq]; simpa [interior] using hj
        simpa [interior] using hm
      rw [hyi] at hiy
      rw [hyj] at hjy
      by_cases hSlope : 0 ≤ slope
      · simp only [t, ite_eq_left hSlope] at hiy hjy
        rcases le_total (-x i) (x j - w j) with h | h
        · have ht' : lower = x j - w j := max_eq_right h
          linarith [hjy.2]
        · have ht' : lower = -x i := max_eq_left h
          linarith [hiy.1]
      · simp only [t, ite_eq_right hSlope] at hiy hjy
        rcases le_total (w i - x i) (x j) with h | h
        · have ht' : upper = w i - x i := min_eq_left h
          linarith [hiy.2]
        · have ht' : upper = x j := min_eq_right h
          linarith [hjy.1]

/-- Saturating all but at most one coordinate never increases the objective. -/
theorem saturate (edges : Finset (V × V)) (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    {w x : V → ℝ} {mass : ℝ} (hx : Feasible w x mass) :
    ∃ y, Feasible w y mass ∧ energy edges y ≤ energy edges x ∧ (interior w y).card ≤ 1 := by
  generalize hcard : (interior w x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact ⟨x, hx, le_rfl, hcard ▸ hn⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (interior w x).card)
      obtain ⟨y, hy, hle, hsub⟩ := transfer_step edges hloop hx hij hi hj
      have hlt := Finset.card_lt_card hsub
      obtain ⟨z, hz, hzy, hzcard⟩ := ih (interior w y).card (hcard ▸ hlt) hy rfl
      exact ⟨z, hz, hzy.trans hle, hzcard⟩

omit [DecidableEq V] in
private theorem exists_split_vertex [Nonempty V] {w y : V → ℝ}
    (hcard : (interior w y).card ≤ 1) : ∃ p : V, ∀ v ∈ interior w y, v = p := by
  by_cases h : (interior w y).Nonempty
  · obtain ⟨p, hp⟩ := h
    exact ⟨p, fun v hv => Finset.card_le_one.mp hcard v hv p hp⟩
  · exact ⟨Classical.arbitrary V, fun v hv => (h ⟨v, hv⟩).elim⟩

/-- At integer capacities and integer total mass, rounding can preserve feasibility
and weakly decrease the edge energy. -/
theorem integral_saturate [Nonempty V] (edges : Finset (V × V))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) (cap : V → ℕ) (m : ℕ) {x : V → ℝ}
    (hx : Feasible (fun v => (cap v : ℝ)) x m) :
    ∃ k : V → ℕ, (∀ v, k v ≤ cap v) ∧ (∑ v, k v) = m ∧
      energy edges (fun v => (k v : ℝ)) ≤ energy edges x := by
  classical
  obtain ⟨y, hy, hle, hcard⟩ := saturate edges hloop hx
  let w : V → ℝ := fun v => cap v
  obtain ⟨p, hp⟩ := exists_split_vertex hcard
  let a : V → ℕ := fun v => if y v = cap v then cap v else 0
  have ha : ∀ v, v ≠ p → (a v : ℝ) = y v := by
    intro v hv
    by_cases heq : y v = cap v
    · simp [a, heq]
    · have hzero : y v = 0 := by
        by_contra hn
        have hyv := hy.1 v
        have hm : v ∈ interior w y := by
          simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨lt_of_le_of_ne hyv.1 (Ne.symm hn), lt_of_le_of_ne hyv.2 heq⟩
        exact hv (hp v hm)
      rw [show a v = 0 from ite_eq_right heq, hzero, Nat.cast_zero]
  let other := Finset.univ.erase p
  let subtotal := ∑ v ∈ other, a v
  have hsub : (subtotal : ℝ) = ∑ v ∈ other, y v := by
    simp only [subtotal, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun v hv => ha v (Finset.mem_erase.mp hv).1)
  have hm : (subtotal : ℝ) + y p = m := by
    rw [hsub, Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    exact hy.2
  have hfit : subtotal ≤ m := by
    exact_mod_cast (show (subtotal : ℝ) ≤ (m : ℝ) by linarith [(hy.1 p).1])
  let k : V → ℕ := fun v => if v = p then m - subtotal else a v
  have hk : ∀ v, (k v : ℝ) = y v := by
    intro v
    by_cases hv : v = p
    · subst v
      simp only [k, ite_true, Nat.cast_sub hfit]
      linarith
    · simp [k, hv, ha v hv]
  refine ⟨k, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast (show (k v : ℝ) ≤ (cap v : ℝ) by rw [hk]; exact (hy.1 v).2)
  · exact_mod_cast (show ((∑ v, k v : ℕ) : ℝ) = (m : ℝ) by
      simpa only [Nat.cast_sum, hk] using hy.2)
  · simpa only [hk] using hle

/-- Scale a normalized fractional half down to an integer floor-half before rounding. -/
theorem round_blowup_half [Nonempty V] (edges : Finset (V × V))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) (cap : V → ℕ) (N m : ℕ)
    (hN : 0 < N) (hm : 2 * m ≤ N) {x : V → ℝ}
    (hx : Feasible (fun v => (cap v : ℝ) / N) x (1 / 2)) :
    ∃ k : V → ℕ, (∀ v, k v ≤ cap v) ∧ (∑ v, k v) = m ∧
      energy edges (fun v => (k v : ℝ)) ≤ (N : ℝ)^2 * energy edges x := by
  let scale : ℝ := 2 * (m : ℝ)
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hScaleN : scale ≤ (N : ℝ) := by dsimp [scale]; exact_mod_cast hm
  let y : V → ℝ := fun v => scale * x v
  have hy : Feasible (fun v => (cap v : ℝ)) y m := by
    constructor
    · intro v
      have hv := hx.1 v
      exact ⟨mul_nonneg hScale hv.1,
        (mul_le_mul_of_nonneg_right hScaleN hv.1).trans
          (by simpa [mul_comm (N : ℝ), hNreal.ne'] using
            mul_le_mul_of_nonneg_left hv.2 hNreal.le)⟩
    · simp only [y, ← Finset.mul_sum, hx.2, scale]
      ring
  obtain ⟨k, hcap, hsum, hk⟩ := integral_saturate edges hloop cap m hy
  have hEnergy : energy edges y = scale^2 * energy edges x := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [y]
    ring
  have hnonneg : 0 ≤ energy edges x :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hx.1 e.1).1 (hx.1 e.2).1)
  have hsquare : scale^2 ≤ (N : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hScaleN) hScale]
  exact ⟨k, hcap, hsum, hk.trans (hEnergy ▸ mul_le_mul_of_nonneg_right hsquare hnonneg)⟩

end Erdos128Research.Clebsch
