import clebsch.IndependenceBarrier
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.IndependenceBarrier

namespace Erdos128Research.Clebsch.CodegreeBarrier

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

def degree (G : Finset (V × V)) (v : V) : ℝ := (neighbors G v).card

def codegree (G : Finset (V × V)) (u v : V) : ℝ := (common G u v).card

def D₂ (G : Finset (V × V)) : ℝ := ∑ v, (degree G v)^2

/-- Ordered vertex pairs, including diagonal pairs. The squares count repeated vertices. -/
def H₄ (G : Finset (V × V)) : ℝ := ∑ p : V × V, (codegree G p.1 p.2)^2

def nonadjacentPairs (G : Finset (V × V)) : Finset (V × V) :=
  Finset.univ.filter (fun p => ¬ Adj G p.1 p.2)

theorem neighbors_independent (G : Finset (V × V)) (htri : TriangleFree G) (u : V) :
    Independent G (neighbors G u) := by
  intro v hv w hw he
  exact htri u v w ((mem_neighbors G u v).mp hv) ((mem_neighbors G u w).mp hw) he

theorem degree_barrier (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (hbad : Counterexample G) (u : V) :
    degree G u < (2 : ℝ) * N / 5 := by
  have hh := independent_lt_of_counterexample G hG htri hN hbad _ (neighbors_independent G htri u)
  have hh' : 5 * degree G u < (2 : ℝ) * N := by unfold degree; exact_mod_cast hh
  linarith

theorem fractional_energy_strict (G : Finset (V × V)) (hG : Ordered G)
    (hN : 0 < N) (hbad : Counterexample G) (x : V → ℝ) (hx : FractionalHalf x) :
    (N : ℝ)^2 / 50 < energy G x :=
  lt_of_not_ge fun h => hbad (round_fractional_half G hG hN x hx h)

omit [Fintype V] in
private theorem indicator_symm (G : Finset (V × V)) (u v : V) :
    edgeIndicator G u v = edgeIndicator G v u := by
  simp only [edgeIndicator, adj_symm G u v]

theorem degree_as_sum (G : Finset (V × V)) (u : V) :
    degree G u = ∑ v, edgeIndicator G u v :=
  (degree_card G Finset.univ u).symm

theorem codegree_as_sum (G : Finset (V × V)) (u v : V) :
    codegree G u v = ∑ w, edgeIndicator G u w * edgeIndicator G v w := by
  unfold codegree common
  symm
  calc
    _ = ∑ w, if Adj G u w ∧ Adj G v w then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : Adj G u w <;> by_cases h' : Adj G v w <;> simp [edgeIndicator, h, h']
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem sum_degrees (G : Finset (V × V)) (hG : Ordered G) :
    (∑ v, degree G v) = 2 * (G.card : ℝ) := by
  simp_rw [degree, card_neighbors G hG]
  exact_mod_cast sum_incident G hG

theorem sum_codegrees (G : Finset (V × V)) :
    (∑ p : V × V, codegree G p.1 p.2) = D₂ G := by
  rw [Fintype.sum_prod_type]
  simp_rw [codegree_as_sum]
  calc
    _ = ∑ u, ∑ w, ∑ v, edgeIndicator G u w * edgeIndicator G v w :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ w, ∑ u, ∑ v, edgeIndicator G u w * edgeIndicator G v w := Finset.sum_comm
    _ = _ := by
      unfold D₂
      apply Finset.sum_congr rfl
      intro w _
      rw [degree_as_sum, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [indicator_symm G u w, indicator_symm G v w]

/-- A symmetric weight summed over all adjacent ordered pairs counts each edge twice. -/
theorem ordered_pair_sum (G : Finset (V × V)) (hG : Ordered G)
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    (∑ p : V × V, edgeIndicator G p.1 p.2 * f p.1 p.2) = 2 * ∑ e ∈ G, f e.1 e.2 := by
  have row (p : V × V) :
      edgeIndicator G p.1 p.2 * f p.1 p.2 =
        (if p ∈ G then f p.1 p.2 else 0) + (if p.swap ∈ G then f p.1 p.2 else 0) := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have hn : p.swap ∉ G := fun hp => (hG _ hp).not_gt h
      have he : Adj G p.1 p.2 ↔ p ∈ G := by rw [Adj, ordered_of_lt h, Prod.mk.eta]
      unfold edgeIndicator
      rw [ite_eq_right hn]
      by_cases hp : p ∈ G <;> simp [he, hp]
    · have hn : p ∉ G := fun hp => (hG _ hp).ne h
      have hn' : p.swap ∉ G := fun hp => (hG _ hp).ne h.symm
      have ha : ¬ Adj G p.1 p.2 := fun hp => (adj_ne hG hp) h
      simp [edgeIndicator, hn, hn', ha]
    · have hn : p ∉ G := fun hp => (hG _ hp).not_gt h
      have he : Adj G p.1 p.2 ↔ p.swap ∈ G := by
        rw [adj_symm G p.1 p.2, Adj, ordered_of_lt h]
        rfl
      unfold edgeIndicator
      rw [ite_eq_right hn]
      by_cases hp : p.swap ∈ G <;> simp [he, hp]
  have swapSum : (∑ p : V × V, if p.swap ∈ G then f p.1 p.2 else 0) =
      ∑ p : V × V, if p ∈ G then f p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hf v u]; rfl
  have hsum : (∑ p : V × V, if p ∈ G then f p.1 p.2 else 0) = ∑ p ∈ G, f p.1 p.2 := by
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp
  rw [Finset.sum_congr rfl (fun p _ => row p), Finset.sum_add_distrib, swapSum, hsum]
  ring

theorem cross_neighbors (G : Finset (V × V)) (u v : V) :
    cross G (neighbors G u) (neighbors G v) =
      ∑ b, ∑ y, edgeIndicator G v b * (edgeIndicator G u y * edgeIndicator G b y) := by
  unfold cross neighbors degreeInto
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_filter]
  by_cases hb : Adj G v b
  · simp only [ite_eq_left hb, edgeIndicator, one_mul]
    exact Finset.sum_congr rfl fun y _ => by by_cases hy : Adj G u y <;> simp [hy]
  · rw [ite_eq_right hb]
    symm
    exact Finset.sum_eq_zero fun y _ => by simp [edgeIndicator, hb]

/-- Each unoriented edge contributes a cut between its two neighborhoods. -/
theorem codegree_four_count (G : Finset (V × V)) (hG : Ordered G) :
    H₄ G = 2 * ∑ e ∈ G, cross G (neighbors G e.1) (neighbors G e.2) := by
  let k := edgeIndicator G
  calc
    _ = ∑ a, ∑ b, ∑ x, ∑ y, k a x * k b x * (k a y * k b y) := by
      unfold H₄
      rw [Fintype.sum_prod_type]
      simp_rw [codegree_as_sum, pow_two, Finset.sum_mul, Finset.mul_sum]
      rfl
    _ = ∑ a, ∑ x, ∑ b, ∑ y, k a x * k b x * (k a y * k b y) := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ x, k a x * cross G (neighbors G a) (neighbors G x) := by
      simp_rw [cross_neighbors, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      have hh : k b x = k x b := indicator_symm G b x
      rw [hh, mul_assoc]
    _ = ∑ p : V × V, k p.1 p.2 * cross G (neighbors G p.1) (neighbors G p.2) :=
      (Fintype.sum_prod_type' (fun a x => k a x * cross G (neighbors G a) (neighbors G x))).symm
    _ = _ := ordered_pair_sum G hG
      (fun a x => cross G (neighbors G a) (neighbors G x))
      (fun a x => cross_symm G (neighbors G a) (neighbors G x))

theorem codegree_zero_of_adj (G : Finset (V × V)) (htri : TriangleFree G) {u v : V}
    (huv : Adj G u v) : codegree G u v = 0 := by
  have he : common G u v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := (Finset.mem_filter.mp hw).2
    exact htri u v w huv hh.1 hh.2
  simp [codegree, he]

theorem codegree_diagonal (G : Finset (V × V)) (u : V) :
    codegree G u u = degree G u := by
  unfold codegree degree common neighbors
  simp only [and_self]

theorem diagonal_mem_nonadjacent (G : Finset (V × V)) (hG : Ordered G) (u : V) :
    (u, u) ∈ nonadjacentPairs G :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => adj_ne hG h rfl⟩

theorem nonadjacent_count (G : Finset (V × V)) (hG : Ordered G) :
    ((nonadjacentPairs G).card : ℝ) + 2 * G.card = (N : ℝ)^2 := by
  let s := (Finset.univ : Finset (V × V)).filter (fun p => Adj G p.1 p.2)
  have hcard : (s.card : ℝ) = 2 * G.card := by
    have hh := ordered_pair_sum G hG (fun _ _ => (1 : ℝ)) (by intros; rfl)
    unfold edgeIndicator at hh
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hh
    rw [← Finset.sum_filter] at hh
    simpa only [s, Finset.sum_const, nsmul_eq_mul, mul_one] using hh
  have ht : ((nonadjacentPairs G).card : ℝ) + (s.card : ℝ) = (N : ℝ)^2 := by
    have hn : (nonadjacentPairs G).card + s.card = N^2 := by
      simpa only [nonadjacentPairs, s, Finset.card_univ, Fintype.card_prod, pow_two, add_comm] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × V)))
          (fun p => Adj G p.1 p.2))
    exact_mod_cast hn
  rwa [hcard] at ht

private theorem cauchy_count {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ v ∈ S, f v)^2 ≤ (S.card : ℝ) * ∑ v ∈ S, (f v)^2 := by
  simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq S f (fun _ => (1 : ℝ)))

private theorem sum_nonadjacent (G : Finset (V × V)) (f : V × V → ℝ)
    (h : ∀ p : V × V, Adj G p.1 p.2 → f p = 0) :
    (∑ p ∈ nonadjacentPairs G, f p) = ∑ p, f p := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  exact h p (by simpa [nonadjacentPairs] using hp)

theorem codegree_moment (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G) :
    (D₂ G)^2 + 2 * (G.card : ℝ) * H₄ G ≤ (N : ℝ)^2 * H₄ G := by
  have h := cauchy_count (nonadjacentPairs G) (fun p => codegree G p.1 p.2)
  have h₁ := sum_nonadjacent G (fun p => codegree G p.1 p.2) (fun _ => codegree_zero_of_adj G htri)
  have h₂ := sum_nonadjacent G (fun p => (codegree G p.1 p.2)^2) (fun _ hp => by
    rw [codegree_zero_of_adj G htri hp]; norm_num)
  rw [h₁, h₂, sum_codegrees, ← H₄] at h
  have hcard : ((nonadjacentPairs G).card : ℝ) = (N : ℝ)^2 - 2 * G.card := by
    linarith only [nonadjacent_count G hG]
  rw [hcard] at h
  nlinarith only [h]

theorem degree_moment (G : Finset (V × V)) (hG : Ordered G) :
    4 * (G.card : ℝ)^2 ≤ (N : ℝ) * D₂ G := by
  have h := cauchy_count Finset.univ (degree G)
  rw [sum_degrees G hG, Finset.card_univ, ← D₂] at h
  nlinarith only [h]


def remainder (G : Finset (V × V)) (u v : V) : Finset V :=
  Finset.univ \ (neighbors G u ∪ neighbors G v)

noncomputable def pickRate (G : Finset (V × V)) (u v : V) : ℝ :=
  ((N : ℝ) / 2 - degree G u) / (remainder G u v).card

noncomputable def edgeHalf (G : Finset (V × V)) (u v : V) : V → ℝ :=
  selection (neighbors G u) ∅ (remainder G u v) (pickRate G u v)

private theorem remainder_swap (G : Finset (V × V)) (u v : V) :
    remainder G u v = remainder G v u := by simp [remainder, Finset.union_comm]

theorem adjacent_disjoint (G : Finset (V × V)) (htri : TriangleFree G) (u v : V)
    (huv : Adj G u v) : Disjoint (neighbors G u) (neighbors G v) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  exact htri u v w huv ((mem_neighbors G u w).mp hw) ((mem_neighbors G v w).mp hw')

private theorem remainder_disjoint (G : Finset (V × V)) (u v : V) :
    Disjoint (neighbors G u) (remainder G u v) :=
  Finset.disjoint_left.mpr fun _ hw hr =>
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ hw)

private theorem remainder_mass (G : Finset (V × V)) (htri : TriangleFree G) (u v : V)
    (huv : Adj G u v) :
    (remainder G u v).card + degree G u + degree G v = (N : ℝ) := by
  have hn : (remainder G u v).card + (neighbors G u).card + (neighbors G v).card = N := by
    have hh := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (neighbors G u ∪ neighbors G v))
    rw [Finset.card_union_of_disjoint (adjacent_disjoint G htri u v huv)] at hh
    simpa [remainder, Nat.add_assoc] using hh
  unfold degree
  exact_mod_cast hn

private theorem one_partition (G : Finset (V × V)) (htri : TriangleFree G) (u v : V)
    (huv : Adj G u v) : selection (neighbors G u) (neighbors G v) (remainder G u v) 1 =
      (fun _ => (1 : ℝ)) := by
  ext w
  have hd := adjacent_disjoint G htri u v huv
  by_cases ha : w ∈ neighbors G u
  · have hb : w ∉ neighbors G v := Finset.disjoint_left.mp hd ha
    simp [selection, indicator, remainder, ha, hb]
  · by_cases hb : w ∈ neighbors G v
    · simp [selection, indicator, remainder, ha, hb]
    · simp [selection, indicator, remainder, ha, hb]

theorem partition_edges (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) (huv : Adj G u v) :
    (G.card : ℝ) = cross G (neighbors G u) (neighbors G v) +
      cross G (neighbors G u) (remainder G u v) + cross G (neighbors G v) (remainder G u v) +
      inside G (remainder G u v) := by
  have he := selection_energy G hG (neighbors G u) (neighbors G v) (remainder G u v) 1
  rw [one_partition G htri u v huv,
    inside_independent G hG _ (neighbors_independent G htri u),
    inside_independent G hG _ (neighbors_independent G htri v)] at he
  have hg : energy G (fun _ => (1 : ℝ)) = (G.card : ℝ) := by simp [energy]
  simpa [hg] using he

private theorem edgeHalf_energy (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) :
    energy G (edgeHalf G u v) =
      pickRate G u v * cross G (neighbors G u) (remainder G u v) +
      (pickRate G u v)^2 * inside G (remainder G u v) := by
  unfold edgeHalf
  rw [selection_energy G hG, inside_independent G hG _ (neighbors_independent G htri u)]
  simp

/-- The two endpoint halves, the positive complementary rates, and their energy relation. -/
theorem edge_halves (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (u v : V) (huv : Adj G u v) (hu : degree G u < (N : ℝ) / 2)
    (hv : degree G v < (N : ℝ) / 2) :
    0 < pickRate G u v ∧ 0 < pickRate G v u ∧ pickRate G u v + pickRate G v u = 1 ∧
      FractionalHalf (edgeHalf G u v) ∧ FractionalHalf (edgeHalf G v u) ∧
      pickRate G v u * energy G (edgeHalf G u v) +
      pickRate G u v * energy G (edgeHalf G v u) =
        pickRate G u v * pickRate G v u * (G.card - cross G (neighbors G u) (neighbors G v)) := by
  let p := pickRate G u v
  let q := pickRate G v u
  let r : ℝ := (remainder G u v).card
  have hm := remainder_mass G htri u v huv
  have hp' : 0 < (N : ℝ) / 2 - degree G u := sub_pos.mpr hu
  have hq' : 0 < (N : ℝ) / 2 - degree G v := sub_pos.mpr hv
  have hr : 0 < r := by dsimp [r]; linarith
  have hpr : p * r = (N : ℝ) / 2 - degree G u := div_mul_cancel₀ _ hr.ne'
  have hqR : q * r = (N : ℝ) / 2 - degree G v := by
    dsimp [q, r, pickRate]
    rw [← remainder_swap G u v]
    exact div_mul_cancel₀ _ hr.ne'
  have hp : 0 < p := div_pos hp' hr
  have hq : 0 < q := by dsimp [q, pickRate]; rw [← remainder_swap G u v]; exact div_pos hq' hr
  have hpq : p + q = 1 := by
    apply mul_right_cancel₀ hr.ne'
    rw [add_mul, hpr, hqR, one_mul]
    dsimp [r]
    linarith
  refine ⟨hp, hq, hpq, ?_, ?_, ?_⟩
  · apply selection_feasible _ _ _ _ hp.le (by linarith) (by simp)
      (remainder_disjoint G u v) (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    change degree G u + p*r = _
    rw [hpr]; ring
  · apply selection_feasible _ _ _ _ hq.le (by linarith) (by simp)
      (remainder_disjoint G v u) (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero]
    rw [← remainder_swap G u v]
    change degree G v + q*r = _
    rw [hqR]; ring
  · rw [edgeHalf_energy G hG htri u v, edgeHalf_energy G hG htri v u, ← remainder_swap G u v]
    change q * (p * cross G (neighbors G u) (remainder G u v) + p^2 * inside G (remainder G u v)) +
      p * (q * cross G (neighbors G v) (remainder G u v) + q^2 * inside G (remainder G u v)) = _
    rw [partition_edges G hG htri u v huv]
    change _ = p*q*(_ - _)
    have hh : (p+q) * (p*q * inside G (remainder G u v)) =
        p*q * inside G (remainder G u v) := by rw [hpq, one_mul]
    nlinarith only [hh]

private theorem positive_edges (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (hbad : Counterexample G) : 0 < (G.card : ℝ) := by
  have hh : FractionalHalf (fun _ : V => (1 : ℝ) / 2) := by
    constructor
    · intro; norm_num
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h := fractional_energy_strict G hG hN hbad _ hh
  simp only [energy, Finset.sum_const, nsmul_eq_mul] at h
  nlinarith only [h, sq_nonneg (N : ℝ)]

theorem edge_cut_strict (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (hbad : Counterexample G) (u v : V) (huv : Adj G u v) :
    4 * ((N : ℝ)^2 / 50) < (G.card : ℝ) - cross G (neighbors G u) (neighbors G v) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu : degree G u < (N : ℝ) / 2 := by linarith [degree_barrier G hG htri hN hbad u]
  have hv : degree G v < (N : ℝ) / 2 := by linarith [degree_barrier G hG htri hN hbad v]
  obtain ⟨hp, hq, hs, hx, hy, he⟩ := edge_halves G hG htri u v huv hu hv
  let p := pickRate G u v
  let q := pickRate G v u
  let K := (G.card : ℝ) - cross G (neighbors G u) (neighbors G v)
  let T := (N : ℝ)^2 / 50
  have hx' := mul_lt_mul_of_pos_left (fractional_energy_strict G hG hN hbad _ hx) hq
  have hy' := mul_lt_mul_of_pos_left (fractional_energy_strict G hG hN hbad _ hy) hp
  have hT : T < p*q*K := by
    have hw := add_lt_add hx' hy'
    rw [he] at hw
    change q*T + p*T < p*q*K at hw
    rwa [← add_mul, add_comm q p, hs, one_mul] at hw
  have hk : 0 < K := pos_of_mul_pos_right ((by dsimp [T]; positivity : 0 ≤ T).trans_lt hT)
    (mul_nonneg hp.le hq.le)
  have hpq : p*q ≤ 1/4 := by
    have hh := congrArg (fun x : ℝ => x^2) hs
    change (p+q)^2 = (1 : ℝ)^2 at hh
    nlinarith only [hh, sq_nonneg (p-q)]
  have hut := mul_le_mul_of_nonneg_right hpq hk.le
  change 4*T < K
  linarith only [hT, hut]

theorem strict_codegree_barrier (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (hbad : Counterexample G) :
    25 * H₄ G + 4 * (G.card : ℝ) * (N : ℝ)^2 < 50 * (G.card : ℝ)^2 := by
  have hp := positive_edges G hG hN hbad
  have hg : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
  have h (e : V × V) (he : e ∈ G) :
      4 * ((N : ℝ)^2 / 50) < (G.card : ℝ) - cross G (neighbors G e.1) (neighbors G e.2) := by
    apply edge_cut_strict G hG htri hN hbad
    rw [Adj, ordered_of_lt (hG e he), Prod.mk.eta]
    exact he
  have hh := Finset.sum_lt_sum_of_nonempty hg h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul] at hh
  have hk := codegree_four_count G hG
  nlinarith only [hh, hk]


/-- Combining the strict edge bound with both moment inequalities eliminates the moments. -/
theorem cubic_restriction (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (hbad : Counterexample G) :
    200 * (G.card : ℝ)^3 + 50 * (G.card : ℝ)^2 * (N : ℝ)^2 + 2 * (N : ℝ)^6 <
      29 * (G.card : ℝ) * (N : ℝ)^4 := by
  let n : ℝ := N
  let m : ℝ := G.card
  let k := n^2 - 2*m
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  have hm : 0 < m := positive_edges G hG hN hbad
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hN
  have hnon : (nonadjacentPairs G).Nonempty := ⟨(u, u), diagonal_mem_nonadjacent G hG u⟩
  have hc : 0 < ((nonadjacentPairs G).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnon
  have hkn : 0 < k := by
    dsimp [k, n, m]
    linarith only [hc, nonadjacent_count G hG]
  have hdegree : 4*m^2 ≤ n * D₂ G := degree_moment G hG
  have hcode : (D₂ G)^2 ≤ k * H₄ G := by
    have hh := codegree_moment G hG htri
    change (D₂ G)^2 + 2*m*H₄ G ≤ n^2*H₄ G at hh
    dsimp [k]
    nlinarith only [hh]
  have hupper : 25*H₄ G < 50*m^2 - 4*m*n^2 := by
    have hh := strict_codegree_barrier G hG htri hN hbad
    change 25*H₄ G + 4*m*n^2 < 50*m^2 at hh
    linarith
  have hlow : 16*m^4 ≤ n^2*k*H₄ G := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4*m^2) hdegree 2
    have hh' := mul_le_mul_of_nonneg_left hcode (sq_nonneg n)
    nlinarith only [hh, hh']
  have ht := mul_lt_mul_of_pos_left hupper (mul_pos (sq_pos_of_pos hn) hkn)
  have hl := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 25)
  have h : 400*m^4 < n^2*k*(50*m^2 - 4*m*n^2) := by nlinarith only [ht, hl]
  change 200*m^3 + 50*m^2*n^2 + 2*n^6 < 29*m*n^4
  by_contra! hcontra
  have hp := mul_nonneg (sub_nonneg.mpr hcontra) (by positivity : 0 ≤ 2*m)
  dsimp [k] at h
  nlinarith only [h, hp]

private theorem density_gap (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/12) :
    0 ≤ 200*t^3 + 50*t^2 - 29*t + 2 := by
  have hs := pow_le_pow_left₀ ht ht' 2
  have hcoef : 0 ≤ 29 - 50*(t+1/12) - 200*(t^2+t/12+1/144) := by
    nlinarith only [ht', hs]
  have hp := mul_nonneg (sub_nonneg.mpr ht') hcoef
  nlinarith only [hp]

/-- The cubic excludes all edge densities at or below one sixth of ordered pairs. -/
theorem edge_count_restriction (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (hbad : Counterexample G) :
    N^2 < 12 * G.card := by
  let n : ℝ := N
  let m : ℝ := G.card
  let t := m/n^2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have htn : t*n^2 = m := div_mul_cancel₀ _ hn2.ne'
  by_contra! hh
  have hnr : 12*m ≤ n^2 := by dsimp [m, n]; exact_mod_cast hh
  have ht0 : 0 ≤ t := div_nonneg (by dsimp [m]; positivity) hn2.le
  have ht1 : t ≤ 1/12 := (div_le_iff₀ hn2).mpr (by linarith only [hnr])
  have h := mul_nonneg (density_gap t ht0 ht1) (pow_nonneg hn.le 6)
  have heq : (200*t^3 + 50*t^2 - 29*t + 2)*n^6 =
      200*m^3 + 50*m^2*n^2 - 29*m*n^4 + 2*n^6 := by
    calc
      _ = 200*(t*n^2)^3 + 50*(t*n^2)^2*n^2 - 29*(t*n^2)*n^4 + 2*n^6 := by ring
      _ = _ := by rw [htn]
  rw [heq] at h
  have hc := cubic_restriction G hG htri hN hbad
  change 200*m^3 + 50*m^2*n^2 + 2*n^6 < 29*m*n^4 at hc
  linarith only [h, hc]


def crossEdges (G : Finset (V × V)) (A B : Finset V) : Finset (V × V) :=
  G.filter (fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A))

private theorem cross_as_pairs (G : Finset (V × V)) (S T : Finset V) :
    (∑ p : V × V, if p.1 ∈ T ∧ p.2 ∈ S then edgeIndicator G p.1 p.2 else 0) =
      cross G S T := by
  rw [Fintype.sum_prod_type]
  have h (u : V) :
      (∑ v, if u ∈ T ∧ v ∈ S then edgeIndicator G u v else 0) =
        if u ∈ T then degreeInto G S u else 0 := by
    by_cases hu : u ∈ T
    · simp only [hu, true_and, ite_true]
      rw [← Finset.sum_filter]
      unfold degreeInto
      congr 1
      ext v
      simp
    · simp [hu]
  simp_rw [h]
  rw [← Finset.sum_filter]
  unfold cross
  congr 1
  ext u
  simp

/-- A cut of disjoint sets counts each represented edge once. -/
theorem cross_counted_once (G : Finset (V × V)) (hG : Ordered G) (A B : Finset V)
    (hd : Disjoint A B) : cross G A B = ((crossEdges G A B).card : ℝ) := by
  let f := fun u v => if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then (1 : ℝ) else 0
  have hf (u v : V) : f u v = f v u := by simp only [f, and_comm, or_comm]
  have ht := ordered_pair_sum G hG f hf
  have hc : (∑ e ∈ G, f e.1 e.2) = ((crossEdges G A B).card : ℝ) := by
    dsimp [f]
    rw [← Finset.sum_filter]
    simp [crossEdges]
  have hsplit (e : V × V) :
      edgeIndicator G e.1 e.2 * f e.1 e.2 =
        (if e.1 ∈ B ∧ e.2 ∈ A then edgeIndicator G e.1 e.2 else 0) +
        (if e.1 ∈ A ∧ e.2 ∈ B then edgeIndicator G e.1 e.2 else 0) := by
    by_cases h : e.1 ∈ A ∧ e.2 ∈ B
    · have hn : ¬ (e.1 ∈ B ∧ e.2 ∈ A) := fun hp => Finset.disjoint_left.mp hd h.1 hp.1
      simp [f, h, hn]
    · by_cases h' : e.1 ∈ B ∧ e.2 ∈ A <;> simp [f, h, h']
  rw [Finset.sum_congr rfl (fun e _ => hsplit e), Finset.sum_add_distrib,
    cross_as_pairs, cross_as_pairs, hc, ← cross_symm G A B] at ht
  linarith only [ht]

theorem codegree_four_edges (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G) :
    H₄ G = 2 * ∑ e ∈ G, ((crossEdges G (neighbors G e.1) (neighbors G e.2)).card : ℝ) := by
  rw [codegree_four_count G hG]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have hadj : Adj G e.1 e.2 := by rw [Adj, ordered_of_lt (hG e he), Prod.mk.eta]; exact he
  exact cross_counted_once G hG _ _ (adjacent_disjoint G htri _ _ hadj)

end Erdos128Research.Clebsch.CodegreeBarrier
