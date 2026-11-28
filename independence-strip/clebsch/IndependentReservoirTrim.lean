import clebsch.EndpointPoolCompletion

open scoped BigOperators
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.CodegreeBarrier

namespace Erdos128Research.Clebsch.IndependentReservoirTrim

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem sum_endpoint_degrees (G : Finset (V × V)) (hG : Ordered G) :
    (∑ e ∈ G, (degree G e.1 + degree G e.2)) = D₂ G := by
  have hpair := ordered_pair_sum G hG (fun u v => degree G u + degree G v)
    (fun _ _ => add_comm _ _)
  have hs₁ : (∑ u, ∑ v, edgeIndicator G u v * degree G u) = D₂ G := by
    unfold D₂
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, ← degree_as_sum G u, pow_two]
  have hs₂ : (∑ u, ∑ v, edgeIndicator G u v * degree G v) = D₂ G := by
    rw [Finset.sum_comm]
    unfold D₂
    apply Finset.sum_congr rfl
    intro v _
    simp_rw [show ∀ u, edgeIndicator G u v = edgeIndicator G v u by
      intro u
      simp only [edgeIndicator, adj_symm G u v]]
    rw [← Finset.sum_mul, ← degree_as_sum G v, pow_two]
  rw [Fintype.sum_prod_type] at hpair
  simp only [mul_add, Finset.sum_add_distrib] at hpair
  rw [hs₁, hs₂] at hpair
  rw [Finset.sum_add_distrib]
  linarith only [hpair]

/-- Mantel's inequality on an induced ordered edge set, with each unordered
edge counted once. -/
theorem induced_mantel (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (S : Finset V) : 4 * ((inducedEdges G S).card : ℝ) ≤ (S.card : ℝ)^2 := by
  let H := inducedEdges G S
  have hedge (e : V × V) (he : e ∈ H) : e ∈ G ∧ e.1 ∈ S ∧ e.2 ∈ S :=
    Finset.mem_filter.mp he
  have hH : Ordered H := fun e he => hG e (hedge e he).1
  have hHT : TriangleFree H := fun _ _ _ h₁ h₂ h₃ =>
    htri _ _ _ (hedge _ h₁).1 (hedge _ h₂).1 (hedge _ h₃).1
  have hends (u v : V) (h : Adj H u v) : u ∈ S ∧ v ∈ S := by
    have ha := (hedge _ h).2
    rcases le_total u v with huv | hvu
    · simpa [orderedEdge, min_eq_left huv, max_eq_right huv] using ha
    · simpa [orderedEdge, min_eq_right hvu, max_eq_left hvu, and_comm] using ha
  have hsub (v : V) : neighbors H v ⊆ S := fun w hw => (hends v w (mem_neighbors H v w |>.mp hw)).2
  have hz (v : V) (hv : v ∉ S) : degree H v = 0 := by
    have h : neighbors H v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun w hw => hv (hends v w (mem_neighbors H v w |>.mp hw)).1)
    simp [degree, h]
  have hs₁ : (∑ v ∈ S, degree H v) = 2 * (H.card : ℝ) := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun v _ h => hz v h), sum_degrees H hH]
  have hs₂ : (∑ v ∈ S, degree H v ^ 2) = D₂ H := by
    unfold D₂
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    simp [hz v hv]
  have hc : (∑ v ∈ S, degree H v)^2 ≤ (S.card : ℝ) * ∑ v ∈ S, degree H v ^ 2 := by
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S (degree H) (fun _ => (1 : ℝ))
  rw [hs₁, hs₂] at hc
  have hupper : D₂ H ≤ (H.card : ℝ) * S.card := by
    rw [← sum_endpoint_degrees H hH, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    have hAdj : Adj H e.1 e.2 := by
      rcases e with ⟨u,v⟩
      simpa [Adj, ordered_of_lt (hH _ he)] using he
    have hs : (neighbors H e.1 ∪ neighbors H e.2).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset (hsub _) (hsub _))
    rw [Finset.card_union_of_disjoint (adjacent_disjoint H hHT _ _ hAdj)] at hs
    unfold degree
    exact_mod_cast hs
  have hmul := mul_le_mul_of_nonneg_left hupper (show (0 : ℝ) ≤ S.card by positivity)
  have hbound : (4 * (H.card : ℝ)) * H.card ≤ (S.card : ℝ)^2 * H.card := by
    nlinarith only [hc, hmul]
  by_cases hzero : H.card = 0
  · change 4 * (H.card : ℝ) ≤ (S.card : ℝ)^2
    simp [hzero]
  · exact le_of_mul_le_mul_right hbound (show (0 : ℝ) < H.card by exact_mod_cast Nat.pos_of_ne_zero hzero)

private theorem inside_union (G : Finset (V × V)) (hG : Ordered G)
    (P T : Finset V) (hdis : Disjoint P T) :
    inside G (P ∪ T) = inside G P + inside G T + cross G P T := by
  have hs : selection P T ∅ 0 = indicator (P ∪ T) := by
    funext v
    by_cases hp : v ∈ P
    · have hn := Finset.disjoint_left.mp hdis hp
      simp [selection, indicator, hp, hn]
    · by_cases ht : v ∈ T <;> simp [selection, indicator, hp, ht]
  have he := selection_energy G hG P T ∅ 0
  rw [hs, ← inside] at he
  simpa using he

/-- Retain an independent reservoir and choose the remaining vertices by
minimum boundary price. The chosen trim has no coloring requirement. -/
theorem cheapest_trim (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (P D : Finset V) (hP : Independent G P) (hd : Disjoint P D)
    (r : ℕ) (hr : r ≤ D.card) :
    ∃ T ⊆ D, T.card = r ∧ (P ∪ T).card = P.card + r ∧
      (∀ U ⊆ D, U.card = r → cross G P T ≤ cross G P U) ∧
      ((inducedEdges G (P ∪ T)).card : ℝ) ≤
        cross G P T + min ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ) := by
  obtain ⟨T,hTD,hT,hopt⟩ :=
    TrimmingCriterion.exists_maximum_deletion D r hr (fun v => -degreeInto G P v)
  have hdis : Disjoint P T := hd.mono_right hTD
  have hsum : inside G (P ∪ T) = inside G T + cross G P T := by
    rw [inside_union G hG P T hdis, inside_independent G hG P hP, zero_add]
  simp only [SmallOrderGreedy.inside_card] at hsum
  refine ⟨T,hTD,hT,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hT]
  · intro U hUD hU
    unfold cross
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hopt U hUD hU
  · rw [hsum]
    have hM := induced_mantel G hG htri T
    rw [hT] at hM
    have hE : (inducedEdges G T).card ≤ (inducedEdges G D).card :=
      Finset.card_le_card (fun e he => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp he).1, hTD (Finset.mem_filter.mp he).2.1,
          hTD (Finset.mem_filter.mp he).2.2⟩)
    have hmin : ((inducedEdges G T).card : ℝ) ≤
        min ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ) :=
      le_min (by linarith only [hM]) (by exact_mod_cast hE)
    linarith only [hmin]

/-- A cheap reservoir and a sufficiently large supply of cheap boundary
vertices yield an exact floor-half, allowing edges among all those vertices. -/
theorem half_of_boundary_cap (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (P D : Finset V) (hP : Independent G P) (hd : Disjoint P D)
    (r : ℕ) (hr : r ≤ D.card) (hmass : P.card + r = Fintype.card V / 2)
    (b : ℝ) (hprice : ∀ v ∈ D, degreeInto G P v ≤ b)
    (hbudget : (r : ℝ) * b + min ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ) ≤
      (Fintype.card V : ℝ)^2 / 50) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ P ⊆ S ∧ S ⊆ P ∪ D ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 50 := by
  obtain ⟨T,hTD,hT,hcard,_,hcost⟩ := cheapest_trim G hG htri P D hP hd r hr
  have hbound : cross G P T ≤ (r : ℝ) * b := by
    unfold cross
    calc
      _ ≤ ∑ _v ∈ T, b := Finset.sum_le_sum fun v hv => hprice v (hTD hv)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hT]
  exact ⟨P ∪ T, hcard.trans hmass, Finset.subset_union_left,
    Finset.union_subset_union (Finset.Subset.refl _) hTD, by linarith only [hcost,hbound,hbudget]⟩

/-- In a counterexample, a feasible reservoir cannot have enough outsiders
below a price that meets the joint boundary and internal-edge budget. -/
theorem boundary_cap_excluded (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hbad : Counterexample G) (P D : Finset V) (hP : Independent G P) (hd : Disjoint P D)
    (r : ℕ) (hr : r ≤ D.card) (hmass : P.card + r = Fintype.card V / 2)
    (b : ℝ) (hprice : ∀ v ∈ D, degreeInto G P v ≤ b) :
    (Fintype.card V : ℝ)^2 / 50 <
      (r : ℝ) * b + min ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ) := by
  apply lt_of_not_ge
  intro hbudget
  obtain ⟨S,hS,_,_,he⟩ := half_of_boundary_cap G hG htri P D hP hd r hr hmass b hprice hbudget
  exact hbad ⟨S,hS,he⟩


/-- A fully quantitative necessary condition. Every independent reservoir of
mass at least three eighths in a counterexample has too few outsiders with
boundary price at most 103/800 of the graph order. -/
theorem cheap_outsiders_lt_of_counterexample (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hbad : Counterexample G)
    (P : Finset V) (hP : Independent G P)
    (hlarge : 3 * Fintype.card V ≤ 8 * P.card)
    (hsmall : P.card ≤ Fintype.card V / 2) :
    ((Finset.univ \ P).filter
      (fun v => degreeInto G P v ≤ (103 : ℝ) * Fintype.card V / 800)).card <
      Fintype.card V / 2 - P.card := by
  let N := Fintype.card V
  let r := N / 2 - P.card
  let b : ℝ := 103 * N / 800
  let D : Finset V := (Finset.univ \ P).filter (fun v => degreeInto G P v ≤ b)
  have hd : Disjoint P D := Finset.disjoint_left.mpr fun _ hp hx =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 hp
  have hp : ∀ v ∈ D, degreeInto G P v ≤ b := fun _ hv => (Finset.mem_filter.mp hv).2
  change D.card < r
  by_contra! hr
  have hmass : P.card + r = N / 2 := by dsimp [r]; omega
  have hrn : 8 * r ≤ N := by dsimp [r] at *; omega
  have hrR : 0 ≤ (r : ℝ) := by positivity
  have hnR : 0 ≤ (N : ℝ) := by positivity
  have hle : (r : ℝ) ≤ (N : ℝ) / 8 := by
    have hh : (8 : ℝ) * r ≤ N := by exact_mod_cast hrn
    linarith only [hh]
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hmul := mul_le_mul_of_nonneg_right hle hb
  have hs := mul_self_le_mul_self hrR hle
  have hmin := min_le_left ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ)
  dsimp [b] at hmul
  have hbudget : (r : ℝ) * b + min ((r : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ) ≤
      (N : ℝ)^2 / 50 := by
    dsimp [b]
    nlinarith only [hmul, hs, hmin]
  obtain ⟨S,hS,_,_,he⟩ := half_of_boundary_cap G hG htri P D hP hd r hr hmass b hp hbudget
  exact hbad ⟨S,hS,he⟩

/-- The sparse unbounded-color branch of the weighted shadow construction.
The graph need only satisfy the stated size, independence and cut data. -/
theorem weighted_shadow_bound (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (q : ℕ) (hN : Fintype.card V = 16 * q)
    (P D : Finset V) (hP : Independent G P) (hd : Disjoint P D)
    (hPsize : P.card = 6 * q) (hD : 2 * q ≤ D.card)
    (hprice : ∀ v ∈ D, degreeInto G P v ≤ (q : ℝ) / 2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ P ⊆ S ∧ S ⊆ P ∪ D ∧
      ((inducedEdges G S).card : ℝ) ≤ 2 * (q : ℝ)^2 := by
  obtain ⟨T,hTD,hT,hcard,_,hcost⟩ := cheapest_trim G hG htri P D hP hd (2*q) hD
  have hbound : cross G P T ≤ ((2*q : ℕ) : ℝ) * ((q : ℝ) / 2) := by
    unfold cross
    calc
      _ ≤ ∑ _v ∈ T, (q : ℝ) / 2 := Finset.sum_le_sum fun v hv => hprice v (hTD hv)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hT]
  have hmin := min_le_left (((2*q : ℕ) : ℝ)^2 / 4) ((inducedEdges G D).card : ℝ)
  refine ⟨P ∪ T, by rw [hcard,hPsize,hN]; omega, Finset.subset_union_left,
    Finset.union_subset_union (Finset.Subset.refl _) hTD, ?_⟩
  push_cast at hcost hbound hmin
  nlinarith only [hcost, hbound, hmin]

end Erdos128Research.Clebsch.IndependentReservoirTrim
