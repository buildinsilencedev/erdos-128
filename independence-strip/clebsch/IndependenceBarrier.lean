import clebsch.OrderedGraphTransport

open scoped BigOperators
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.IndependenceBarrier

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

omit [Fintype V] in
def Independent (G : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ¬ Adj G v w

omit [Fintype V] in
instance (G : Finset (V × V)) (S : Finset V) : Decidable (Independent G S) :=
  decidable_of_iff (∀ v w : ↥S, ¬ Adj G v w) ⟨
    fun h v hv w hw => h ⟨v, hv⟩ ⟨w, hw⟩,
    fun h v w => h v v.property w w.property⟩

def indicator (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

def edgeIndicator (G : Finset (V × V)) (v w : V) : ℝ := if Adj G v w then 1 else 0

def degreeInto (G : Finset (V × V)) (S : Finset V) (v : V) : ℝ :=
  ∑ w ∈ S, edgeIndicator G v w

def cross (G : Finset (V × V)) (S T : Finset V) : ℝ :=
  ∑ v ∈ T, degreeInto G S v

def inside (G : Finset (V × V)) (S : Finset V) : ℝ := energy G (indicator S)

def bilinear (G : Finset (V × V)) (x y : V → ℝ) : ℝ :=
  ∑ u, ∑ v, edgeIndicator G u v * x u * y v

omit [Fintype V] in
private theorem edgeIndicator_symm (G : Finset (V × V)) (v w : V) :
    edgeIndicator G v w = edgeIndicator G w v := by
  simp only [edgeIndicator, adj_symm G v w]

private theorem bilinear_symm (G : Finset (V × V)) (x y : V → ℝ) :
    bilinear G x y = bilinear G y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  congr 1
  ext u
  congr 1
  ext v
  rw [edgeIndicator_symm G v u]
  ring

private theorem bilinear_add (G : Finset (V × V)) (x y z : V → ℝ) :
    bilinear G (fun v => x v + y v) z = bilinear G x z + bilinear G y z := by
  simp [bilinear, mul_add, add_mul, Finset.sum_add_distrib]

private theorem bilinear_scale (G : Finset (V × V)) (t : ℝ) (x y : V → ℝ) :
    bilinear G (fun v => t * x v) y = t * bilinear G x y := by
  simp only [bilinear, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

private theorem bilinear_add_right (G : Finset (V × V)) (x y z : V → ℝ) :
    bilinear G x (fun v => y v + z v) = bilinear G x y + bilinear G x z := by
  simp [bilinear, mul_add, Finset.sum_add_distrib]

private theorem bilinear_scale_right (G : Finset (V × V)) (t : ℝ) (x y : V → ℝ) :
    bilinear G x (fun v => t * y v) = t * bilinear G x y := by
  rw [bilinear_symm G x _, bilinear_scale, bilinear_symm G y x]

private theorem sum_members (S : Finset V) (f : V → ℝ) :
    (∑ v, if v ∈ S then f v else 0) = ∑ v ∈ S, f v := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

private theorem bilinear_indicators (G : Finset (V × V)) (S T : Finset V) :
    bilinear G (indicator T) (indicator S) = cross G S T := by
  unfold bilinear cross degreeInto
  rw [← sum_members T]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ T
  · rw [ite_eq_left hu, ← sum_members S]
    exact Finset.sum_congr rfl fun v _ => by
      by_cases hv : v ∈ S <;> simp [indicator, hu, hv]
  · simp [indicator, hu]

omit [Fintype V] in
theorem degree_card (G : Finset (V × V)) (S : Finset V) (v : V) :
    degreeInto G S v = (((S.filter fun w => Adj G v w).card : ℕ) : ℝ) := by
  unfold degreeInto edgeIndicator
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] in
theorem degree_bounds (G : Finset (V × V)) (S : Finset V) (v : V) :
    0 ≤ degreeInto G S v ∧ degreeInto G S v ≤ S.card := by
  rw [degree_card]
  exact ⟨by positivity, by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)⟩

theorem cross_symm (G : Finset (V × V)) (S T : Finset V) : cross G S T = cross G T S := by
  rw [← bilinear_indicators, bilinear_symm, bilinear_indicators]

private theorem sum_on_edges (G : Finset (V × V)) (x : V → ℝ) :
    (∑ p : V × V, if p ∈ G then x p.1 * x p.2 else 0) = energy G x := by
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp

theorem twice_energy (G : Finset (V × V)) (hG : Ordered G) (x : V → ℝ) :
    bilinear G x x = 2 * energy G x := by
  have row (p : V × V) :
      edgeIndicator G p.1 p.2 * x p.1 * x p.2 =
        (if p ∈ G then x p.1 * x p.2 else 0) +
        (if p.swap ∈ G then x p.1 * x p.2 else 0) := by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have hn : p.swap ∉ G := fun hp => (hG _ hp).not_gt h
      have he : Adj G p.1 p.2 ↔ p ∈ G := by
        rw [Adj, ordered_of_lt h, Prod.mk.eta]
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
  have swapSum : (∑ p : V × V, if p.swap ∈ G then x p.1 * x p.2 else 0) =
      ∑ p : V × V, if p ∈ G then x p.1 * x p.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp [mul_comm]
  unfold bilinear
  rw [← Fintype.sum_prod_type' (fun u v => edgeIndicator G u v * x u * x v)]
  rw [Finset.sum_congr rfl (fun p _ => row p), Finset.sum_add_distrib, swapSum, sum_on_edges]
  ring

private theorem bilinear_inside (G : Finset (V × V)) (hG : Ordered G) (S : Finset V) :
    bilinear G (indicator S) (indicator S) = 2 * inside G S :=
  twice_energy G hG _

theorem inside_independent (G : Finset (V × V)) (hG : Ordered G) (S : Finset V)
    (hs : Independent G S) : inside G S = 0 := by
  have hh : cross G S S = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    apply Finset.sum_eq_zero
    intro w hw
    simp [edgeIndicator, hs v hv w hw]
  rw [← bilinear_indicators, bilinear_inside G hG] at hh
  linarith

theorem inside_bound (G : Finset (V × V)) (hG : Ordered G) (S : Finset V) :
    2 * inside G S ≤ (S.card : ℝ)^2 := by
  rw [← bilinear_inside G hG, bilinear_indicators]
  calc
    _ ≤ ∑ _v ∈ S, (S.card : ℝ) := Finset.sum_le_sum fun v _ => (degree_bounds G S v).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

def selection (B E F : Finset V) (t : ℝ) (v : V) : ℝ :=
  indicator B v + indicator E v + t * indicator F v

theorem selection_energy (G : Finset (V × V)) (hG : Ordered G)
    (B E F : Finset V) (t : ℝ) :
    energy G (selection B E F t) =
      inside G B + inside G E + cross G B E +
        t * cross G B F + t * cross G E F + t^2 * inside G F := by
  have he := twice_energy G hG (selection B E F t)
  unfold selection at he
  simp only [bilinear_add, bilinear_add_right, bilinear_scale, bilinear_scale_right] at he
  rw [bilinear_inside G hG, bilinear_inside G hG, bilinear_inside G hG] at he
  simp only [bilinear_indicators] at he
  rw [cross_symm G E B, cross_symm G F B, cross_symm G F E] at he
  unfold selection
  nlinarith only [he]

private theorem sum_indicator (S : Finset V) : (∑ v, indicator S v) = (S.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  simp

theorem selection_feasible (B E F : Finset V) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hBE : Disjoint B E) (hBF : Disjoint B F) (hEF : Disjoint E F)
    (hm : (B.card : ℝ) + E.card + t * F.card = (N : ℝ) / 2) :
    FractionalHalf (selection B E F t) := by
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hB : v ∈ B
    · have hE : v ∉ E := Finset.disjoint_left.mp hBE hB
      have hF : v ∉ F := Finset.disjoint_left.mp hBF hB
      simp [selection, indicator, hB, hE, hF]
    by_cases hE : v ∈ E
    · have hF := Finset.disjoint_left.mp hEF hE
      simp [selection, indicator, hB, hE, hF]
    by_cases hF : v ∈ F
    · simpa [selection, indicator, hB, hE, hF] using And.intro h0 h1
    · simp [selection, indicator, hB, hE, hF]
  · simpa only [selection, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator] using hm


omit [Fintype V] in
@[simp] private theorem inside_empty (G : Finset (V × V)) : inside G ∅ = 0 := by
  simp [inside, energy, indicator]

omit [Fintype V] in
@[simp] private theorem cross_empty_right (G : Finset (V × V)) (B : Finset V) :
    cross G B ∅ = 0 := by simp [cross]

@[simp] private theorem cross_empty_left (G : Finset (V × V)) (B : Finset V) :
    cross G ∅ B = 0 := by rw [cross_symm]; simp

omit [Fintype V] in
private theorem singleton_independent (G : Finset (V × V)) (hG : Ordered G) (v : V) :
    Independent G {v} := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact adj_ne hG hab (ha.trans hb.symm)

theorem maximum_independent (G : Finset (V × V)) :
    ∃ A : Finset V, Independent G A ∧ ∀ S : Finset V, Independent G S → S.card ≤ A.card := by
  let candidates := (Finset.univ : Finset V).powerset.filter (Independent G)
  have hn : ∅ ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Independent]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hn⟩
  exact ⟨A, (Finset.mem_filter.mp hA).2, fun S hS =>
    hmax S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)⟩

def Admissible (G : Finset (V × V)) (A B : Finset V) : Prop :=
  A ⊆ B ∧ (B.card : ℝ) ≤ (N : ℝ) / 2 ∧
    inside G B ≤ ((N : ℝ) / 2 - A.card) * ((B.card : ℝ) - A.card)

theorem maximum_admissible (G : Finset (V × V)) (hG : Ordered G) (A : Finset V)
    (hA : Independent G A) (ha : (A.card : ℝ) ≤ (N : ℝ) / 2) :
    ∃ B, Admissible G A B ∧ ∀ T, Admissible G A T → T.card ≤ B.card := by
  classical
  let candidates := (Finset.univ : Finset V).powerset.filter (Admissible G A)
  have hn : A ∈ candidates := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.Subset.refl _, ha, by rw [inside_independent G hG A hA]; simp⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨A, hn⟩
  exact ⟨B, (Finset.mem_filter.mp hB).2, fun T hT =>
    hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT⟩)⟩

private theorem inside_insert (G : Finset (V × V)) (hG : Ordered G)
    (B : Finset V) (v : V) (hv : v ∉ B) :
    inside G (insert v B) = inside G B + degreeInto G B v := by
  have he := selection_energy G hG B {v} ∅ 0
  have hh : selection B {v} ∅ 0 = indicator (insert v B) := by
    ext w
    by_cases h : w = v
    · subst w; simp [selection, indicator, hv]
    · simp [selection, indicator, h]
  rw [hh, ← inside, inside_independent G hG {v} (singleton_independent G hG v)] at he
  simpa [cross] using he

omit [Fintype V] in
private theorem degree_common (G : Finset (V × V)) (B : Finset V) (u v : V)
    (hu : (B.card : ℝ) / 2 < degreeInto G B u)
    (hv : (B.card : ℝ) / 2 < degreeInto G B v) :
    ∃ z ∈ B, Adj G u z ∧ Adj G v z := by
  let S := B.filter (fun z => Adj G u z)
  let T := B.filter (fun z => Adj G v z)
  have hs : S ∪ T ⊆ B := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : ((S ∪ T).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hs
  have hh : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  rw [degree_card] at hu hv
  have hp : 0 < ((S ∩ T).card : ℝ) := by
    change (B.card : ℝ) / 2 < (S.card : ℝ) at hu
    change (B.card : ℝ) / 2 < (T.card : ℝ) at hv
    linarith
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by exact_mod_cast hp)
  have hzS := Finset.mem_filter.mp (Finset.mem_inter.mp hz).1
  exact ⟨z, hzS.1, hzS.2, (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2⟩

noncomputable def highDegree (G : Finset (V × V)) (B : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ B ∧ (B.card : ℝ) / 2 < degreeInto G B v)

theorem high_independent (G : Finset (V × V)) (htri : TriangleFree G) (B : Finset V) :
    Independent G (highDegree G B) := by
  intro u hu v hv he
  obtain ⟨z, _, huz, hvz⟩ := degree_common G B u v
    (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hv).2.2
  exact htri u v z he huz hvz

theorem choose_low_set (G : Finset (V × V)) (htri : TriangleFree G) (A B : Finset V)
    (hmax : ∀ T, Independent G T → T.card ≤ A.card)
    (ha : (A.card : ℝ) ≤ (N : ℝ) / 2) (hb : (B.card : ℝ) ≤ (N : ℝ) / 2) :
    ∃ D : Finset V, Disjoint B D ∧
      (D.card : ℝ) = (N : ℝ) - A.card - B.card ∧
      ∀ v ∈ D, degreeInto G B v ≤ (B.card : ℝ) / 2 := by
  let C := highDegree G B
  let R := Finset.univ \ (B ∪ C)
  have hC := hmax C (high_independent G htri B)
  have hR : R.card + (B ∪ C).card = N := by
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hU := Finset.card_union_le B C
  obtain ⟨D, hD, hd⟩ := Finset.exists_subset_card_eq (s := R) (n := N - A.card - B.card) (by omega)
  have hab : A.card + B.card ≤ N := by
    have ht : (A.card : ℝ) + B.card ≤ N := by linarith
    exact_mod_cast ht
  have hc : D.card + A.card + B.card = N := by omega
  have hc' : (D.card : ℝ) + A.card + B.card = N := by exact_mod_cast hc
  refine ⟨D, Finset.disjoint_left.mpr ?_, by linarith, ?_⟩
  · intro v hv hvD
    exact (Finset.mem_sdiff.mp (hD hvD)).2 (Finset.mem_union_left _ hv)
  · intro v hv
    have hn := (Finset.mem_sdiff.mp (hD hv)).2
    exact le_of_not_gt (fun h => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hv => hn (Finset.mem_union_left _ hv), h⟩)))

def near (G : Finset (V × V)) (D : Finset V) (v : V) : Finset V :=
  D.filter (fun w => Adj G v w)

omit [Fintype V] in
private theorem near_independent (G : Finset (V × V)) (htri : TriangleFree G) (D : Finset V) (v : V) :
    Independent G (near G D v) := by
  intro a ha b hb hab
  exact htri v a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab

omit [Fintype V] in
private theorem cross_at_most (G : Finset (V × V)) (S T : Finset V) (k : ℝ)
    (h : ∀ v ∈ T, degreeInto G S v ≤ k) : cross G S T ≤ (T.card : ℝ) * k := by
  calc
    _ ≤ ∑ _v ∈ T, k := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [LinearOrder V] [Fintype V] in
private theorem disjoint_left_subset {B D E : Finset V} (hd : Disjoint B D) (he : E ⊆ D) :
    Disjoint B E := Finset.disjoint_left.mpr fun _ hv hw => Finset.disjoint_left.mp hd hv (he hw)

theorem large_neighborhood (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (B D : Finset V) (hBD : Disjoint B D)
    (a : ℝ) (ha : (3 : ℝ) * N / 8 ≤ a) (hab : a ≤ B.card)
    (hm : 0 < (N : ℝ) / 2 - B.card)
    (hcost : inside G B ≤ ((N : ℝ) / 2 - a) * ((B.card : ℝ) - a))
    (hlow : ∀ v ∈ D, degreeInto G B v ≤ (B.card : ℝ) / 2)
    (v : V) (hv : (N : ℝ) / 2 - B.card ≤ degreeInto G D v) :
    ∃ x, FractionalHalf x ∧ energy G x ≤ a * ((N : ℝ) / 2 - a) / 2 := by
  let F := near G D v
  let m := (N : ℝ) / 2 - B.card
  let t := m / (F.card : ℝ)
  have hcap : m ≤ (F.card : ℝ) := by
    rw [degree_card] at hv
    exact hv
  have hp := hm.trans_le hcap
  have h0 : 0 ≤ t := div_nonneg hm.le hp.le
  have h1 : t ≤ 1 := (div_le_one hp).mpr hcap
  have ht : t * (F.card : ℝ) = m := div_mul_cancel₀ _ hp.ne'
  have hF : F ⊆ D := Finset.filter_subset _ _
  refine ⟨selection B ∅ F t, selection_feasible B ∅ F t h0 h1 (by simp)
    (disjoint_left_subset hBD hF) (by simp) (by rw [ht]; simp [m]), ?_⟩
  rw [selection_energy G hG, inside_independent G hG F (near_independent G htri D v)]
  simp only [inside_empty, cross_empty_right, cross_empty_left, mul_zero, add_zero]
  have hcut := mul_le_mul_of_nonneg_left (cross_at_most G B F ((B.card : ℝ) / 2)
    (fun z hz => hlow z (hF hz))) h0
  have hcut' : t * cross G B F ≤ m * ((B.card : ℝ) / 2) := by
    rw [← mul_assoc, ht] at hcut
    exact hcut
  have hgap : 0 ≤ ((B.card : ℝ) - a) * ((8 * a - 3 * (N : ℝ)) / 4 + ((B.card : ℝ) - a) / 2) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  dsimp [m] at hcut'
  nlinarith only [hcost, hcut', hgap]


theorem near_count (G : Finset (V × V)) (B D : Finset V) :
    (∑ v ∈ B, ((near G D v).card : ℝ)) = cross G B D := by
  simp_rw [near, ← degree_card]
  exact cross_symm G D B

omit [Fintype V] in
theorem near_second_count (G : Finset (V × V)) (B D : Finset V) :
    (∑ v ∈ B, cross G B (near G D v)) = ∑ w ∈ D, (degreeInto G B w)^2 := by
  unfold cross near
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have h (v : V) : (if Adj G v w then degreeInto G B w else 0) =
      edgeIndicator G w v * degreeInto G B w := by
    by_cases ha : Adj G v w <;> simp [edgeIndicator, adj_symm G w v, ha]
  simp_rw [h, ← Finset.sum_mul]
  rw [← degreeInto, pow_two]

omit [Fintype V] in
theorem upper_second_moment (G : Finset (V × V)) (B D : Finset V)
    (c : ℝ) (hlow : ∀ w ∈ D, c ≤ degreeInto G B w)
    (hhigh : ∀ w ∈ D, degreeInto G B w ≤ (B.card : ℝ) / 2) :
    (∑ w ∈ D, (degreeInto G B w)^2) ≤
      (c + (B.card : ℝ) / 2) * cross G B D - (D.card : ℝ) * (c * ((B.card : ℝ) / 2)) := by
  have h (w : V) (hw : w ∈ D) :
      (degreeInto G B w)^2 ≤ (c + (B.card : ℝ) / 2) * degreeInto G B w -
        c * ((B.card : ℝ) / 2) := by
    have hp := mul_nonneg (sub_nonneg.mpr (hlow w hw)) (sub_nonneg.mpr (hhigh w hw))
    nlinarith only [hp]
  calc
    _ ≤ ∑ w ∈ D, ((c + (B.card : ℝ) / 2) * degreeInto G B w -
      c * ((B.card : ℝ) / 2)) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; rfl

omit [LinearOrder V] [Fintype V] in
theorem lower_second_moment (B : Finset V) (k : V → ℝ) (q : ℝ)
    (hq : ∑ v ∈ B, k v = (B.card : ℝ) * q) :
    (B.card : ℝ) * q^2 ≤ ∑ v ∈ B, (k v)^2 := by
  have h : 0 ≤ ∑ v ∈ B, (k v - q)^2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  have hr (v : V) : (k v - q)^2 = (k v)^2 - (2 * q) * k v + q^2 := by ring
  simp_rw [hr] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq, Finset.sum_const, nsmul_eq_mul] at h
  nlinarith only [h]

/-- Completion for the pivot in the averaging branch. The crude ordered-pair cap suffices on F. -/
theorem pivot_completion (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (B D : Finset V) (hBD : Disjoint B D) (a : ℝ)
    (hc : a < (N : ℝ) / 2) (hd : (D.card : ℝ) = (N : ℝ) - a - B.card)
    (hcost : inside G B ≤ ((N : ℝ) / 2 - a) * ((B.card : ℝ) - a))
    (hhigh : ∀ v ∈ D, degreeInto G B v ≤ (B.card : ℝ) / 2)
    (v : V) (hsmall : degreeInto G D v ≤ (N : ℝ) / 2 - B.card) :
    ∃ x, FractionalHalf x ∧
      energy G x ≤ ((N : ℝ) / 2 - a) * ((B.card : ℝ) - a) +
        (N : ℝ) * ((N : ℝ) / 2 - B.card) / 4 + cross G B (near G D v) -
        ((B.card : ℝ) / 2) * (near G D v).card - ((near G D v).card : ℝ)^2 / 2 := by
  let E := near G D v
  let F := D \ E
  let e : ℝ := E.card
  let b : ℝ := B.card
  let m := (N : ℝ) / 2 - b
  let r := m - e
  let t := r / (F.card : ℝ)
  have hE : E ⊆ D := Finset.filter_subset _ _
  have hF : F ⊆ D := Finset.sdiff_subset
  have hpart : (F.card : ℝ) + e = (D.card : ℝ) := by
    dsimp [F, e]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hE
  have hEF : Disjoint E F := Finset.disjoint_left.mpr
    fun _ hv hw => (Finset.mem_sdiff.mp hw).2 hv
  have hr : 0 ≤ r := by
    rw [degree_card] at hsmall
    exact sub_nonneg.mpr hsmall
  have hFpos : 0 < (F.card : ℝ) := by dsimp [r, m, b] at hr; linarith
  have ht0 : 0 ≤ t := div_nonneg hr hFpos.le
  have ht1 : t ≤ 1 := (div_le_one hFpos).mpr (by dsimp [r, m, b]; linarith)
  have ht : t * (F.card : ℝ) = r := div_mul_cancel₀ _ hFpos.ne'
  refine ⟨selection B E F t, selection_feasible B E F t ht0 ht1
    (disjoint_left_subset hBD hE) (disjoint_left_subset hBD hF) hEF (by rw [ht]; dsimp [r, m, e, b]; ring), ?_⟩
  rw [selection_energy G hG, inside_independent G hG E (near_independent G htri D v), add_zero]
  have h1 : t * cross G B F ≤ r * (b / 2) := by
    have hh := mul_le_mul_of_nonneg_left
      (cross_at_most G B F (b / 2) (fun w hw => hhigh w (hF hw))) ht0
    rwa [← mul_assoc, ht] at hh
  have h2 : t * cross G E F ≤ r * e := by
    have hh := mul_le_mul_of_nonneg_left
      (cross_at_most G E F e (fun w _ => (degree_bounds G E w).2)) ht0
    rwa [← mul_assoc, ht] at hh
  have h3 : t^2 * inside G F ≤ r^2 / 2 := by
    have hh := mul_le_mul_of_nonneg_left (inside_bound G hG F) (sq_nonneg t)
    rw [← mul_pow, ht] at hh
    linarith only [hh]
  change _ ≤ ((N : ℝ) / 2 - a) * (b - a) +
    (N : ℝ) * m / 4 + cross G B E - (b / 2) * e - e^2 / 2
  dsimp [r, m, b] at h1 h2 h3 ⊢
  nlinarith only [h1, h2, h3, hcost]

/-- Exact gap identity used after the two moment bounds. -/
theorem average_gap_identity (n a b q : ℝ) :
    let c := n / 2 - a
    let m := n / 2 - b
    let d := n - a - b
    let h := b - a
    let y := m - q
    let U := c*h + n*m/4 + c*q - q^2/2 - d*c/2
    a*c/2 - U = h*(3*a-n)/2 + h^2/2 + h*y + y^2/2 := by
  dsimp
  ring

/-- There is a feasible pivot whose energy is at most the uniform average bound. -/
theorem averaging_branch (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (B D : Finset V) (hBD : Disjoint B D) (a : ℝ) (ha : (3 : ℝ) * N / 8 ≤ a)
    (hc : a < (N : ℝ) / 2) (hab : a ≤ B.card) (hb : 0 < (B.card : ℝ))
    (hd : (D.card : ℝ) = (N : ℝ) - a - B.card)
    (hcost : inside G B ≤ ((N : ℝ) / 2 - a) * ((B.card : ℝ) - a))
    (hlow : ∀ v ∈ D, (N : ℝ) / 2 - a ≤ degreeInto G B v)
    (hhigh : ∀ v ∈ D, degreeInto G B v ≤ (B.card : ℝ) / 2)
    (hsmall : ∀ v ∈ B, degreeInto G D v ≤ (N : ℝ) / 2 - B.card) :
    ∃ x, FractionalHalf x ∧ energy G x ≤ a * ((N : ℝ) / 2 - a) / 2 := by
  let n : ℝ := N
  let b : ℝ := B.card
  let c := n / 2 - a
  let m := n / 2 - b
  let q := cross G B D / b
  let k := fun v => ((near G D v).card : ℝ)
  let f := fun v => c * (b - a) + n * m / 4 + cross G B (near G D v) -
    (b / 2) * k v - (k v)^2 / 2
  have hq : b * q = cross G B D := by rw [mul_comm]; exact div_mul_cancel₀ _ hb.ne'
  have hk : ∑ v ∈ B, k v = b * q := (near_count G B D).trans hq.symm
  have hqm : q ≤ m := by
    have hs : ∑ v ∈ B, k v ≤ b * m := by
      calc
        _ ≤ ∑ _v ∈ B, m := Finset.sum_le_sum fun v hv => by
          have hh := hsmall v hv
          rw [degree_card] at hh
          exact hh
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hk] at hs
    exact le_of_mul_le_mul_left hs hb
  have hl := lower_second_moment B k q hk
  have hu := upper_second_moment G B D c hlow hhigh
  change _ ≤ (c + b / 2) * cross G B D - (D.card : ℝ) * (c * (b / 2)) at hu
  rw [← near_second_count, ← hq, hd] at hu
  let U := c * (b - a) + n * m / 4 + c * q - q^2 / 2 - (n - a - b) * c / 2
  have hf : (∑ v ∈ B, f v) ≤ b * U := by
    dsimp [f, U]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hk, ← Finset.sum_div]
    dsimp [n, b] at hl hu ⊢
    nlinarith only [hl, hu]
  have hgap : U ≤ a * c / 2 := by
    have hn : 0 ≤ n := by dsimp [n]; positivity
    have ha' : 0 ≤ 3 * a - n := by dsimp [n] at *; linarith
    have hh' : 0 ≤ b - a := sub_nonneg.mpr hab
    have hy' : 0 ≤ m - q := sub_nonneg.mpr hqm
    have hm1 := mul_nonneg hh' ha'
    have hm2 := mul_nonneg hh' hy'
    have hid : a * c / 2 - U = (b - a) * (3 * a - n) / 2 +
        (b - a)^2 / 2 + (b - a) * (m - q) + (m - q)^2 / 2 :=
      average_gap_identity n a b q
    linarith only [hid, hm1, hm2, sq_nonneg (b - a), sq_nonneg (m - q)]
  have hmean := hf.trans (mul_le_mul_of_nonneg_left hgap hb.le)
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hb)
  have hex : ∃ v ∈ B, f v ≤ a * c / 2 := by
    by_contra! hn
    have h := Finset.sum_lt_sum_of_nonempty hB hn
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact (not_lt_of_ge hmean) h
  obtain ⟨v, hv, hfv⟩ := hex
  obtain ⟨x, hx, hxe⟩ := pivot_completion G hG htri B D hBD a hc hd hcost hhigh v (hsmall _ hv)
  exact ⟨x, hx, hxe.trans hfv⟩


/-- Below half order, a maximum independent set gives Razborov's stronger bound. -/
theorem below_half (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hN : 0 < N) (A : Finset V) (hA : Independent G A)
    (hmax : ∀ T, Independent G T → T.card ≤ A.card)
    (ha : (3 : ℝ) * N / 8 ≤ A.card) (haHalf : (A.card : ℝ) < (N : ℝ) / 2) :
    ∃ x, FractionalHalf x ∧ energy G x ≤ (A.card : ℝ) * ((N : ℝ) / 2 - A.card) / 2 := by
  classical
  let a : ℝ := A.card
  let c := (N : ℝ) / 2 - a
  have hc : 0 ≤ c := sub_nonneg.mpr haHalf.le
  obtain ⟨B, ⟨hAB, hB, hBcost⟩, hBmax⟩ := maximum_admissible G hG A hA haHalf.le
  let b : ℝ := B.card
  let m := (N : ℝ) / 2 - b
  have hba : a ≤ b := by dsimp [a, b]; exact_mod_cast Finset.card_le_card hAB
  have hbcost : inside G B ≤ c * (b-a) := hBcost
  have hgap : c^2 ≤ a*c/2 := by
    have hprod := mul_nonneg hc (show 0 ≤ a/2-c by dsimp [c, a]; linarith)
    nlinarith only [hprod]
  by_cases hm : m = 0
  · have hbhalf : b = (N : ℝ) / 2 := by dsimp [m] at hm; linarith
    refine ⟨selection B ∅ ∅ 0, selection_feasible B ∅ ∅ 0 le_rfl (by norm_num)
      (by simp) (by simp) (by simp) (by simpa using hbhalf), ?_⟩
    rw [selection_energy G hG]
    simp
    rw [hbhalf] at hbcost
    have hh : inside G B ≤ c^2 := by simpa [c, pow_two] using hbcost
    exact hh.trans hgap
  have hmpos : 0 < m := lt_of_le_of_ne (sub_nonneg.mpr hB) (Ne.symm hm)
  by_cases cheap : ∃ v ∉ B, degreeInto G B v ≤ c
  · obtain ⟨v, hv, hcheap⟩ := cheap
    have hcard : ((insert v B).card : ℝ) = b + 1 := by simp [Finset.card_insert_of_notMem hv, b]
    have hlt : (N : ℝ) / 2 < b + 1 := by
      by_contra! hk
      have hnew : Admissible G A (insert v B) := by
        refine ⟨hAB.trans (Finset.subset_insert _ _), ?_, ?_⟩
        · rw [hcard]; exact hk
        · rw [inside_insert G hG B v hv, hcard]
          change inside G B + degreeInto G B v ≤ c * (b + 1 - a)
          nlinarith only [hbcost, hcheap]
      have hno := hBmax _ hnew
      rw [Finset.card_insert_of_notMem hv] at hno
      omega
    have hmle : m ≤ 1 := by dsimp [m]; linarith
    have hd : Disjoint B ({v} : Finset V) := by simpa using hv
    refine ⟨selection B ∅ {v} m, selection_feasible B ∅ {v} m hmpos.le hmle
      (by simp) hd (by simp) (by simp [m, b]), ?_⟩
    rw [selection_energy G hG, inside_independent G hG {v} (singleton_independent G hG v)]
    simp only [inside_empty, cross_empty_right, cross_empty_left, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left hcheap hmpos.le
    have heq : cross G B {v} = degreeInto G B v := by simp [cross]
    rw [heq]
    apply le_trans _ hgap
    have hsum : b - a + m = c := by dsimp [m, c]; ring
    have hsum' := congrArg (fun r : ℝ => c*r) hsum
    nlinarith only [hbcost, hmul, hsum']
  · obtain ⟨D, hBD, hcard, hhigh⟩ := choose_low_set G htri A B hmax haHalf.le hB
    have hlow (v : V) (hv : v ∈ D) : c ≤ degreeInto G B v :=
      le_of_not_ge fun hn => cheap ⟨v, fun hb => Finset.disjoint_left.mp hBD hb hv, hn⟩
    by_cases big : ∃ v ∈ B, m ≤ degreeInto G D v
    · obtain ⟨v, _, hv⟩ := big
      exact large_neighborhood G hG htri B D hBD a ha hba hmpos hbcost hhigh v hv
    · have hbp : 0 < b := by
        have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
        change a ≤ b at hba
        change (3 : ℝ) * N / 8 ≤ a at ha
        linarith
      exact averaging_branch G hG htri B D hBD a ha haHalf hba hbp hcard hbcost hlow hhigh
        (fun v hv => le_of_not_ge fun hn => big ⟨v, hv, hn⟩)

/-- A triangle-free graph with an independent set of size at least two fifths has a fractional sparse half. -/
theorem independence_barrier_fractional (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hN : 0 < N) (A : Finset V) (hA : Independent G A)
    (hsize : 2 * N ≤ 5 * A.card) :
    ∃ x, FractionalHalf x ∧ energy G x ≤ (N : ℝ)^2 / 50 := by
  obtain ⟨S, hS, hmax⟩ := maximum_independent G
  let a : ℝ := S.card
  have hsize' : (2 : ℝ) * N ≤ 5 * (A.card : ℝ) := by exact_mod_cast hsize
  have hAS : (A.card : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hmax A hA
  have ha : (2 : ℝ) * N / 5 ≤ a := by linarith
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  by_cases hhalf : (N : ℝ) / 2 ≤ a
  · let t := ((N : ℝ) / 2) / a
    have ha0 : 0 < a := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by positivity) ha0.le
    have ht1 : t ≤ 1 := (div_le_one ha0).mpr hhalf
    have ht : t * a = (N : ℝ) / 2 := div_mul_cancel₀ _ ha0.ne'
    refine ⟨selection ∅ ∅ S t, selection_feasible ∅ ∅ S t ht0 ht1
      (by simp) (by simp) (by simp) (by simpa [a] using ht), ?_⟩
    rw [selection_energy G hG, inside_independent G hG S hS]
    simp
    positivity
  · obtain ⟨x, hx, hcost⟩ := below_half G hG htri hN S hS hmax (by linarith) (lt_of_not_ge hhalf)
    have hprod := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a - (N : ℝ) / 10 by linarith)
    change energy G x ≤ a * ((N : ℝ) / 2 - a) / 2 at hcost
    exact ⟨x, hx, by nlinarith only [hprod, hcost]⟩

/-- The integral floor-half conclusion applies without a parity hypothesis. -/
theorem independence_barrier (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hN : 0 < N) (A : Finset V) (hA : Independent G A)
    (hsize : 2 * N ≤ 5 * A.card) :
    ∃ S : Finset V, S.card = N / 2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2 / 50 := by
  obtain ⟨x, hx, hc⟩ := independence_barrier_fractional G hG htri hN A hA hsize
  exact round_fractional_half G hG hN x hx hc

def Counterexample (G : Finset (V × V)) : Prop :=
  ¬ ∃ S : Finset V, S.card = N / 2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2 / 50

/-- Every independent set in a counterexample has size strictly below two fifths of the order. -/
theorem independent_lt_of_counterexample (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hN : 0 < N) (hbad : Counterexample G)
    (A : Finset V) (hA : Independent G A) : 5 * A.card < 2 * N :=
  lt_of_not_ge (fun hsize => hbad (independence_barrier G hG htri hN A hA hsize))

end Erdos128Research.Clebsch.IndependenceBarrier
