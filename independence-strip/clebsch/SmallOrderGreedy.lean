import clebsch.FourCycleBarrier

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.SmallOrderGreedy

variable {V : Type*} [LinearOrder V] [Fintype V]

local notation "N" => Fintype.card V

def budget (n k c : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ((n-1-k-j-2)*budget n k c j+c+k*j)/(n-1-k-j)

omit [Fintype V] in
theorem inside_card (G : Finset (V × V)) (S : Finset V) :
    inside G S = ((inducedEdges G S).card : ℝ) := by
  unfold inside energy inducedEdges
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [indicator,h₁,h₂]

private theorem insert_energy (G : Finset (V × V)) (hG : Ordered G)
    (S : Finset V) (v : V) (hv : v ∉ S) :
    inside G (insert v S) = inside G S + degreeInto G S v := by
  have hsingle : Independent G {v} := by
    intro a ha b hb h
    simp only [Finset.mem_singleton] at ha hb
    exact adj_ne hG h (ha.trans hb.symm)
  have hsel : selection S {v} ∅ 0 = indicator (insert v S) := by
    ext w
    by_cases h : w=v
    · subst w; simp [selection,indicator,hv]
    · simp [selection,indicator,h]
  have h := selection_energy G hG S {v} ∅ 0
  rw [hsel,← inside,inside_independent G hG {v} hsingle] at h
  simpa [cross] using h

private theorem self_degree_sum (G : Finset (V × V)) (hG : Ordered G) (S : Finset V) :
    (∑ u ∈ S, degreeInto G S u) = 2*inside G S := by
  have sum_members (f : V → ℝ) : (∑ v, if v ∈ S then f v else 0) = ∑ v ∈ S, f v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  have h : bilinear G (indicator S) (indicator S) =
      ∑ u ∈ S, degreeInto G S u := by
    unfold bilinear degreeInto
    rw [← sum_members]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ S
    · rw [ite_eq_left hu,← sum_members]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ S <;> simp [indicator,hu,hw]
    · simp [indicator,hu]
  rw [← h,twice_energy G hG]
  rfl

/-- Sum degrees on the selected set; the center is excluded from the
vertices available for extension. -/
private theorem degree_partition (G : Finset (V × V)) (hG : Ordered G)
    (S : Finset V) (v : V) (hv : v ∉ S) :
    (∑ u ∈ S, degree G u) =
      2*inside G S+degreeInto G S v+cross G S (Finset.univ \ insert v S) := by
  let R := (Finset.univ : Finset V) \ insert v S
  have hd : Disjoint (insert v S) R :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
  have hc : insert v S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hs (u : V) : degree G u = degreeInto G S u+edgeIndicator G u v+degreeInto G R u := by
    rw [degree_as_sum,← hc,Finset.sum_union hd,Finset.sum_insert hv]
    unfold degreeInto
    ring
  simp_rw [hs,Finset.sum_add_distrib]
  rw [self_degree_sum G hG S]
  have hvsum : (∑ u ∈ S,edgeIndicator G u v) = degreeInto G S v := by
    unfold degreeInto
    apply Finset.sum_congr rfl
    intro u _
    simp only [edgeIndicator,adj_symm G u v]
  rw [hvsum]
  change _ + cross G R S = _ + cross G S R
  rw [cross_symm G R S]

private theorem center_degree (G : Finset (V × V)) (v : V) (S : Finset V)
    (hs : neighbors G v ⊆ S) :
    degreeInto G S v = ((neighbors G v).card : ℝ) := by
  rw [degree_card]
  have h : S.filter (Adj G v) = neighbors G v := by
    ext u
    simp only [Finset.mem_filter,mem_neighbors]
    exact ⟨fun hu => hu.2,fun hu => ⟨hs ((mem_neighbors G v u).2 hu),hu⟩⟩
  rw [h]

omit [Fintype V] in
private theorem choose_neighbor_extension (G : Finset (V × V)) (S R : Finset V)
    (hr : 0 < R.card) :
    ∃ u ∈ R, (R.card : ℝ)*degreeInto G S u ≤ cross G S R := by
  have hr0 : 0 < (R.card : ℝ) := by exact_mod_cast hr
  let a := cross G S R/(R.card : ℝ)
  have ha : a*(R.card : ℝ) = cross G S R := div_mul_cancel₀ _ hr0.ne'
  have hs : (∑ u ∈ R, degreeInto G S u) ≤ ∑ _u ∈ R, a := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm,ha]
    rfl
  obtain ⟨u,hu,hval⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.mp hr) hs
  refine ⟨u,hu,?_⟩
  have h := mul_le_mul_of_nonneg_left hval hr0.le
  linarith only [h,ha]

/-- The greedy recurrence, conditional only on the degree sum of the
independent seed and a global maximum-degree bound. -/
theorem extend_seed (G : Finset (V × V)) (hG : Ordered G)
    (v : V) (k c : ℕ) (hk : (neighbors G v).card = k)
    (hm : ∀ u, (neighbors G u).card ≤ k)
    (hi : Independent G (neighbors G v))
    (hc : (∑ u ∈ neighbors G v, degree G u) ≤ (k : ℝ)+c)
    (j : ℕ) (hj : k+j ≤ N/2) :
    ∃ S : Finset V, neighbors G v ⊆ S ∧ v ∉ S ∧ S.card = k+j ∧
      (inducedEdges G S).card ≤ budget N k c j := by
  have hvA : v ∉ neighbors G v := fun h => adj_ne hG ((mem_neighbors G v v).mp h) rfl
  induction j with
  | zero =>
    have he := inside_independent G hG _ hi
    rw [inside_card] at he
    exact ⟨_,le_rfl,hvA,by simpa using hk,by simpa [budget] using (by exact_mod_cast he.le :
      (inducedEdges G (neighbors G v)).card ≤ 0)⟩
  | succ j ih =>
    obtain ⟨S,hAS,hvS,hSc,he⟩ := ih (by omega)
    let R := (Finset.univ : Finset V) \ insert v S
    let r := N-1-k-j
    have hr : R.card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
        Finset.card_insert_of_notMem hvS,hSc]
      dsimp [r]
      omega
    have hr0 : 0 < r := by dsimp [r]; omega
    obtain ⟨u,hu,hmin⟩ := choose_neighbor_extension G S R (by rw [hr]; exact hr0)
    have huS : u ∉ S := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem h)
    have huv : u ≠ v := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ Finset.mem_insert_self _ _)
    have hdegs : (∑ w ∈ S, degree G w) ≤ (k : ℝ)+c+k*j := by
      have ht : (S \ neighbors G v).card = j := by
        rw [Finset.card_sdiff_of_subset hAS,hSc,hk]
        omega
      have h := Finset.sum_le_sum (s := S \ neighbors G v)
        (fun w _ => (by unfold degree; exact_mod_cast hm w : degree G w ≤ (k : ℝ)))
      rw [Finset.sum_const,nsmul_eq_mul,ht] at h
      have hs := Finset.sum_sdiff (f := degree G) hAS
      linarith only [h,hc,hs]
    have hp := degree_partition G hG S v hvS
    rw [center_degree G v S hAS,hk,inside_card] at hp
    change _ = _ + cross G S R at hp
    rw [hr] at hmin
    let e := (inducedEdges G S).card
    let f := (inducedEdges G (insert u S)).card
    have hi' := insert_energy G hG S u huS
    rw [inside_card,inside_card] at hi'
    change (f : ℝ) = (e : ℝ)+degreeInto G S u at hi'
    have hrr : (r : ℝ)-2 ≤ ((r-2 : ℕ) : ℝ) := by
      by_cases hr2 : 2 ≤ r
      · rw [Nat.cast_sub hr2]; norm_num
      · have hr1 : r=1 := by omega
        simp [hr1]
    have hmul := mul_le_mul_of_nonneg_right hrr (show 0 ≤ (e : ℝ) by positivity)
    have hiMul := congrArg (fun a : ℝ => (r:ℝ)*a) hi'
    have hbound : r*f ≤ (r-2)*e+c+k*j := by
      have hreal : (r:ℝ)*(f:ℝ) ≤ ((r-2:ℕ):ℝ)*(e:ℝ)+c+k*j := by
        change _ = 2*(e:ℝ)+k+cross G S R at hp
        nlinarith only [hmul,hiMul,hmin,hdegs,hp]
      exact_mod_cast hreal
    have hmono : (r-2)*e+c+k*j ≤ (r-2)*budget N k c j+c+k*j := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _) _
    refine ⟨insert u S,hAS.trans (Finset.subset_insert _ _),by simp [hvS,Ne.symm huv],?_,?_⟩
    · rw [Finset.card_insert_of_notMem huS,hSc]; omega
    · change f ≤ ((r-2)*budget N k c j+c+k*j)/r
      exact (Nat.le_div_iff_mul_le hr0).2 (by simpa [Nat.mul_comm] using hbound.trans hmono)

/-- The seed degree-sum bound from the absence of four-cycles. -/
theorem no_four_seed_bound (G : Finset (V × V)) (hG : Ordered G) (htri : TriangleFree G)
    (hfour : FourCycleBarrier.NoFour G) (v : V)
    (k : ℕ) (hk : (neighbors G v).card = k) (hm : ∀ u, (neighbors G u).card ≤ k) :
    (∑ u ∈ neighbors G v, degree G u) ≤ (k : ℝ)+(min (k*(k-1)) (N-1-k) : ℕ) := by
  let S := neighbors G v
  let R := (Finset.univ : Finset V) \ insert v S
  have hv : v ∉ S := fun h => adj_ne hG ((mem_neighbors G v v).mp h) rfl
  have hr : R.card = N-1-k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Finset.card_insert_of_notMem hv,hk]
    omega
  have hlow : cross G S R ≤ (R.card : ℝ) := by
    unfold cross
    calc
      _ ≤ ∑ _u ∈ R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        have hvu : v ≠ u := fun he => (Finset.mem_sdiff.mp hu).2 (he ▸ Finset.mem_insert_self _ _)
        rw [degree_card]
        have he : S.filter (Adj G u) = common G v u := by
          ext a
          simp [S,neighbors,common]
        rw [he]
        exact_mod_cast hfour v u hvu
      _ = _ := by simp
  have hp := degree_partition G hG S v hv
  rw [inside_independent G hG S (neighbors_independent G htri v),
    center_degree G v S (le_rfl),hk] at hp
  change _ = 2*0+k+cross G S R at hp
  rw [hr] at hlow
  have hm' : (∑ u ∈ S, degree G u) ≤ (k : ℝ)*k := by
    calc
      _ ≤ ∑ _u ∈ S, (k : ℝ) := Finset.sum_le_sum fun u _ => by unfold degree; exact_mod_cast hm u
      _ = _ := by simp [S,hk,nsmul_eq_mul]
  rw [Nat.cast_min]
  rw [add_min]
  apply le_min
  · by_cases hk0 : k=0
    · simpa [hk0] using hm'
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      nlinarith only [hm']
  · linarith only [hp,hlow]

end Erdos128Research.Clebsch.SmallOrderGreedy
