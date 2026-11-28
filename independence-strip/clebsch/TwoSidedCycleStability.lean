import clebsch.EqualityCoreRepair
import clebsch.PetersenHost

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.EqualityCoreRepair
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.PetersenHost (discrepancies discrepancies_ordered)
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)

namespace Erdos128Research.Clebsch.TwoSidedCycleStability

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

private theorem share_class (i j : Fin 5) :
    ¬cycleAdj i j → ∃ k, cycleAdj i k ∧ cycleAdj j k := by
  revert i j
  decide +kernel

/-- In a triangle-free graph, each incompatible edge forces one missing
host edge per member of an allowed common-neighbor class. The maximum
incompatible degree bounds how often either endpoint can make a claim. -/
theorem cycle_clash_count (G : Finset (V × V)) (hG : Ordered G)
    (htriangle : TriangleFree G) (label : V → Fin 5) (k d : ℕ)
    (hmin : ∀ i, k ≤ (fiber label i).card)
    (hdegree : ∀ v, (incident (G \ cycleHost label) v).card ≤ d) :
    k * (G \ cycleHost label).card ≤ (2*d) * (cycleHost label \ G).card := by
  classical
  let H := cycleHost label
  let R (a b : V × V) : Prop := ∃ x, x ∈ ends a ∧ x ∈ ends b
  let : DecidableRel R := fun _ _ => Classical.propDecidable _
  apply double_count_charge (G \ H) (H \ G) R k (2*d)
  · intro a ha
    have haG := (Finset.mem_sdiff.mp ha).1
    have haH := (Finset.mem_sdiff.mp ha).2
    have horder : orderedEdge a.1 a.2 = a := (ordered_of_lt (hG a haG)).trans (Prod.eta a)
    have hadj : Adj G a.1 a.2 := by simpa only [Adj,horder] using haG
    have hnot : ¬ cycleAdj (label a.1) (label a.2) := by
      intro h
      have hh := (cycleHost_adj label a.1 a.2).mpr h
      exact haH (by simpa only [Adj,horder] using hh)
    obtain ⟨j,hj1,hj2⟩ := share_class _ _ hnot
    let x (s : V) := if Adj G a.1 s then a.2 else a.1
    have hx (s : V) : x s ∈ ends a := by
      unfold x
      split <;> simp [ends]
    have hout (s : V) (hs : s ∈ fiber label j) : s ∉ ends a := by
      have hl := (mem_fiber label j s).mp hs
      simp only [ends,Finset.mem_insert,Finset.mem_singleton]
      rintro (he|he)
      · exact cycleAdj_ne _ _ hj1 (by simpa only [he] using hl)
      · exact cycleAdj_ne _ _ hj2 (by simpa only [he] using hl)
    refine (hmin j).trans (Finset.card_le_card_of_injOn (fun s => orderedEdge (x s) s) ?_ ?_)
    · intro s hs
      have hl := (mem_fiber label j s).mp hs
      have hm : ¬Adj G (x s) s := by
        unfold x
        split
        · rename_i h
          exact fun h' => htriangle _ _ _ hadj h h'
        · assumption
      have hh : cycleAdj (label (x s)) (label s) := by
        rw [hl]
        unfold x
        split
        · exact hj2
        · exact hj1
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_sdiff.mpr ⟨(cycleHost_adj label _ _).mpr hh,hm⟩,
        x s,hx s,by simp [ordered_ends]⟩
    · intro s hs s' hs' he
      change orderedEdge (x s) s = orderedEdge (x s') s' at he
      have hm : s ∈ ends (orderedEdge (x s') s') := by rw [← he,ordered_ends]; simp
      rw [ordered_ends,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with heq|heq
      · exact (hout s hs (heq ▸ hx s')).elim
      · exact heq
  · intro b hb
    have hsub : (G \ H).filter (fun a => R a b) ⊆
        incident (G \ H) b.1 ∪ incident (G \ H) b.2 := by
      intro a ha
      obtain ⟨hab,x,hx1,hx2⟩ := Finset.mem_filter.mp ha
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hx2
      rcases hx2 with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hab,hx1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab,hx1⟩)
    calc
      _ ≤ (incident (G \ H) b.1 ∪ incident (G \ H) b.2).card := Finset.card_le_card hsub
      _ ≤ (incident (G \ H) b.1).card + (incident (G \ H) b.2).card :=
        Finset.card_union_le _ _
      _ ≤ 2*d := by simpa only [two_mul] using add_le_add (hdegree b.1) (hdegree b.2)

private def exhibits (u v : Fin 5) (i : Template) : Prop :=
  ((u=i.1 ∨ u=i.1+2) ∧ v=splitLabel i) ∨
  ((v=i.1 ∨ v=i.1+2) ∧ u=splitLabel i)

private instance (u v : Fin 5) (i : Template) : Decidable (exhibits u v i) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem two_exhibits (u v : Fin 5) (h : cycleAdj u v) :
    ∃ i j : Template, i≠j ∧ exhibits u v i ∧ exhibits u v j := by
  revert h u v
  decide +kernel

private theorem split_distinct (a : Template) :
    splitLabel a ≠ a.1 ∧ splitLabel a ≠ a.1+2 := by
  revert a
  decide +kernel

/-- Each available host edge occurs as a full/split edge in two distinct
templates, so its mean product is at least one fifth of the least split rate. -/
theorem cycle_host_edge_mean (label : V → Fin 5) (r : ℝ) (hr : 0 ≤ r)
    (hfloor : ∀ i, r ≤ splitRate label i)
    (e : V × V) (he : e ∈ cycleHost label) :
    (r/5)*(Fintype.card Template : ℝ) ≤
      ∑ i : Template, selection label i e.1 * selection label i e.2 := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_exhibits _ _ (Finset.mem_filter.mp he).2.2
  let f (i : Template) := selection label i e.1 * selection label i e.2
  have hs (a : Template) (h : exhibits (label e.1) (label e.2) a) :
      f a = splitRate label a := by
    have hne := split_distinct a
    rcases h with ⟨hA,hB⟩ | ⟨hA,hB⟩ <;>
      simp [f,selection,templateValue,hA,hB,hne.1,hne.2]
  have hp (a : Template) (v : V) : 0 ≤ selection label a v := by
    unfold selection templateValue
    split
    · norm_num
    · split
      · exact hr.trans (hfloor a)
      · norm_num
  have hl : (∑ a ∈ ({i,j} : Finset Template), f a) ≤ ∑ a, f a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => mul_nonneg (hp a e.1) (hp a e.2))
  rw [Finset.sum_pair hij,hs i hi,hs j hj] at hl
  change _ ≤ ∑ a, f a
  norm_num [Fintype.card_prod,Fintype.card_fin]
  linarith only [hl,hfloor i,hfloor j]

/-- An approximately labelled cycle graph has an original-order sparse
floor-half when the missing-edge credit from the ten templates pays for
all incompatible edges. Missing cross edges can be arbitrarily placed. -/
theorem sparse_floor_cycle_of_bounded_clashes (G : Finset (V × V)) (hG : Ordered G)
    (htriangle : TriangleFree G) (hn : 0 < N) (label : V → Fin 5) (k d : ℕ)
    (hk : 0 < k) (hmin : ∀ i, k ≤ (fiber label i).card)
    (hdegree : ∀ v, (incident (G \ cycleHost label) v).card ≤ d)
    (r : ℝ) (hr : 0 ≤ r)
    (hbox : ∀ i, r ≤ splitRate label i ∧ splitRate label i ≤ 1)
    (hbudget : 10*(d : ℝ) ≤ r*k) :
    ∃ S : Finset V, S.card = N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos (i : Fin 5) : 0 < classSize label i :=
    hk'.trans_le (by unfold classSize; exact_mod_cast hmin i)
  apply sparse_floor_of_average_edit G (cycleHost label) hG hn (selection label)
    (fun i => selection_half label i (hpos (splitLabel i)) ⟨hr.trans (hbox i).1,(hbox i).2⟩)
    (r/5) (host_mean_le label hpos)
  · exact fun e he => cycle_host_edge_mean label r hr (fun i => (hbox i).1) e (Finset.mem_sdiff.mp he).1
  · have hcount := cycle_clash_count G hG htriangle label k d hmin hdegree
    have hreal : (k:ℝ)*((G \ cycleHost label).card:ℝ) ≤
        (2*(d:ℝ))*((cycleHost label \ G).card:ℝ) := by exact_mod_cast hcount
    apply le_of_mul_le_mul_left _ hk'
    calc
      _ ≤ (2*(d:ℝ))*((cycleHost label \ G).card:ℝ) := hreal
      _ ≤ ((k:ℝ)*(r/5))*((cycleHost label \ G).card:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hbudget]) (by positivity)
      _ = _ := by ring


/-- A convenient numerical version of the labelled criterion near the
equitable cycle. The real inequalities apply to the exact integer counts. -/
theorem sparse_floor_cycle_of_near_balanced_labels
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (label : V → Fin 5) (b : ℕ) (hb : 100 ≤ b)
    (hn : 5*b ≤ N ∧ N ≤ 5*b+4)
    (hsize : ∀ i, 98*(b : ℝ)/100 ≤ classSize label i ∧
      classSize label i ≤ 103*(b : ℝ)/100)
    (hdegree : ∀ v, 25*((incident (G \ cycleHost label) v).card : ℝ) ≤ b) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N:ℝ)^2/50 := by
  let k := 98*b/100
  let d := b/25
  have hk₀ : 100*k ≤ 98*b := by dsimp [k]; omega
  have hk₁ : 98*b ≤ 100*k+99 := by dsimp [k]; omega
  have hd₀ : 25*d ≤ b := by dsimp [d]; omega
  have hkr₀ : (100:ℝ)*k ≤ 98*(b:ℝ) := by exact_mod_cast hk₀
  have hkr₁ : (98:ℝ)*b ≤ 100*(k:ℝ)+99 := by exact_mod_cast hk₁
  have hdr₀ : (25:ℝ)*d ≤ b := by exact_mod_cast hd₀
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hn₀ : (5:ℝ)*b ≤ N := by exact_mod_cast hn.1
  have hn₁ : (N:ℝ) ≤ 5*(b:ℝ)+4 := by exact_mod_cast hn.2
  refine sparse_floor_cycle_of_bounded_clashes G hG htriangle (by omega) label k d
    (by omega) ?_ ?_ (5/12) (by norm_num) ?_ ?_
  · intro i
    have h : (k:ℝ) ≤ classSize label i := by linarith only [hkr₀,(hsize i).1]
    unfold classSize at h
    exact_mod_cast h
  · intro v
    have h : 25*(incident (G \ cycleHost label) v).card ≤ b := by
      exact_mod_cast hdegree v
    dsimp [d]
    omega
  · intro i
    have hp : 0 < classSize label (splitLabel i) := by
      linarith only [hb',(hsize (splitLabel i)).1]
    unfold splitRate
    constructor
    · apply (le_div_iff₀ hp).2
      linarith only [hb',hn₀,(hsize i.1).2,(hsize (i.1+2)).2,(hsize (splitLabel i)).2]
    · apply (div_le_iff₀ hp).2
      linarith only [hb',hn₁,(hsize i.1).1,(hsize (i.1+2)).1,(hsize (splitLabel i)).1]
  · linarith only [hkr₁,hdr₀,hb']

private theorem independent_covered (L : Finset (Fin 5))
    (h : ∀ i ∈ L, ∀ j ∈ L, ¬cycleAdj i j) :
    ∃ k : Fin 5, ∀ i ∈ L, cycleAdj k i := by
  revert h L
  decide +kernel

private theorem incompatible_types (k : Fin 5) :
    ((Finset.univ : Finset (Fin 5)).filter fun i => ¬cycleAdj k i).card = 3 := by
  revert k
  decide +kernel

omit [Fintype V] in
private theorem edge_injective_on_types (base : V → Fin 5) (i j : Fin 5) (hij : i ≠ j)
    (x y : V × V) (hx₁ : base x.1 = i) (hx₂ : base x.2 = j)
    (hy₁ : base y.1 = i) (hy₂ : base y.2 = j)
    (h : orderedEdge x.1 x.2 = orderedEdge y.1 y.2) : x = y := by
  have ha : x.1 ∈ ends (orderedEdge y.1 y.2) := by rw [← h,ordered_ends]; simp
  have hb : x.2 ∈ ends (orderedEdge y.1 y.2) := by rw [← h,ordered_ends]; simp
  simp only [ordered_ends,Finset.mem_insert,Finset.mem_singleton] at ha hb
  apply Prod.ext
  · exact ha.resolve_right (fun he => hij (hx₁.symm.trans (he ▸ hy₂)))
  · exact hb.resolve_left (fun he => hij (hy₁.symm.trans (he ▸ hx₂)))

private theorem exists_cycle_retyping_of_thresholds
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (base : V → Fin 5) (b : ℕ) (thresh light exc : ℝ)
    (ht : 0 < thresh) (hl : 0 ≤ light) (hexc : 2*light^2 ≤ exc*thresh)
    (hsize : ∀ i, b ≤ (fiber base i).card ∧ (fiber base i).card ≤ b+1)
    (hedit : ((discrepancies G (cycleHost base)).card : ℝ) ≤ light^2) :
    ∃ label : V → Fin 5,
      (∀ i, (b:ℝ)-exc ≤ classSize label i ∧
        classSize label i ≤ (b:ℝ)+1+exc) ∧
      (∀ v, ((incident (G \ cycleHost label) v).card : ℝ) ≤ exc+max thresh (3*light)) := by
  classical
  let H := cycleHost base
  let D := discrepancies G H
  let J := Finset.univ.filter fun v => thresh < ((incident D v).card : ℝ)
  have hD : Ordered D := discrepancies_ordered G H hG (cycleHost_ordered base)
  have hJ : (J.card : ℝ) ≤ exc := by
    have hs : (∑ v : V, ((incident D v).card : ℝ)) = 2*(D.card : ℝ) := by
      exact_mod_cast sum_incident D hD
    have hc : (J.card:ℝ)*(thresh) ≤ 2*(D.card:ℝ) := by
      rw [← hs]
      calc
        _ = ∑ _v ∈ J, thresh := by simp
        _ ≤ ∑ v ∈ J, ((incident D v).card:ℝ) := Finset.sum_le_sum
          (fun v hv => (Finset.mem_filter.mp hv).2.le)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
    apply le_of_mul_le_mul_right _ ht
    change (D.card:ℝ) ≤ light^2 at hedit
    linarith only [hc,hedit,hexc]
  let reach (v : V) (i : Fin 5) := (neighbors G v).filter fun w => w ∉ J ∧ base w = i
  let heavy (v : V) := Finset.univ.filter fun i => light < ((reach v i).card:ℝ)
  have hind (v : V) : ∀ i ∈ heavy v, ∀ j ∈ heavy v, ¬cycleAdj i j := by
    intro i hi j hj ha
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hp : ((reach v i).card : ℝ)*((reach v j).card : ℝ) ≤ (D.card : ℝ) := by
      have hc : ((reach v i) ×ˢ (reach v j)).card ≤ D.card := by
        apply Finset.card_le_card_of_injOn (fun e : V × V => orderedEdge e.1 e.2)
        · intro e he
          have hm := Finset.mem_product.mp he
          have h1 := Finset.mem_filter.mp hm.1
          have h2 := Finset.mem_filter.mp hm.2
          apply Finset.mem_union_right
          apply Finset.mem_sdiff.mpr
          refine ⟨(cycleHost_adj base _ _).mpr (by rw [h1.2.2,h2.2.2]; exact ha),?_⟩
          exact fun hx => htriangle v e.1 e.2
            ((mem_neighbors _ _ _).mp h1.1) ((mem_neighbors _ _ _).mp h2.1) hx
        · intro x hx y hy hh
          have hx' := Finset.mem_product.mp hx
          have hy' := Finset.mem_product.mp hy
          exact edge_injective_on_types base i j (cycleAdj_ne _ _ ha) x y
            (Finset.mem_filter.mp hx'.1).2.2 (Finset.mem_filter.mp hx'.2).2.2
            (Finset.mem_filter.mp hy'.1).2.2 (Finset.mem_filter.mp hy'.2).2.2 hh
      rw [Finset.card_product] at hc
      exact_mod_cast hc
    have hprod : (light)*(light) <
        ((reach v i).card : ℝ)*((reach v j).card : ℝ) :=
      mul_lt_mul'' hi' hj' hl hl
    linarith only [hp,hprod,hedit]
  have hlabel (v : V) := independent_covered (heavy v) (hind v)
  let label (v : V) := if v ∈ J then Classical.choose (hlabel v) else base v
  have hkeep (v : V) (hv : v ∉ J) : label v = base v := ite_eq_right hv
  have hcover (v : V) (hv : v ∈ J) (i : Fin 5) (hi : i ∈ heavy v) :
      cycleAdj (label v) i := by
    unfold label
    rw [ite_eq_left hv]
    exact Classical.choose_spec (hlabel v) i hi
  refine ⟨label,?_ ,?_⟩
  · intro i
    have h1 : fiber base i ⊆ fiber label i ∪ J := by
      intro w hw
      by_cases hwJ : w ∈ J
      · exact Finset.mem_union_right _ hwJ
      · exact Finset.mem_union_left _ ((mem_fiber _ _ _).mpr
          ((hkeep w hwJ).trans ((mem_fiber _ _ _).mp hw)))
    have h2 : fiber label i ⊆ fiber base i ∪ J := by
      intro w hw
      by_cases hwJ : w ∈ J
      · exact Finset.mem_union_right _ hwJ
      · exact Finset.mem_union_left _ ((mem_fiber _ _ _).mpr
          ((hkeep w hwJ).symm.trans ((mem_fiber _ _ _).mp hw)))
    have h₁ : classSize base i ≤ classSize label i+(J.card : ℝ) := by
      unfold classSize
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h₂ : classSize label i ≤ classSize base i+(J.card : ℝ) := by
      unfold classSize
      exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have hlo : (b : ℝ) ≤ classSize base i := by unfold classSize; exact_mod_cast (hsize i).1
    have hhi : classSize base i ≤ (b:ℝ)+1 := by unfold classSize; exact_mod_cast (hsize i).2
    constructor <;> linarith only [hlo,hhi,h₁,h₂,hJ]
  · intro v
    let H' := cycleHost label
    rw [← card_neighbors _ (ordered_sdiff G H' hG)]
    change ((neighbors (G \ H') v).card : ℝ) ≤ exc+max thresh (3*light)
    by_cases hv : v ∈ J
    · let I := (Finset.univ : Finset (Fin 5)).filter fun i => ¬cycleAdj (label v) i
      have hsmall (i : Fin 5) (hi : i ∈ I) :
          ((reach v i).card : ℝ) ≤ light := by
        apply le_of_not_gt
        intro hh
        exact (Finset.mem_filter.mp hi).2 (hcover v hv i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
      have hsub : neighbors (G \ H') v ⊆ J ∪ I.biUnion (reach v) := by
        intro w hw
        by_cases hwJ : w ∈ J
        · exact Finset.mem_union_left _ hwJ
        have he := Finset.mem_sdiff.mp ((mem_neighbors _ _ _).mp hw)
        have hn : ¬cycleAdj (label v) (base w) := by
          intro hc
          apply he.2
          apply (cycleHost_adj label v w).mpr
          rw [hkeep w hwJ]
          exact hc
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨base w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,
            Finset.mem_filter.mpr ⟨(mem_neighbors _ _ _).mpr he.1,hwJ,rfl⟩⟩)
      have hu : ((neighbors (G \ H') v).card : ℝ) ≤
          (J.card : ℝ)+((I.biUnion (reach v)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hi : ((I.biUnion (reach v)).card : ℝ) ≤ 3*(light) := by
        calc
          _ ≤ ∑ i ∈ I, ((reach v i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ I, light := Finset.sum_le_sum hsmall
          _ = _ := by simp [I,incompatible_types]
      linarith only [hu,hi,hJ,le_max_right thresh (3*light)]
    · have hsub : neighbors (G \ H') v ⊆ J ∪ neighbors D v := by
        intro w hw
        by_cases hwJ : w ∈ J
        · exact Finset.mem_union_left _ hwJ
        have he := Finset.mem_sdiff.mp ((mem_neighbors _ _ _).mp hw)
        have hb' : ¬Adj H v w := by
          intro hc
          apply he.2
          apply (cycleHost_adj label v w).mpr
          rw [hkeep v hv,hkeep w hwJ]
          exact (cycleHost_adj base v w).mp hc
        exact Finset.mem_union_right _ ((mem_neighbors _ _ _).mpr
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1,hb'⟩)))
      have hu : ((neighbors (G \ H') v).card : ℝ) ≤
          (J.card : ℝ)+((neighbors D v).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hd : ((neighbors D v).card : ℝ) ≤ thresh := by
        rw [card_neighbors _ hD]
        exact le_of_not_gt (fun hh => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
      linarith only [hu,hd,hJ,le_max_left thresh (3*light)]

/-- At most one percent of a cycle class requires retyping at this edit radius. -/
theorem exists_cycle_retyping
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (base : V → Fin 5) (b : ℕ) (hb : 0 < b)
    (hsize : ∀ i, b ≤ (fiber base i).card ∧ (fiber base i).card ≤ b+1)
    (hedit : ((discrepancies G (cycleHost base)).card : ℝ) ≤ (b:ℝ)^2/10000) :
    ∃ label : V → Fin 5,
      (∀ i, 99*(b : ℝ)/100 ≤ classSize label i ∧
        classSize label i ≤ 101*(b : ℝ)/100+1) ∧
      (∀ v, 25*((incident (G \ cycleHost label) v).card : ℝ) ≤ b) := by
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨label,hb',hd⟩ := exists_cycle_retyping_of_thresholds G hG htriangle base b
    ((b:ℝ)/50) ((b:ℝ)/100) ((b:ℝ)/100)
    (by positivity) (by positivity) (by ring_nf; exact le_rfl) hsize (by linarith only [hedit])
  refine ⟨label,fun i => ⟨?_,?_⟩,fun v => ?_⟩
  · linarith only [(hb' i).1]
  · linarith only [(hb' i).2]
  · have hm : max ((b:ℝ)/50) (3*((b:ℝ)/100)) = 3*((b:ℝ)/100) :=
      max_eq_right (by linarith only [hbR])
    linarith only [hd v,hm]

/-- An equitable complete (C_5) blowup tolerates two-sided edge edits
of size (b^2/10000) at zero initial margin. The original vertex count
determines both the exact floor size and the energy budget. -/
theorem sparse_floor_cycle_of_equitable_edits
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (base : V → Fin 5) (b : ℕ) (hb : 100 ≤ b)
    (hn : 5*b ≤ N ∧ N ≤ 5*b+4)
    (hsize : ∀ i, b ≤ (fiber base i).card ∧ (fiber base i).card ≤ b+1)
    (hedit : ((discrepancies G (cycleHost base)).card : ℝ) ≤ (b:ℝ)^2/10000) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N:ℝ)^2/50 := by
  obtain ⟨label,hbalance,hdegree⟩ := exists_cycle_retyping G hG htriangle base b
    (by omega) hsize hedit
  have hbR : (100:ℝ) ≤ b := by exact_mod_cast hb
  apply sparse_floor_cycle_of_near_balanced_labels G hG htriangle label b hb hn _ hdegree
  intro i
  constructor <;> linarith only [hbR,(hbalance i).1,(hbalance i).2]


private theorem vertex_template_square_sum (j : Fin 5) :
    (∑ i : Template, (templateValue i (3/5) j)^2) = (118:ℝ)/25 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by revert j; decide +kernel) with
    rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,templateValue,splitLabel]

omit [LinearOrder V] in
/-- The mean product of any two vertex coordinates in the ten cycle
templates is at most (12/25) when the split rates lie in ([0,3/5]). -/
theorem cycle_edge_mean_upper (label : V → Fin 5)
    (hbox : ∀ i, 0 ≤ splitRate label i ∧ splitRate label i ≤ 3/5) (u v : V) :
    (∑ i : Template, selection label i u * selection label i v) ≤
      (12/25)*(Fintype.card Template:ℝ) := by
  have hs (w : V) : (∑ i : Template,(selection label i w)^2) ≤ 118/25 := by
    rw [← vertex_template_square_sum (label w)]
    apply Finset.sum_le_sum
    intro i _
    unfold selection templateValue
    split
    · rfl
    · split
      · have hn := (hbox i).1
        have hl := (hbox i).2
        nlinarith only [hn,hl,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3/5+splitRate label i by linarith)]
      · rfl
  have hu : (∑ i : Template, 2*(selection label i u*selection label i v)) ≤
      ∑ i : Template, ((selection label i u)^2+(selection label i v)^2) :=
    Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (selection label i u-selection label i v)])
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hu
  norm_num [Fintype.card_prod,Fintype.card_fin]
  linarith only [hu,hs u,hs v]

/-- Charge the actual mean addition cost rate (12/25), replacing
the older bound one per added edge. -/
theorem sparse_floor_cycle_of_mean_clashes
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (hn : 0 < N) (label : V → Fin 5) (k d : ℕ)
    (hk : 0 < k) (hmin : ∀ i, k ≤ (fiber label i).card)
    (hdegree : ∀ v, (incident (G \ cycleHost label) v).card ≤ d)
    (hbox : ∀ i, 5/12 ≤ splitRate label i ∧ splitRate label i ≤ 3/5)
    (hbudget : 2*(d:ℝ)*(12/25) ≤ (k:ℝ)/12) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N:ℝ)^2/50 := by
  let H := cycleHost label
  let f := selection label
  have hpos (i : Fin 5) : 0 < classSize label i := by
    have hx := hk.trans_le (hmin i)
    unfold classSize
    exact_mod_cast hx
  have hr (i : Template) : 0 ≤ splitRate label i ∧ splitRate label i ≤ 3/5 :=
    ⟨(by norm_num : (0:ℝ) ≤ 5/12).trans (hbox i).1,(hbox i).2⟩
  have hf (i : Template) := selection_half label i (hpos (splitLabel i))
    ⟨(hr i).1, (hr i).2.trans (by norm_num)⟩
  have he := Finset.sum_congr (s₁ := (Finset.univ : Finset Template)) rfl
    (fun i _ => energy_edit_exact G H (f i))
  simp only [Finset.sum_add_distrib] at he
  have ha : (∑ i, energy (G \ H) (f i)) ≤
      (12/25)*(Fintype.card Template:ℝ)*((G \ H).card:ℝ) := by
    unfold energy
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _e ∈ G \ H,(12/25)*(Fintype.card Template:ℝ) :=
        Finset.sum_le_sum (fun e _ => cycle_edge_mean_upper label hr e.1 e.2)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have hm : (1/12:ℝ)*(Fintype.card Template:ℝ)*((H \ G).card:ℝ) ≤
      ∑ i, energy (H \ G) (f i) := by
    unfold energy
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ H \ G,(1/12:ℝ)*(Fintype.card Template:ℝ) := by
        simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun e eh => by
        have hu := cycle_host_edge_mean label (5/12) (by norm_num)
          (fun i => (hbox i).1) e (Finset.mem_sdiff.mp eh).1
        convert hu using 2; ring)
  have hcount := cycle_clash_count G hG htriangle label k d hmin hdegree
  have hreal : (k:ℝ)*((G \ H).card:ℝ) ≤ (2*(d:ℝ))*((H \ G).card:ℝ) := by
    exact_mod_cast hcount
  have hpay : (12/25:ℝ)*((G \ H).card:ℝ) ≤ (1/12)*((H \ G).card:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by exact_mod_cast hk)
    calc
      _ = (12/25:ℝ)*((k:ℝ)*((G \ H).card:ℝ)) := by ring
      _ ≤ (12/25:ℝ)*((2*(d:ℝ))*((H \ G).card:ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by norm_num)
      _ = (2*(d:ℝ)*(12/25))*((H \ G).card:ℝ) := by ring
      _ ≤ ((k:ℝ)/12)*((H \ G).card:ℝ) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := by ring
  have hpay' := mul_le_mul_of_nonneg_right hpay (show 0 ≤ (Fintype.card Template : ℝ) by positivity)
  have hhost := host_mean_le label hpos
  have htotal : (∑ i, energy G (f i)) ≤ (Fintype.card Template : ℝ)*((N : ℝ)^2/50) := by
    change (∑ i, energy H (f i)) ≤ _ at hhost
    linarith only [he,ha,hm,hpay',hhost]
  have hx : ∃ i, energy G (f i) ≤ (N : ℝ)^2/50 := by
    by_contra! h
    have hh : (∑ _i : Template, (N : ℝ)^2/50) < ∑ i, energy G (f i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    exact (not_lt_of_ge htotal) (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh)
  obtain ⟨i,hi⟩ := hx
  exact round_fractional_half G hG hn (f i) (hf i) hi

/-- Mean clash weights improve the two-sided edit radius to (b^2/2500).
Retyping yields part sizes between (0.98b) and (1.03b), and no vertex
is incident with more than (0.08b) incompatible edges. -/
theorem sparse_floor_cycle_of_equitable_edits_stronger
    (G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (base : V → Fin 5) (b : ℕ) (hb : 100 ≤ b)
    (hn : 5*b ≤ N ∧ N ≤ 5*b+4)
    (hsize : ∀ i, b ≤ (fiber base i).card ∧ (fiber base i).card ≤ b+1)
    (hedit : ((discrepancies G (cycleHost base)).card : ℝ) ≤ (b:ℝ)^2/2500) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N:ℝ)^2/50 := by
  have hbR : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hbP : (0:ℝ) < b := by linarith only [hbR]
  obtain ⟨label,hbalance,hdeg⟩ := exists_cycle_retyping_of_thresholds G hG htriangle base b
    ((b:ℝ)/25) ((b:ℝ)/50) ((b:ℝ)/50)
    (by positivity) (by positivity) (by ring_nf; exact le_rfl) hsize (by linarith only [hedit])
  have hbw (i : Fin 5) : 98*(b:ℝ)/100 ≤ classSize label i ∧
      classSize label i ≤ 103*(b:ℝ)/100 := by
    constructor <;> linarith only [hbR,(hbalance i).1,(hbalance i).2]
  let k := 98*b/100
  let d := 2*b/25
  have hk₀ : 100*k ≤ 98*b := by dsimp [k]; omega
  have hk₁ : 98*b ≤ 100*k+99 := by dsimp [k]; omega
  have hd₀ : 25*d ≤ 2*b := by dsimp [d]; omega
  have hkr₀ : (100:ℝ)*k ≤ 98*(b:ℝ) := by exact_mod_cast hk₀
  have hkr₁ : (98:ℝ)*b ≤ 100*(k:ℝ)+99 := by exact_mod_cast hk₁
  have hdr₀ : (25:ℝ)*d ≤ 2*b := by exact_mod_cast hd₀
  have hn₀ : (5:ℝ)*b ≤ N := by exact_mod_cast hn.1
  have hn₁ : (N:ℝ) ≤ 5*(b:ℝ)+4 := by exact_mod_cast hn.2
  refine sparse_floor_cycle_of_mean_clashes G hG htriangle (by omega) label k d
    (by omega) ?_ ?_ ?_ ?_
  · intro i
    have h : (k:ℝ) ≤ classSize label i := by linarith only [hkr₀,(hbw i).1]
    unfold classSize at h
    exact_mod_cast h
  · intro v
    have hm : max ((b:ℝ)/25) (3*((b:ℝ)/50)) = 3*((b:ℝ)/50) :=
      max_eq_right (by linarith only [hbR])
    have h : 25*((incident (G \ cycleHost label) v).card : ℝ) ≤ 2*(b:ℝ) := by
      linarith only [hdeg v,hm]
    have hN : 25*(incident (G \ cycleHost label) v).card ≤ 2*b := by exact_mod_cast h
    dsimp [d]
    omega
  · intro i
    have hp : 0 < classSize label (splitLabel i) := by
      linarith only [hbR,(hbw (splitLabel i)).1]
    unfold splitRate
    constructor
    · apply (le_div_iff₀ hp).2
      linarith only [hbR,hn₀,(hbw i.1).2,(hbw (i.1+2)).2,(hbw (splitLabel i)).2]
    · apply (div_le_iff₀ hp).2
      linarith only [hbR,hn₁,(hbw i.1).1,(hbw (i.1+2)).1,(hbw (splitLabel i)).1]
  · linarith only [hkr₁,hdr₀,hbR]

end Erdos128Research.Clebsch.TwoSidedCycleStability
