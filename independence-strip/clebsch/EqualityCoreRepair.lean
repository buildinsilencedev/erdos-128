import clebsch.StrictMarginEditTransfer
import clebsch.CodegreeBarrier
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.StrictMarginEditTransfer
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)

namespace Erdos128Research.Clebsch.EqualityCoreRepair

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

omit [Fintype V] in
/-- The energy change keeps the credit from missing edges. -/
theorem energy_edit_exact (G H : Finset (V × V)) (f : V → ℝ) :
    energy G f + energy (H \ G) f = energy H f + energy (G \ H) f := by
  have hG := Finset.sum_sdiff (s₁ := G ∩ H) (s₂ := G)
    (f := fun e : V × V => f e.1 * f e.2) Finset.inter_subset_left
  have hH := Finset.sum_sdiff (s₁ := G ∩ H) (s₂ := H)
    (f := fun e : V × V => f e.1 * f e.2) Finset.inter_subset_right
  have heG : G \ (G ∩ H) = G \ H := by ext; simp
  have heH : H \ (G ∩ H) = H \ G := by ext; simp
  rw [heG] at hG
  rw [heH] at hH
  unfold energy
  linarith only [hG,hH]

/-- Repair an equality-budget host using the same selection family.
Every missing edge receives enough mean selection product to pay for
all added edges, with no strict host margin assumed. -/
theorem sparse_floor_of_average_edit {I : Type*} [Fintype I] [Nonempty I]
    (G H : Finset (V × V)) (hG : Ordered G) (hn : 0 < N)
    (f : I → V → ℝ) (hf : ∀ i, FractionalHalf (f i)) (r : ℝ)
    (hhost : (∑ i, energy H (f i)) ≤ (Fintype.card I : ℝ) * (N : ℝ)^2 / 50)
    (hmissing : ∀ e ∈ H \ G, r*(Fintype.card I : ℝ) ≤ ∑ i, f i e.1 * f i e.2)
    (hcost : ((G \ H).card : ℝ) ≤ r*((H \ G).card : ℝ)) :
    ∃ S : Finset V, S.card = N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  have he := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl
    (fun i _ => energy_edit_exact G H (f i))
  simp only [Finset.sum_add_distrib] at he
  have ha : (∑ i, energy (G \ H) (f i)) ≤ (Fintype.card I : ℝ) * ((G \ H).card : ℝ) := by
    calc
      _ ≤ ∑ _i : I, ((G \ H).card : ℝ) :=
        Finset.sum_le_sum (fun i _ => added_energy_le_card G H (f i) (hf i).1)
      _ = _ := by simp
  have hm : (Fintype.card I : ℝ)*r*((H \ G).card : ℝ) ≤ ∑ i, energy (H \ G) (f i) := by
    unfold energy
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ H \ G, r*(Fintype.card I : ℝ) := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hmissing
  have hb := mul_le_mul_of_nonneg_left hcost (show 0 ≤ (Fintype.card I : ℝ) by positivity)
  have htotal : (∑ i, energy G (f i)) ≤ (Fintype.card I : ℝ)*((N : ℝ)^2/50) := by
    linarith only [he,ha,hm,hb,hhost]
  have hx : ∃ i, energy G (f i) ≤ (N : ℝ)^2/50 := by
    by_contra! h
    have hh : (∑ _i : I, (N : ℝ)^2/50) < ∑ i, energy G (f i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    exact (not_lt_of_ge htotal) (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh)
  obtain ⟨i,hi⟩ := hx
  exact round_fractional_half G hG hn (f i) (hf i) hi

/-- Double count a repair charge. Each conflict has at least (k)
credits, and each credit can pay for at most (d) conflicts. -/
theorem double_count_charge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (bad : Finset A) (credit : Finset B) (R : A → B → Prop)
    [DecidableRel R] (k d : ℕ)
    (hbad : ∀ a ∈ bad, k ≤ (credit.filter (R a)).card)
    (hcredit : ∀ b ∈ credit, (bad.filter (fun a => R a b)).card ≤ d) :
    k*bad.card ≤ d*credit.card := by
  have hcount : (∑ a ∈ bad, (credit.filter (R a)).card) =
      ∑ b ∈ credit, (bad.filter (fun a => R a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc
    _ = ∑ _a ∈ bad,k := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ bad, (credit.filter (R a)).card := Finset.sum_le_sum hbad
    _ = ∑ b ∈ credit, (bad.filter (fun a => R a b)).card := hcount
    _ ≤ ∑ _b ∈ credit,d := Finset.sum_le_sum hcredit
    _ = _ := by simp [Nat.mul_comm]

/-- The polynomial mean of the ten rotating C5 selections. Only the
independent-pair masses enter the expression. -/
theorem cycle_mean_identity (w : Fin 5 → ℝ) :
    let n := ∑ i, w i
    (∑ i : Fin 5, ((n/2-(w i+w (i+2)))*w i +
      (n/2-(w i+w (i+2)))*w (i+2))) =
      n^2/5 - ∑ i : Fin 5, (w i+w (i+2)-2*n/5)^2 := by
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero]; ring

/-- Adjacency on the fixed five-cycle, in its cyclic order. -/
def cycleAdj (i j : Fin 5) : Prop := j = i+1 ∨ i = j+1

instance (i j : Fin 5) : Decidable (cycleAdj i j) :=
  inferInstanceAs (Decidable (j = i+1 ∨ i = j+1))

theorem cycleAdj_symm (i j : Fin 5) : cycleAdj i j ↔ cycleAdj j i := by
  unfold cycleAdj
  exact or_comm

theorem cycleAdj_ne (i j : Fin 5) : cycleAdj i j → i ≠ j := by decide +revert

/-- The complete cycle blowup with the supplied label of each vertex. -/
def cycleHost (label : V → Fin 5) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ cycleAdj (label p.1) (label p.2)

theorem cycleHost_ordered (label : V → Fin 5) : Ordered (cycleHost label) := by
  intro e he
  exact (Finset.mem_filter.mp he).2.1

theorem cycleHost_adj (label : V → Fin 5) (u v : V) :
    Adj (cycleHost label) u v ↔ cycleAdj (label u) (label v) := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [Adj,ordered_of_lt h,cycleHost,h]
  · have hn := (cycleAdj_ne (label u) (label u)) 
    have hc : ¬cycleAdj (label u) (label u) := fun hc => hn hc rfl
    exact ⟨fun he => (adj_ne (cycleHost_ordered label) he rfl).elim,fun he => (hc he).elim⟩
  · rw [adj_symm (cycleHost label) u v,cycleAdj_symm (label u) (label v)]
    simp [Adj,ordered_of_lt h,cycleHost,h]

/-- The vertices carrying one cycle label. -/
def fiber (label : V → Fin 5) (i : Fin 5) : Finset V :=
  Finset.univ.filter fun v => label v=i

omit [LinearOrder V] in
theorem mem_fiber (label : V → Fin 5) (i : Fin 5) (v : V) :
    v ∈ fiber label i ↔ label v=i := by simp [fiber]

omit [LinearOrder V] in
private theorem fiber_sum (label : V → Fin 5) (f : V → ℝ) :
    (∑ i : Fin 5, ∑ v ∈ fiber label i,f v) = ∑ v,f v := by
  exact Finset.sum_fiberwise Finset.univ label f

theorem cycleHost_energy (label : V → Fin 5) (f : V → ℝ) :
    let w (i : Fin 5) := ∑ v ∈ fiber label i,f v
    energy (cycleHost label) f = ∑ i : Fin 5,w i*w (i+1) := by
  let w (i : Fin 5) := ∑ v ∈ fiber label i,f v
  have hh (u : V) :
      (∑ v,edgeIndicator (cycleHost label) u v*f v) =
        ∑ j : Fin 5, (if cycleAdj (label u) j then 1 else 0 : ℝ)*w j := by
    rw [← fiber_sum label (fun v => edgeIndicator (cycleHost label) u v*f v)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    simp [edgeIndicator,cycleHost_adj,(mem_fiber label j v).mp hv]
  have hh' : bilinear (cycleHost label) f f =
      ∑ i : Fin 5, ∑ j : Fin 5, (if cycleAdj i j then 1 else 0 : ℝ)*w i*w j := by
    unfold bilinear
    have hrow (u : V) :
        (∑ v,edgeIndicator (cycleHost label) u v*f u*f v) =
          f u * ∑ v,edgeIndicator (cycleHost label) u v*f v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [hrow,hh]
    rw [← fiber_sum label]
    apply Finset.sum_congr rfl
    intro i hi
    have he : (∑ u ∈ fiber label i,f u *
          ∑ j : Fin 5, (if cycleAdj (label u) j then 1 else 0 : ℝ)*w j) =
        w i * ∑ j : Fin 5,(if cycleAdj i j then 1 else 0 : ℝ)*w j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u hu => by rw [(mem_fiber label i u).mp hu])
    rw [he,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hs : (∑ i : Fin 5, ∑ j : Fin 5,(if cycleAdj i j then 1 else 0 : ℝ)*w i*w j) =
      2*(∑ i : Fin 5,w i*w (i+1)) := by
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,cycleAdj]
    ring
  have h := twice_energy (cycleHost label) (cycleHost_ordered label) f
  rw [hh',hs] at h
  change energy (cycleHost label) f = ∑ i : Fin 5,w i*w (i+1)
  linarith only [h]

abbrev Template := Fin 5 × Bool

def splitLabel (i : Template) : Fin 5 := if i.2 then i.1+4 else i.1+3

def templateValue (i : Template) (p : ℝ) (j : Fin 5) : ℝ :=
  if j=i.1 ∨ j=i.1+2 then 1 else if j=splitLabel i then p else 0

omit [LinearOrder V] in
noncomputable def classSize (label : V → Fin 5) (i : Fin 5) : ℝ := (fiber label i).card

omit [LinearOrder V] in
noncomputable def splitRate (label : V → Fin 5) (i : Template) : ℝ :=
  ((N : ℝ)/2-classSize label i.1-classSize label (i.1+2))/(classSize label (splitLabel i))

omit [LinearOrder V] in
noncomputable def selection (label : V → Fin 5) (i : Template) (v : V) : ℝ :=
  templateValue i (splitRate label i) (label v)

omit [LinearOrder V] in
private theorem selection_class (label : V → Fin 5) (i : Template) (j : Fin 5) :
    (∑ v ∈ fiber label j,selection label i v) =
      classSize label j*templateValue i (splitRate label i) j := by
  have h : ∀ v ∈ fiber label j,selection label i v = templateValue i (splitRate label i) j := by
    intro v hv
    unfold selection
    rw [(mem_fiber label j v).mp hv]
  simp only [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,classSize]

private theorem template_mass (i : Template) (w : Fin 5 → ℝ) (p : ℝ) :
    (∑ j : Fin 5,w j*templateValue i p j) = w i.1+w (i.1+2)+w (splitLabel i)*p := by
  rcases i with ⟨i,b⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by revert i; decide +kernel) with
    rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,templateValue,splitLabel] <;> ring

private theorem template_energy (i : Template) (w : Fin 5 → ℝ) (p : ℝ) :
    (∑ j : Fin 5,(w j*templateValue i p j)*(w (j+1)*templateValue i p (j+1))) =
      (if i.2 then w i.1 else w (i.1+2))*w (splitLabel i)*p := by
  rcases i with ⟨i,b⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by revert i; decide +kernel) with
    rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,templateValue,splitLabel] <;> ring

omit [LinearOrder V] in
theorem selection_half (label : V → Fin 5) (i : Template)
    (hpos : 0 < classSize label (splitLabel i))
    (hbox : 0 ≤ splitRate label i ∧ splitRate label i ≤ 1) :
    FractionalHalf (selection label i) := by
  refine ⟨?_,?_⟩
  · intro v
    unfold selection templateValue
    split
    · norm_num
    · split
      · exact hbox
      · norm_num
  · rw [← fiber_sum label (selection label i)]
    simp only [selection_class]
    rw [template_mass]
    unfold splitRate
    field_simp
    ring

theorem selection_energy (label : V → Fin 5) (i : Template)
    (hpos : 0 < classSize label (splitLabel i)) :
    energy (cycleHost label) (selection label i) =
      ((N : ℝ)/2-(classSize label i.1+classSize label (i.1+2)))*
        (if i.2 then classSize label i.1 else classSize label (i.1+2)) := by
  rw [cycleHost_energy]
  simp only [selection_class]
  rw [template_energy]
  unfold splitRate
  field_simp
  ring

theorem host_mean_le (label : V → Fin 5) (hpos : ∀ j, 0 < classSize label j) :
    (∑ i : Template,energy (cycleHost label) (selection label i)) ≤
      (Fintype.card Template : ℝ)*(N : ℝ)^2/50 := by
  have hn : (∑ i : Fin 5,classSize label i) = (N : ℝ) := by
    simpa only [classSize,← nsmul_eq_mul,smul_eq_mul,one_mul,
      Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] using
        fiber_sum label (fun _ => (1 : ℝ))
  have h := cycle_mean_identity (classSize label)
  dsimp only at h
  rw [hn] at h
  have e (i : Template) := selection_energy label i (hpos (splitLabel i))
  simp only [e,Fintype.sum_prod_type]
  norm_num [Fintype.card_prod,Fintype.card_fin]
  rw [h]
  have hsq := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 5)))
    (fun i _ => sq_nonneg (classSize label i+classSize label (i+2)-2*(N : ℝ)/5))
  linarith only [hsq]

private theorem cycle_pair_template (u v : Fin 5) (h : cycleAdj u v) :
    ∃ i : Template,
      ((u=i.1 ∨ u=i.1+2) ∧ v=splitLabel i) ∨
      ((v=i.1 ∨ v=i.1+2) ∧ u=splitLabel i) := by
  revert h u v
  decide +kernel

private theorem split_ne_pair (i : Template) :
    splitLabel i ≠ i.1 ∧ splitLabel i ≠ i.1+2 := by
  revert i
  decide +kernel

theorem host_edge_mean_lower (label : V → Fin 5)
    (hbox : ∀ i, 2/5 ≤ splitRate label i ∧ splitRate label i ≤ 1)
    (e : V × V) (he : e ∈ cycleHost label) :
    (1:ℝ)/25*(Fintype.card Template : ℝ) ≤
      ∑ i : Template,selection label i e.1*selection label i e.2 := by
  obtain ⟨i,hi⟩ := cycle_pair_template (label e.1) (label e.2) (Finset.mem_filter.mp he).2.2
  have hs : selection label i e.1 * selection label i e.2 = splitRate label i := by
    have hne := split_ne_pair i
    rcases hi with ⟨hA,hB⟩ | ⟨hA,hB⟩ <;> simp [selection,templateValue,hA,hB,hne.1,hne.2]
  have hp (i : Template) (v : V) : 0 ≤ selection label i v := by
    unfold selection templateValue
    split
    · norm_num
    · split
      · exact (le_trans (by norm_num) (hbox i).1)
      · norm_num
  calc
    _ = 2/5 := by norm_num [Fintype.card_prod,Fintype.card_fin]
    _ ≤ splitRate label i := (hbox i).1
    _ = selection label i e.1 * selection label i e.2 := hs.symm
    _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (hp j e.1) (hp j e.2)) (Finset.mem_univ i)

private theorem nonadj_share_class (i j : Fin 5) :
    ¬cycleAdj i j → ∃ k, cycleAdj i k ∧ cycleAdj j k := by
  revert i j
  decide +kernel

omit [Fintype V] in
private theorem ends_pair (u v : V) : ends (orderedEdge u v) = {u,v} := by
  rcases le_total u v with h|h
  · simp [ends,orderedEdge,min_eq_left h,max_eq_right h]
  · simp [ends,orderedEdge,min_eq_right h,max_eq_left h,Finset.pair_comm]

omit [Fintype V] in
private theorem mem_ends_ord (u v w : V) :
    w ∈ ends (orderedEdge u v) ↔ w=u ∨ w=v := by
  simp [ends_pair]

omit [Fintype V] in
private theorem ordered_of_mem_ends (G : Finset (V × V)) (hG : Ordered G)
    (e : V × V) (he : e ∈ G) (x : V) (hx : x ∈ ends e) :
    orderedEdge x (if e.1=x then e.2 else e.1) = e := by
  have hlt := hG e he
  rcases (show x=e.1 ∨ x=e.2 by simpa [ends] using hx) with h|h
  · subst x
    simp [ordered_of_lt hlt]
  · subst x
    have hn : e.1 ≠ e.2 := ne_of_lt hlt
    simp [hn,ordered_swap e.2 e.1,ordered_of_lt hlt]

/-- A fixed bad exceptional edge has at least (t) missing cross-core
credits; each credit is associated to at most the number of exceptions. -/
theorem cycle_missing_enough (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (Core : Finset V) (label : V → Fin 5) (t : ℕ)
    (hbalance : ∀ i, (Core ∩ fiber label i).card = t)
    (hattach : ∀ e ∈ G \ cycleHost label, e.1 ∉ Core ∧ e.2 ∉ Core) :
    t*(G \ cycleHost label).card ≤
      (Finset.univ \ Core).card*(cycleHost label \ G).card := by
  classical
  let H := cycleHost label
  let E := Finset.univ \ Core
  let R (a b : V × V) : Prop :=
    ∃ x ∉ Core, ∃ s ∈ Core, x ∈ ends a ∧ b=orderedEdge x s
  let : DecidableRel R := fun _ _ => Classical.propDecidable _
  apply double_count_charge (G \ H) (H \ G) R t E.card
  · intro a ha
    have haG := (Finset.mem_sdiff.mp ha).1
    have haH := (Finset.mem_sdiff.mp ha).2
    have hends := hattach a ha
    have ordA : orderedEdge a.1 a.2 = a := (ordered_of_lt (hG a haG)).trans (Prod.eta a)
    have haAdj : Adj G a.1 a.2 := by simpa [Adj,ordA] using haG
    have haL : ¬ cycleAdj (label a.1) (label a.2) := by
      intro h
      have hh := (cycleHost_adj label a.1 a.2).mpr h
      apply haH
      simpa [Adj,ordA,H] using hh
    obtain ⟨j,hj1,hj2⟩ := nonadj_share_class (label a.1) (label a.2) haL
    let chooseEnd (s : V) := if Adj G a.1 s then a.2 else a.1
    have hx (s : V) : chooseEnd s ∉ Core := by
      unfold chooseEnd
      split
      · exact hends.2
      · exact hends.1
    have hmem (s : V) : chooseEnd s ∈ ends a := by
      unfold chooseEnd
      split <;> simp [ends]
    have hmiss (s : V) : ¬Adj G (chooseEnd s) s := by
      unfold chooseEnd
      split
      · rename_i h
        exact fun h' => htri a.1 a.2 s haAdj h h'
      · assumption
    rw [← hbalance j]
    apply Finset.card_le_card_of_injOn (fun s => orderedEdge (chooseEnd s) s)
    · intro s hs
      have hC := (Finset.mem_inter.mp hs).1
      have hl := (mem_fiber label j s).mp (Finset.mem_inter.mp hs).2
      have hc : cycleAdj (label (chooseEnd s)) (label s) := by
        rw [hl]
        unfold chooseEnd
        split
        · exact hj2
        · exact hj1
      have hm : orderedEdge (chooseEnd s) s ∈ H \ G := by
        exact Finset.mem_sdiff.mpr
          ⟨(cycleHost_adj label _ _).mpr hc,hmiss s⟩
      exact Finset.mem_filter.mpr ⟨hm,chooseEnd s,hx s,s,hC,hmem s,rfl⟩
    · intro s hs s' hs' he
      change orderedEdge (chooseEnd s) s = orderedEdge (chooseEnd s') s' at he
      have he' : s ∈ ends (orderedEdge (chooseEnd s') s') := by
        rw [← he]
        exact (mem_ends_ord _ _ _).mpr (Or.inr rfl)
      obtain hh | hh := (mem_ends_ord _ _ _).mp he'
      · exact ((hx s') (hh ▸ (Finset.mem_inter.mp hs).1)).elim
      · exact hh
  · intro b hb
    by_cases hempty : ((G \ H).filter (fun a => R a b)).Nonempty
    · obtain ⟨a,ha⟩ := hempty
      obtain ⟨x,hx,s,hs,_,he⟩ := (Finset.mem_filter.mp ha).2
      have hrel (a' : V × V) (ha' : a' ∈ (G \ H).filter (fun a => R a b)) :
          x ∈ ends a' := by
        obtain ⟨x',hx',s',hs',he',hh⟩ := (Finset.mem_filter.mp ha').2
        have hf : x' ∈ ends (orderedEdge x s) := by
          rw [← he,hh]
          exact (mem_ends_ord _ _ _).mpr (Or.inl rfl)
        obtain hxEq | hxEq := (mem_ends_ord _ _ _).mp hf
        · exact hxEq ▸ he'
        · exact (hx' (hxEq ▸ hs)).elim
      apply Finset.card_le_card_of_injOn (fun a => if a.1=x then a.2 else a.1)
      · intro a' ha'
        obtain hA := hattach a' (Finset.mem_filter.mp ha').1
        change (if a'.1=x then a'.2 else a'.1) ∈ Finset.univ \ Core
        simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
        split
        · exact hA.2
        · exact hA.1
      · intro a' ha' a'' ha'' hh
        have hma := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha').1).1
        have hmb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'').1).1
        change (if a'.1=x then a'.2 else a'.1) = (if a''.1=x then a''.2 else a''.1) at hh
        rw [← ordered_of_mem_ends G hG a' hma x (hrel a' ha'),
          ← ordered_of_mem_ends G hG a'' hmb x (hrel a'' ha''),hh]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty,Finset.card_empty]
      exact Nat.zero_le _

/-- A balanced cycle core permits equality-budget repair of a small
exceptional set, assuming compatible labels on edges touching the core. -/
theorem sparse_floor_balanced_cycle_core_of_labels (G : Finset (V × V))
    (hG : Ordered G) (htri : TriangleFree G) (hn : 0 < N)
    (Core : Finset V) (label : V → Fin 5) (t : ℕ) (ht : 0 < t)
    (hbal : ∀ i, (Core ∩ fiber label i).card=t)
    (hsmall : 25*(Finset.univ \ Core).card ≤ t)
    (hattach : ∀ e ∈ G \ cycleHost label, e.1 ∉ Core ∧ e.2 ∉ Core) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  classical
  let E := Finset.univ \ Core
  let a := (t:ℝ)
  let b := (E.card:ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast ht
  have hab : 25*b ≤ a := by
    dsimp [a,b,E]
    exact_mod_cast hsmall
  have hw (j : Fin 5) : a ≤ classSize label j ∧ classSize label j ≤ a+b := by
    have hx : fiber label j = (Core ∩ fiber label j) ∪ (E ∩ fiber label j) := by ext v; simp [E]; tauto
    have hd : Disjoint (Core ∩ fiber label j) (E ∩ fiber label j) :=
      (show Disjoint Core E from Finset.disjoint_sdiff).mono Finset.inter_subset_left Finset.inter_subset_left
    have h₁ : t ≤ (fiber label j).card := by
      rw [← hbal j]
      exact Finset.card_le_card Finset.inter_subset_right
    have h₂ : (fiber label j).card ≤ t+E.card := by
      rw [hx,Finset.card_union_of_disjoint hd,hbal j]
      exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_left) _
    dsimp [a,b,classSize]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  have hsum : (∑ i : Fin 5,classSize label i) = (N : ℝ) := by
    simpa only [classSize,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] using
        fiber_sum label (fun _ => (1 : ℝ))
  have hlow : 5*a ≤ (N : ℝ) := by
    simpa [hsum,Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun j _ => (hw j).1))
  have hhigh : (N : ℝ) ≤ 5*(a+b) := by
    simpa [hsum,Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun j _ => (hw j).2))
  have hpos (j : Fin 5) := ha.trans_le (hw j).1
  have hp (i : Template) : 2/5 ≤ splitRate label i ∧ splitRate label i ≤ 1 := by
    unfold splitRate
    constructor
    · apply (le_div_iff₀ (hpos (splitLabel i))).2
      linarith only [hlow,(hw i.1).2,(hw (i.1+2)).2,(hw (splitLabel i)).2,hab]
    · apply (div_le_iff₀ (hpos (splitLabel i))).2
      linarith only [hhigh,(hw i.1).1,(hw (i.1+2)).1,(hw (splitLabel i)).1,hab]
  have hcostNat := cycle_missing_enough G hG htri Core label t hbal hattach
  have hcostReal : a*((G \ cycleHost label).card : ℝ) ≤ b*((cycleHost label \ G).card : ℝ) := by
    dsimp [a,b,E]
    exact_mod_cast hcostNat
  apply sparse_floor_of_average_edit G (cycleHost label) hG hn (selection label)
    (fun i => selection_half label i (hpos (splitLabel i)) ⟨(by norm_num : (0:ℝ) ≤ 2/5).trans (hp i).1,(hp i).2⟩)
    (1/25) (host_mean_le label hpos)
  · exact fun e he => host_edge_mean_lower label hp e (Finset.mem_sdiff.mp he).1
  · apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ b*((cycleHost label \ G).card : ℝ) := hcostReal
      _ ≤ (a/25)*((cycleHost label \ G).card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hab]) (by positivity)
      _ = _ := by ring

private theorem cycle_cover (S : Finset (Fin 5))
    (h : ∀ i ∈ S, ∀ j ∈ S, ¬cycleAdj i j) :
    ∃ i : Fin 5, ∀ j ∈ S, cycleAdj i j := by
  revert h S
  decide +kernel

/-- Triangle-freeness assigns every exceptional vertex to a compatible
cycle class relative to a complete induced cycle blowup. -/
theorem exists_compatible_labels (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (Core : Finset V) (label : V → Fin 5)
    (hcore : ∀ u ∈ Core, ∀ v ∈ Core, Adj G u v ↔ cycleAdj (label u) (label v)) :
    ∃ label' : V → Fin 5, (∀ v ∈ Core, label' v=label v) ∧
      ∀ e ∈ G \ cycleHost label', e.1 ∉ Core ∧ e.2 ∉ Core := by
  classical
  let footprint (u : V) : Finset (Fin 5) := Finset.univ.filter fun i =>
    ∃ v, v∈Core ∧ Adj G u v ∧ label v=i
  have hc (u : V) : ∃ i : Fin 5, ∀ v ∈ Core, Adj G u v → cycleAdj i (label v) := by
    have hi : ∀ i∈footprint u, ∀ j∈footprint u, ¬cycleAdj i j := by
      intro i hi j hj he
      obtain ⟨x,hx,hax,hlx⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨y,hy,hay,hly⟩ := (Finset.mem_filter.mp hj).2
      have he' : cycleAdj (label x) (label y) := by simpa only [hlx,hly] using he
      exact htri u x y hax hay ((hcore x hx y hy).mpr he')
    obtain ⟨i,hi⟩ := cycle_cover (footprint u) hi
    refine ⟨i,fun v hv he => hi (label v) ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,he,rfl⟩
  let label' (u : V) := if u∈Core then label u else Classical.choose (hc u)
  have hl (u : V) (hu : u∈Core) : label' u=label u := ite_eq_left hu
  have hcompat (u v : V) (hv : v∈Core) (he : Adj G u v) : cycleAdj (label' u) (label' v) := by
    rw [hl v hv]
    by_cases hu : u∈Core
    · rw [hl u hu]
      exact (hcore u hu v hv).mp he
    · change cycleAdj (if u∈Core then label u else Classical.choose (hc u)) (label v)
      rw [ite_eq_right hu]
      exact Classical.choose_spec (hc u) v hv he
  refine ⟨label',hl,?_⟩
  intro e he
  have heG := (Finset.mem_sdiff.mp he).1
  have heH := (Finset.mem_sdiff.mp he).2
  have heo : orderedEdge e.1 e.2 = e := (ordered_of_lt (hG e heG)).trans (Prod.eta e)
  have heA : Adj G e.1 e.2 := by simpa only [Adj,heo] using heG
  have hf : ¬ cycleAdj (label' e.1) (label' e.2) := by
    intro hf
    have he' := (cycleHost_adj label' e.1 e.2).mpr hf
    exact heH (by simpa only [Adj,heo] using he')
  exact ⟨fun h => hf ((cycleAdj_symm _ _).mpr
    (hcompat e.2 e.1 h ((adj_symm _ _ _).mp heA))),fun h => hf (hcompat e.1 e.2 h heA)⟩

/-- An induced balanced cycle blowup of class size (t) absorbs any
triangle-free exceptional attachments with at most (t/25) exceptions.
The conclusion uses the original exact floor size and budget. -/
theorem sparse_floor_balanced_cycle_core (G : Finset (V × V))
    (hG : Ordered G) (htri : TriangleFree G) (hn : 0 < N)
    (Core : Finset V) (label : V → Fin 5) (t : ℕ) (ht : 0 < t)
    (hbal : ∀ i, (Core ∩ fiber label i).card=t)
    (hsmall : 25*(Finset.univ \ Core).card ≤ t)
    (hcore : ∀ u ∈ Core, ∀ v ∈ Core, Adj G u v ↔ cycleAdj (label u) (label v)) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  obtain ⟨label',hl,hattach⟩ := exists_compatible_labels G hG htri Core label hcore
  have hbal' (i : Fin 5) : (Core ∩ fiber label' i).card=t := by
    have he : Core ∩ fiber label' i = Core ∩ fiber label i := by
      ext v
      by_cases hv : v∈Core <;> simp [hv,mem_fiber,hl v]
    rw [he,hbal]
  exact sparse_floor_balanced_cycle_core_of_labels G hG htri hn Core label' t ht hbal' hsmall hattach

end Erdos128Research.Clebsch.EqualityCoreRepair
