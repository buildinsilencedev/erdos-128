import clebsch.TemplateCoverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace Erdos128Research.Clebsch.Transfer

open TemplateCoverage (orderedEdge)
variable {V : Type*} [LinearOrder V] [Fintype V]

def Ordered (E : Finset (V × V)) : Prop := ∀ e ∈ E, e.1 < e.2
def Adj (E : Finset (V × V)) (a b : V) : Prop := orderedEdge a b ∈ E
instance (E : Finset (V × V)) (a b : V) : Decidable (Adj E a b) :=
  inferInstanceAs (Decidable (orderedEdge a b ∈ E))
def TriangleFree (E : Finset (V × V)) : Prop :=
  ∀ a b c, Adj E a b → Adj E a c → Adj E b c → False

def ends (e : V × V) : Finset V := {e.1, e.2}
def vertices (M : Finset (V × V)) : Finset V := M.biUnion ends
def IsMatching (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)
def Covers (C : Finset V) (E : Finset (V × V)) : Prop :=
  ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C
def incident (E : Finset (V × V)) (v : V) : Finset (V × V) :=
  E.filter (fun e => v ∈ ends e)

def common (H : Finset (V × V)) (a b : V) : Finset V :=
  Finset.univ.filter (fun z => Adj H a z ∧ Adj H b z)

def CommonFloor (H : Finset (V × V)) : Prop :=
  ∀ a b, a ≠ b → ¬ Adj H a b → (Fintype.card V : ℝ) / 80 ≤ (common H a b).card

omit [Fintype V] in
theorem ordered_of_lt {a b : V} (h : a < b) : orderedEdge a b = (a, b) := by
  simp [orderedEdge, min_eq_left h.le, max_eq_right h.le]

omit [Fintype V] in
private theorem ends_orderedEdge (a b : V) : ends (orderedEdge a b) = {a, b} := by
  rcases le_total a b with h | h
  · simp [ends, orderedEdge, min_eq_left h, max_eq_right h]
  · simp [ends, orderedEdge, min_eq_right h, max_eq_left h, Finset.pair_comm]

omit [Fintype V] in
private theorem own_edge {M : Finset (V × V)} (hM : IsMatching M)
    {e f : V × V} (he : e ∈ M) (hf : f ∈ M) {v : V} (hev : v ∈ ends e) (hfv : v ∈ ends f) :
    e = f := by
  by_contra h
  exact Finset.disjoint_left.mp (hM e he f hf h) hev hfv

omit [Fintype V] in
private theorem endpoint_card_le (M : Finset (V × V)) : (vertices M).card ≤ 2 * M.card := by
  calc
    _ ≤ ∑ e ∈ M, (ends e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ ({e.2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ = _ := by simp
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
private theorem edge_count_le_cover (M : Finset (V × V)) (hM : IsMatching M)
    (C : Finset V) (hC : Covers C M) : M.card ≤ C.card := by
  let f := fun e : V × V => if e.1 ∈ C then e.1 else e.2
  have hends (e : V × V) : f e ∈ ends e := by
    by_cases he : e.1 ∈ C <;> simp [f, he, ends]
  apply Finset.card_le_card_of_injOn f
  · intro e he
    by_cases h : e.1 ∈ C
    · simp [f, h]
    · simpa [f, h] using (hC e he).resolve_left h
  · intro e he g hg ht
    exact own_edge hM he hg (hends e) (ht ▸ hends g)

private def outside (H M : Finset (V × V)) (e : V × V) : Finset V :=
  common H e.1 e.2 \ vertices M

private def chargeVertex (G : Finset (V × V)) (e : V × V) (z : V) : V :=
  if Adj G e.1 z then e.2 else e.1

omit [Fintype V] in
private theorem charge_vertex_ends (G : Finset (V × V)) (e : V × V) (z : V) :
    chargeVertex G e z ∈ ends e := by
  by_cases h : Adj G e.1 z <;> simp [chargeVertex, ends, h]

/-- Every matching edge and common neighbor outside its matching's endpoints charges a distinct deletion. -/
theorem deleted_of_matching (H G M : Finset (V × V)) (hG : Ordered G)
    (htriangle : TriangleFree G) (hcommon : CommonFloor H)
    (hMA : M ⊆ G \ H) (hM : IsMatching M) :
    (M.card : ℝ) * ((Fintype.card V : ℝ) / 80 - 2 * M.card) ≤ ((H \ G).card : ℝ) := by
  classical
  let records := M.sigma (outside H M)
  let charge := fun a : Σ _ : V × V, V => orderedEdge (chargeVertex G a.1 a.2) a.2
  have hcharge (e : V × V) (z : V) (he : e ∈ M) (hz : z ∈ outside H M e) :
      orderedEdge (chargeVertex G e z) z ∈ H \ G := by
    have heG := (Finset.mem_sdiff.mp (hMA he)).1
    have hg : Adj G e.1 e.2 := by
      rw [Adj, ordered_of_lt (hG e heG)]
      exact heG
    have hcn := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    by_cases h : Adj G e.1 z
    · rw [chargeVertex, ite_eq_left h]
      exact Finset.mem_sdiff.mpr ⟨hcn.2, htriangle _ _ _ hg h⟩
    · rw [chargeVertex, ite_eq_right h]
      exact Finset.mem_sdiff.mpr ⟨hcn.1, h⟩
  have hsize : records.card ≤ (H \ G).card := by
    apply Finset.card_le_card_of_injOn charge
    · rintro ⟨e, z⟩ hx
      exact hcharge e z (Finset.mem_sigma.mp hx).1 (Finset.mem_sigma.mp hx).2
    · rintro ⟨e, z⟩ hx ⟨f, t⟩ hy heq
      obtain ⟨he, hz⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hf, ht⟩ := Finset.mem_sigma.mp hy
      have hZ (g : V × V) (v : V) (hg : g ∈ M) :
          chargeVertex G g v ∈ vertices M :=
        Finset.mem_biUnion.mpr ⟨g, hg, charge_vertex_ends G g v⟩
      have hzout := (Finset.mem_sdiff.mp hz).2
      have htout := (Finset.mem_sdiff.mp ht).2
      have hh : ({chargeVertex G e z, z} : Finset V) = {chargeVertex G f t, t} := by
        have h := congrArg ends heq
        change ends (orderedEdge (chargeVertex G e z) z) =
          ends (orderedEdge (chargeVertex G f t) t) at h
        simpa only [ends_orderedEdge] using h
      have hzt : z = t := by
        have hm : z ∈ ({chargeVertex G f t, t} : Finset V) := hh ▸ Finset.mem_insert_of_mem (by simp)
        exact Finset.mem_singleton.mp
          ((Finset.mem_insert.mp hm).resolve_left (fun h => hzout (h ▸ hZ f t hf)))
      have huv : chargeVertex G e z = chargeVertex G f t := by
        have hm : chargeVertex G e z ∈ ({chargeVertex G f t, t} : Finset V) :=
          hh ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · have h' := Finset.mem_singleton.mp h
          exact (htout (h' ▸ hZ e z he)).elim
      have hef : e = f := own_edge hM he hf (charge_vertex_ends G e z)
        (huv.symm ▸ charge_vertex_ends G f t)
      subst f
      subst t
      rfl
  have hrow (e : V × V) (he : e ∈ M) :
      (Fintype.card V : ℝ) / 80 - 2 * M.card ≤ ((outside H M e).card : ℝ) := by
    have heg := Finset.mem_sdiff.mp (hMA he)
    have hlt := hG e heg.1
    have hn : ¬ Adj H e.1 e.2 := by
      rw [Adj, ordered_of_lt hlt, Prod.mk.eta]
      exact heg.2
    have hfloor := hcommon e.1 e.2 hlt.ne hn
    have hsum : (common H e.1 e.2).card ≤ (outside H M e).card + (vertices M).card := by
      rw [outside, Finset.card_sdiff_add_card]
      exact Finset.card_le_card Finset.subset_union_left
    have hc : ((vertices M).card : ℝ) ≤ 2 * (M.card : ℝ) := by exact_mod_cast endpoint_card_le M
    have hsum' : ((common H e.1 e.2).card : ℝ) ≤
        ((outside H M e).card : ℝ) + ((vertices M).card : ℝ) := by exact_mod_cast hsum
    linarith
  have hs := Finset.sum_le_sum (s := M) hrow
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hcast : ((records.card : ℕ) : ℝ) = ∑ e ∈ M, ((outside H M e).card : ℝ) := by
    simp only [records, Finset.card_sigma, Nat.cast_sum]
  rw [← hcast] at hs
  exact hs.trans (by exact_mod_cast hsize)


omit [Fintype V] in
private theorem maximal_matching (A : Finset (V × V)) :
    ∃ M, M ⊆ A ∧ IsMatching M ∧ Covers (vertices M) A := by
  classical
  let candidates := A.powerset.filter IsMatching
  have hnil : ∅ ∈ candidates := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      intro e he
      exact (Finset.notMem_empty _ he).elim⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hnil⟩
  obtain ⟨hma, hm⟩ := Finset.mem_filter.mp hM
  have hma := Finset.mem_powerset.mp hma
  refine ⟨M, hma, hm, ?_⟩
  intro e he
  by_contra! hn
  have hen : e ∉ M := fun hh => hn.1 (Finset.mem_biUnion.mpr ⟨e, hh, by simp [ends]⟩)
  have hde (g : V × V) (hg : g ∈ M) : Disjoint (ends e) (ends g) := by
    apply Finset.disjoint_left.mpr
    intro v hv hvg
    have hmem := Finset.mem_biUnion.mpr ⟨g, hg, hvg⟩
    rcases (show v = e.1 ∨ v = e.2 by simpa [ends] using hv) with h | h
    · exact hn.1 (h ▸ hmem)
    · exact hn.2 (h ▸ hmem)
  have hnew : insert e M ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨he, hma⟩), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hde b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hde a (by assumption)).symm
      · exact hm a ha b hb hab
  have := hmax _ hnew
  rw [Finset.card_insert_of_notMem hen] at this
  omega

omit [Fintype V] in
private theorem cover_degree (C : Finset V) (A : Finset (V × V)) (hC : Covers C A)
    (d : ℝ) (hdeg : ∀ v, ((incident A v).card : ℝ) ≤ d) :
    (A.card : ℝ) ≤ (C.card : ℝ) * d := by
  have hsub : A ⊆ C.biUnion (incident A) := by
    intro e he
    rcases hC e he with h | h
    · exact Finset.mem_biUnion.mpr ⟨e.1, h, Finset.mem_filter.mpr ⟨he, by simp [ends]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨e.2, h, Finset.mem_filter.mpr ⟨he, by simp [ends]⟩⟩
  have hcard : A.card ≤ ∑ v ∈ C, (incident A v).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ v ∈ C, ((incident A v).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _v ∈ C, d := Finset.sum_le_sum (fun v _ => hdeg v)
    _ = _ := by simp

/-- At these constants the deleted-edge credit pays for all added edges. -/
theorem added_paid_by_deleted (H G : Finset (V × V)) (hG : Ordered G)
    (htriangle : TriangleFree G) (hcommon : CommonFloor H)
    (C : Finset V) (hC : Covers C (G \ H))
    (hsize : (C.card : ℝ) ≤ (Fintype.card V : ℝ) / 12960)
    (hdeg : ∀ v, ((incident (G \ H) v).card : ℝ) ≤ (Fintype.card V : ℝ) / 12960) :
    ((G \ H).card : ℝ) ≤ ((H \ G).card : ℝ) / 80 := by
  obtain ⟨M, hMA, hM, hcover⟩ := maximal_matching (G \ H)
  let k : ℝ := M.card
  let N : ℝ := Fintype.card V
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk : k ≤ N / 12960 := le_trans (by
    dsimp [k]
    exact_mod_cast edge_count_le_cover M hM C (fun e he => hC e (hMA he))) hsize
  have hvertex : ((vertices M).card : ℝ) ≤ 2 * k := by
    dsimp [k]
    exact_mod_cast endpoint_card_le M
  have hadded := cover_degree (vertices M) (G \ H) hcover (N / 12960) hdeg
  have hupper := hadded.trans (mul_le_mul_of_nonneg_right hvertex (by dsimp [N]; positivity))
  have hdel := deleted_of_matching H G M hG htriangle hcommon hMA hM
  change k * (N / 80 - 2 * k) ≤ ((H \ G).card : ℝ) at hdel
  have hmul := mul_le_mul_of_nonneg_left hk hk0
  nlinarith only [hupper, hdel, hmul]

noncomputable def average {T : Type*} [Fintype T] (f : T → ℝ) : ℝ :=
  (∑ t, f t) / Fintype.card T

noncomputable def edgeAverage {T : Type*} [Fintype T] (f : T → V → ℝ) (e : V × V) : ℝ :=
  average (fun t => f t e.1 * f t e.2)

def FractionalHalf (x : V → ℝ) : Prop :=
  Feasible (fun _ => 1) x ((Fintype.card V : ℝ) / 2)

omit [LinearOrder V] [Fintype V] in
private theorem sum_edge_average {T : Type*} [Fintype T] (E : Finset (V × V)) (f : T → V → ℝ) :
    average (fun t => energy E (f t)) = ∑ e ∈ E, edgeAverage f e := by
  unfold average edgeAverage energy
  rw [Finset.sum_comm, Finset.sum_div]
  rfl

/-- Transfer a finite edge-uniform distribution on H to a fractional sparse half of G. -/
theorem fractional_transfer {T : Type*} [Fintype T] [Nonempty T]
    (H G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (hcommon : CommonFloor H) (C : Finset V) (hC : Covers C (G \ H))
    (hsize : (C.card : ℝ) ≤ (Fintype.card V : ℝ) / 12960)
    (hdeg : ∀ v, ((incident (G \ H) v).card : ℝ) ≤ (Fintype.card V : ℝ) / 12960)
    (f : T → V → ℝ) (hf : ∀ t, FractionalHalf (f t))
    (hmean : average (fun t => energy H (f t)) ≤ (Fintype.card V : ℝ)^2 / 50)
    (huniform : ∀ e ∈ H, 1 / 80 ≤ edgeAverage f e) :
    ∃ x, FractionalHalf x ∧ energy G x ≤ (Fintype.card V : ℝ)^2 / 50 := by
  classical
  have hcnt : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpaid := added_paid_by_deleted H G hG htriangle hcommon C hC hsize hdeg
  have hvariance (e : V × V) : edgeAverage f e ≤ 1 := by
    unfold edgeAverage average
    apply (div_le_iff₀ hcnt).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _t : T, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
        have h₁ := (hf t).1 e.1
        have h₂ := (hf t).1 e.2
        simpa using mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num : (0 : ℝ) ≤ 1)
      _ = _ := by simp
  have hadd : (∑ e ∈ G \ H, edgeAverage f e) ≤ ((G \ H).card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ G \ H, (1 : ℝ) := Finset.sum_le_sum fun e _ => hvariance e
      _ = _ := by simp
  have hdel : ((H \ G).card : ℝ) / 80 ≤ ∑ e ∈ H \ G, edgeAverage f e := by
    calc
      _ = ∑ _e ∈ H \ G, (1 / 80 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum fun e he => huniform e (Finset.mem_sdiff.mp he).1
  let I := H ∩ G
  have hh := Finset.sum_sdiff (f := edgeAverage f) (show I ⊆ H from Finset.inter_subset_left)
  have hg := Finset.sum_sdiff (f := edgeAverage f) (show I ⊆ G from Finset.inter_subset_right)
  have hIH : H \ I = H \ G := by ext e; simp [I]
  have hIG : G \ I = G \ H := by ext e; simp [I]
  rw [hIH] at hh
  rw [hIG] at hg
  rw [sum_edge_average] at hmean
  have hGmean : average (fun t => energy G (f t)) ≤ (Fintype.card V : ℝ)^2 / 50 := by
    rw [sum_edge_average]
    linarith
  have hex : ∃ t, energy G (f t) ≤ (Fintype.card V : ℝ)^2 / 50 := by
    by_contra! hn
    have hsum : (∑ _t : T, ((Fintype.card V : ℝ)^2 / 50)) < ∑ t, energy G (f t) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hn t)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    unfold average at hGmean
    have h := (div_le_iff₀ hcnt).mp hGmean
    linarith
  obtain ⟨t, ht⟩ := hex
  exact ⟨f t, hf t, ht⟩

def inducedEdges (G : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

/-- Kernel-checked floor rounding of a sparse fractional half in any ordered edge set. -/
theorem round_fractional_half (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < Fintype.card V)
    (x : V → ℝ) (hx : FractionalHalf x) (hcost : energy G x ≤ (Fintype.card V : ℝ)^2 / 50) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 50 := by
  let N := Fintype.card V
  let m := N / 2
  have : Nonempty V := Fintype.card_pos_iff.mp hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let y := fun v => x v / (N : ℝ)
  have hy : Feasible (fun _ : V => (1 : ℝ) / (N : ℝ)) y (1 / 2) := by
    constructor
    · intro v
      exact ⟨div_nonneg (hx.1 v).1 hNr.le, div_le_div_of_nonneg_right (hx.1 v).2 hNr.le⟩
    · change (∑ v, x v / (N : ℝ)) = _
      rw [← Finset.sum_div, hx.2]
      change (N : ℝ) / 2 / (N : ℝ) = 1 / 2
      field_simp [hNr.ne']
  have hloop : ∀ e ∈ G, e.1 ≠ e.2 := fun e he => (hG e he).ne
  obtain ⟨k, hk, hkm, hbound⟩ := round_blowup_half G hloop (fun _ : V => 1) N m (x := y) hN
    (by dsimp [m]; omega) (by simpa only [Nat.cast_one] using hy)
  have hycost : (N : ℝ)^2 * energy G y = energy G x := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [y]
    field_simp [hNr.ne']
  rw [hycost] at hbound
  let S := Finset.univ.filter (fun v => k v = 1)
  have h01 (v : V) : k v = 0 ∨ k v = 1 := by have := hk v; omega
  have hCard : S.card = ∑ v, k v := by
    calc
      _ = ∑ _v ∈ S, (1 : ℕ) := by simp
      _ = ∑ v, if k v = 1 then 1 else 0 := by simp [S]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rcases h01 v with h | h <;> simp [h]
  have hEdgeCard : ((inducedEdges G S).card : ℝ) = energy G (fun v => (k v : ℝ)) := by
    calc
      _ = ∑ _e ∈ inducedEdges G S, (1 : ℝ) := by simp
      _ = ∑ e ∈ G, if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by simp [inducedEdges]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rcases h01 e.1 with h₁ | h₁ <;> rcases h01 e.2 with h₂ | h₂ <;> simp [S, h₁, h₂]
  exact ⟨S, hCard.trans hkm, hEdgeCard.trans_le (hbound.trans hcost)⟩

/-- Finite-distribution transfer, with an actual floor-half as its conclusion. -/
theorem finite_transfer {T : Type*} [Fintype T] [Nonempty T] (hN : 0 < Fintype.card V)
    (H G : Finset (V × V)) (hG : Ordered G) (htriangle : TriangleFree G)
    (hcommon : CommonFloor H) (C : Finset V) (hC : Covers C (G \ H))
    (hsize : (C.card : ℝ) ≤ (Fintype.card V : ℝ) / 12960)
    (hdeg : ∀ v, ((incident (G \ H) v).card : ℝ) ≤ (Fintype.card V : ℝ) / 12960)
    (f : T → V → ℝ) (hf : ∀ t, FractionalHalf (f t))
    (hmean : average (fun t => energy H (f t)) ≤ (Fintype.card V : ℝ)^2 / 50)
    (huniform : ∀ e ∈ H, 1 / 80 ≤ edgeAverage f e) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 50 := by
  obtain ⟨x, hx, hcost⟩ :=
    fractional_transfer H G hG htriangle hcommon C hC hsize hdeg f hf hmean huniform
  exact round_fractional_half G hG hN x hx hcost

#print axioms deleted_of_matching
#print axioms added_paid_by_deleted
#print axioms fractional_transfer
#print axioms round_fractional_half
#print axioms finite_transfer

end Erdos128Research.Clebsch.Transfer
