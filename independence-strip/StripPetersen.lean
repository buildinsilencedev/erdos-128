import StripMixed

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume

namespace QuotientPairing

variable {W : GraphonI} {A : Set I}

/-- A numbering and compatible binary profiles for the three balanced pairs. -/
structure ThreePairModel (P : QuotientPairing W A) where
  index : Fin 3 ≃ P.Index
  row : Fin 3 → BinaryAnchorRow
  row_mass : ∀ i, (∫ z in A, (row i).val z ∂μ) = 1/5
  positive_profile : ∀ i, (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (P.side (index i,true) ×ˢ A)] fun p => (row i).val p.2
  negative_profile : ∀ i, (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (P.side (index i,false) ×ˢ A)] fun p => (row i).complement.val p.2
  side_mass : ∀ i b, scaledMass (P.side (index i,b)) = 1
  free_null : μ (exteriorZero W A) = 0

namespace ThreePairModel

variable {P : QuotientPairing W A}

theorem exists_model (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hfree : P.freeMass = 0) (hcard : Nat.card P.Index = 3)
    (hm : ∀ i, P.largeMass i = 1 ∧ P.smallMass i = 1) :
    Nonempty (ThreePairModel P) := by
  classical
  letI : Finite P.Index := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI := Fintype.ofFinite P.Index
  have h : Fintype.card P.Index = 3 := by rwa [← Nat.card_eq_fintype_card]
  let e := (Fintype.equivFinOfCardEq h).symm
  have hr (i : Fin 3) := P.side_anchor_profile (e i,true) hb
  choose f hfm hft hff using hr
  refine ⟨⟨e,f,hfm,hft,hff,?_,?_⟩⟩
  · intro i b
    cases b
    · exact (hm (e i)).2
    · exact (hm (e i)).1
  · unfold freeMass at hfree
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    linarith only [hfree]

def side (M : ThreePairModel P) (i : Fin 3) (b : Bool) : Set I := P.side (M.index i,b)

def cutSet (M : ThreePairModel P) (i : Fin 3) (b : Bool) : Set I :=
  zeros (orientedRow (M.row i) b) A

theorem cut_subset (M : ThreePairModel P) (i : Fin 3) (b : Bool) : M.cutSet i b ⊆ A :=
  inter_subset_left

theorem cut_measurable (M : ThreePairModel P) (i : Fin 3) (b : Bool) :
    MeasurableSet (M.cutSet i b) :=
  measurable_zeros (orientedRow (M.row i) b) P.measurable

theorem cut_mass (M : ThreePairModel P) (i : Fin 3) (b : Bool) :
    scaledMass (M.cutSet i b) = 2 :=
  row_cut_mass (M.row i) P.measurable P.mass (M.row_mass i) b

theorem cut_flip (M : ThreePairModel P) (i : Fin 3) (b : Bool) :
    M.cutSet i (!b) = A \ M.cutSet i b :=
  opposite_zero_sets (M.row i) A b

theorem profile (M : ThreePairModel P) (i : Fin 3) (b : Bool) :
    (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (M.side i b ×ˢ A)]
        fun p => (orientedRow (M.row i) b).val p.2 := by
  cases b
  · exact M.negative_profile i
  · exact M.positive_profile i

private theorem side_disjoint_index (M : ThreePairModel P) {i j : Fin 3} {b c : Bool}
    (h : (i,b) ≠ (j,c)) : Disjoint (M.side i b) (M.side j c) :=
  P.side_disjoint fun he => h (Prod.ext (M.index.injective (congrArg Prod.fst he)) (congrArg (fun p : P.Index × Bool => p.2) he))

/-- Exact mass and unordered energy for an anchor selection and one full
side from each of the three pairs. -/
theorem selection (M : ThreePairModel P) (s : Fin 3 → Bool) {B : Set I}
    (hB : MeasurableSet B) (hBA : B ⊆ A) :
    let E := B ∪ ⋃ i : Fin 3, M.side i (s i)
    MeasurableSet E ∧ scaledMass E = scaledMass B + 3 ∧
    100 * qSet (exteriorCompletion W A P.measurable) E =
      ∑ i : Fin 3, scaledMass (B \ M.cutSet i (s i)) := by
  let U := exteriorCompletion W A P.measurable
  let D := ⋃ i : Fin 3, M.side i (s i)
  have hm (i : Fin 3) := P.measurable_side (M.index i,s i)
  have hd : Pairwise (fun i j => Disjoint (M.side i (s i)) (M.side j (s j))) :=
    fun _ _ h => M.side_disjoint_index (fun hh => h (congrArg Prod.fst hh))
  have hD : MeasurableSet D := MeasurableSet.iUnion hm
  have hDa : D ⊆ Aᶜ := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (P.side_subset_exterior (M.index i,s i) hi).1
  have hBD : Disjoint B D := Set.disjoint_left.mpr fun _ hb hd' => hDa hd' (hBA hb)
  have hDm : scaledMass D = 3 := by
    unfold scaledMass
    rw [measureReal_iUnion_fintype hd hm, Finset.mul_sum]
    change (∑ i : Fin 3, scaledMass (M.side i (s i))) = 3
    simp only [side,M.side_mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  refine ⟨hB.union hD,?_,?_⟩
  · change scaledMass (B ∪ D) = _
    rw [mass_union hBD hD,hDm]
  have h₀ : qSet U B = 0 := (graphon_indicator_energy_zero_iff U B hB).mpr
    (ae_mono (Measure.restrict_mono_set _ (prod_mono hBA hBA))
      (exteriorCompletion_anchor_independent W A P.measurable))
  have h₁ : qSet U D = 0 := by
    rw [P.exterior_energy D hD hDa]
    have hprod (k : P.Index) :
        μ.real (P.side (k,true) ∩ D) * μ.real (P.side (k,false) ∩ D) = 0 := by
      let j := M.index.symm k
      have hj : M.index j = k := M.index.apply_symm_apply k
      have he : P.side (k,!(s j)) ∩ D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hx'⟩
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
        have hn : (k,!(s j)) ≠ (M.index i,s i) := by
          intro he
          have he' : j = i := M.index.injective (hj.trans (congrArg Prod.fst he))
          have he'' := congrArg Prod.snd he
          change (!(s j)) = s i at he''
          rw [← he'] at he''
          cases hs : s j <;> simp [hs] at he''
        exact Set.disjoint_left.mp (P.side_disjoint hn) hx hi
      cases hs : s j with
      | false => simp only [hs,Bool.not_false] at he; rw [he,measureReal_empty,zero_mul]
      | true => simp only [hs,Bool.not_true] at he; rw [he,measureReal_empty,mul_zero]
    simp only [hprod,tsum_zero]
  have hcross (i : Fin 3) :
      100 * cut U (M.side i (s i)) B = scaledMass (B\M.cutSet i (s i)) := by
    unfold cut
    have h := ae_mono (Measure.restrict_mono_set _
      (prod_mono (subset_rfl : M.side i (s i) ⊆ M.side i (s i)) hBA)) (M.profile i (s i))
    have h' : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (M.side i (s i) ×ˢ B)]
        (fun p : I × I => (orientedRow (M.row i) (s i)).val p.2) := h
    rw [integral_congr_ae h',← Measure.prod_restrict,integral_fun_snd]
    simp only [measureReal_restrict_apply_univ,smul_eq_mul,
      row_integral_eq_mass _ P.measurable hB hBA]
    have hm := M.side_mass i (s i)
    change scaledMass (M.side i (s i)) = 1 at hm
    unfold scaledMass at hm ⊢
    have he : μ.real (M.side i (s i)) = 1/10 := by linarith only [hm]
    rw [he]
    change 100 * ((1/10 : ℝ) * μ.real (B\M.cutSet i (s i))) = 10 * μ.real (B\M.cutSet i (s i))
    ring
  have hsplit : cut U D B = ∑ i : Fin 3, cut U (M.side i (s i)) B := by
    unfold cut
    change (∫ p in (⋃ i : Fin 3, M.side i (s i)) ×ˢ B, U.toAEEqFun p ∂μ.prod μ) = _
    rw [iUnion_prod_const]
    exact integral_iUnion_fintype (fun i => (hm i).prod hB)
      (fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd h) hx.1 hy.1)
      (fun i => rect_int U (M.side i (s i)) B)
  have hu : qSet U (B∪D) = qSet U B + cut U D B + qSet U D :=
    sq_cost_union U hB hD hBD
  change 100 * qSet U (B∪D) = _
  rw [hu,h₀,h₁,zero_add,add_zero,hsplit,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hcross i)

theorem selection_budget (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (s : Fin 3 → Bool) {B : Set I} (hB : MeasurableSet B) (hBA : B ⊆ A)
    (hm : scaledMass B = 2) :
    2 ≤ ∑ i : Fin 3, scaledMass (B \ M.cutSet i (s i)) := by
  obtain ⟨hE,he,hcost⟩ := M.selection s hB hBA
  rw [hm] at he
  let E := B ∪ ⋃ i : Fin 3, M.side i (s i)
  have hmass : μ.real E = 1/2 := by change 10 * μ.real E = 2+3 at he; linarith only [he]
  have hf : kernelHalf μ (E.indicator (fun _ => (1:ℝ))) := by
    refine ⟨measurable_const.indicator hE,?_,?_⟩
    · intro x
      by_cases hx : x ∈ E <;> simp [hx]
    · rw [integral_indicator_const _ hE]
      simpa [E,one_div] using hmass
  have h := halfInf_le_energy (exteriorCompletion W A P.measurable) hf
  change _ ≤ qSet (exteriorCompletion W A P.measurable) E at h
  rw [hβ] at h
  linarith only [h,hcost]


private theorem two_prices (M : ThreePairModel P) {B : Set I} (hBA : B ⊆ A)
    (i : Fin 3) (b : Bool) :
    scaledMass (B \ M.cutSet i b) + scaledMass (B \ M.cutSet i (!b)) = scaledMass B := by
  rw [M.cut_flip]
  have hs : B \ (A \ M.cutSet i b) = B ∩ M.cutSet i b := by
    ext x
    exact ⟨fun h => ⟨h.1,by by_contra hh; exact h.2 ⟨hBA h.1,hh⟩⟩,
      fun h => ⟨h.1,fun hh => hh.2 h.2⟩⟩
  rw [hs,add_comm]
  exact mass_inter_add_sdiff B (M.cut_measurable i b)

/-- Under equality every intersection of two distinct cut halves has
mass one in the rescaled units. -/
theorem equal_intersections (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    {i j : Fin 3} (hij : i ≠ j) (b c : Bool) :
    scaledMass (M.cutSet i b ∩ M.cutSet j c) = 1 := by
  classical
  let B := M.cutSet i b
  let price (j : Fin 3) (c : Bool) := scaledMass (B \ M.cutSet j c)
  have hchoose (j : Fin 3) : ∃ c : Bool, price j c ≤ 1 := by
    by_cases hc : price j true ≤ 1
    · exact ⟨true,hc⟩
    · have h := M.two_prices (M.cut_subset i b) j true
      change price j true + price j false = scaledMass B at h
      exact ⟨false,by linarith only [h,lt_of_not_ge hc,M.cut_mass i b]⟩
  choose cheap hcheap using hchoose
  have lower (d : Bool) : 1 ≤ price j d := by
    by_contra! hh
    let s (k : Fin 3) := if k = i then b else if k = j then d else cheap k
    have hsi : s i = b := by simp [s]
    have hsj : s j = d := by simp [s,hij.symm]
    let cap (k : Fin 3) : ℝ := if k = i then 0 else 1
    have hle (k : Fin 3) : price k (s k) ≤ cap k := by
      by_cases hk : k = i
      · subst k
        simp [cap,price,B,hsi,scaledMass]
      · by_cases hk' : k = j
        · subst k
          simpa only [cap,if_neg hij.symm,hsj] using (le_of_lt hh)
        · simpa only [s,cap,if_neg hk,if_neg hk'] using hcheap k
    have hlt : price j (s j) < cap j := by simpa only [cap,if_neg hij.symm,hsj] using hh
    have hSum : (∑ k, price k (s k)) < ∑ k, cap k :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨j,Finset.mem_univ _,hlt⟩
    have hcap : (∑ k, cap k) = 2 := by
      have he (k : Fin 3) : cap k = 1 - (if k = i then 1 else 0) := by
        by_cases h : k = i <;> simp [cap,h]
      simp_rw [he]
      rw [Finset.sum_sub_distrib]
      simp
      norm_num
    rw [hcap] at hSum
    have hB := M.selection_budget hβ s (M.cut_measurable i b) (M.cut_subset i b) (M.cut_mass i b)
    exact hSum.not_ge hB
  have hprices := M.two_prices (M.cut_subset i b) j c
  have hm := mass_inter_add_sdiff B (M.cut_measurable j c)
  change price j c + price j (!c) = scaledMass B at hprices
  change scaledMass (B ∩ M.cutSet j c) + price j c = scaledMass B at hm
  linarith only [hprices,hm,lower c,lower (!c),M.cut_mass i b]

/-- Use all eight assignments of the three anchor cuts. -/
abbrev Bits := Bool × Bool × Bool

def bit (s : Bits) (i : Fin 3) : Bool := (![s.1,s.2.1,s.2.2] : Fin 3 → Bool) i

def flip (s : Bits) (i : Fin 3) : Bits :=
  (if i = 0 then !s.1 else s.1, if i = 1 then !s.2.1 else s.2.1,
    if i = 2 then !s.2.2 else s.2.2)

theorem bit_flip (s : Bits) (i j : Fin 3) :
    bit (flip s i) j = if i = j then !(bit s j) else bit s j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem bits_injective : Function.Injective bit := by
  intro s t h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

def atom (M : ThreePairModel P) (s : Bits) : Set I := ⋂ i : Fin 3, M.cutSet i (bit s i)

theorem atom_subset (M : ThreePairModel P) (s : Bits) (i : Fin 3) :
    M.atom s ⊆ M.cutSet i (bit s i) := iInter_subset _ _

theorem atom_measurable (M : ThreePairModel P) (s : Bits) : MeasurableSet (M.atom s) :=
  MeasurableSet.iInter fun i => M.cut_measurable i (bit s i)

theorem atom_disjoint (M : ThreePairModel P) : Pairwise (fun s t => Disjoint (M.atom s) (M.atom t)) := by
  intro s t hne
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply hne
  apply bits_injective
  funext i
  by_contra hh
  have he : bit t i = !(bit s i) := by
    cases h₁ : bit s i <;> cases h₂ : bit t i <;> simp_all
  have hx := M.atom_subset t i ht
  rw [he,M.cut_flip] at hx
  exact hx.2 (M.atom_subset s i hs)

private theorem atom_subset_anchor (M : ThreePairModel P) (s : Bits) : M.atom s ⊆ A :=
  (M.atom_subset s 0).trans (M.cut_subset _ _)

theorem atoms_cover (M : ThreePairModel P) : (⋃ s, M.atom s) = A := by
  classical
  apply subset_antisymm
  · exact iUnion_subset M.atom_subset_anchor
  · intro x hx
    let b (i : Fin 3) : Bool := if x ∈ M.cutSet i true then true else false
    let s : Bits := (b 0,b 1,b 2)
    have h (i : Fin 3) : bit s i = b i := by fin_cases i <;> rfl
    apply mem_iUnion.mpr
    refine ⟨s,mem_iInter.mpr fun i => ?_⟩
    rw [h]
    by_cases hc : x ∈ M.cutSet i true
    · simpa [b,hc]
    · have he : M.cutSet i false = A \ M.cutSet i true := M.cut_flip i true
      simpa [b,hc,he] using (show x ∈ A \ M.cutSet i true from ⟨hx,hc⟩)

private theorem bool_flip_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide


/-- Across each edge of the Boolean cube, the two atom masses sum to one. -/
theorem atom_mass_flip (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (s : Bits) (i : Fin 3) :
    scaledMass (M.atom s) + scaledMass (M.atom (flip s i)) = 1 := by
  let j := i+1
  let k := i+2
  have h₁ : i ≠ j := by fin_cases i <;> decide
  have h₂ : i ≠ k := by fin_cases i <;> decide
  have h₃ : j ≠ k := by fin_cases i <;> decide
  have hcases (l : Fin 3) : l = i ∨ l = j ∨ l = k := by fin_cases i <;> fin_cases l <;> decide
  have he : M.atom s ∪ M.atom (flip s i) =
      M.cutSet j (bit s j) ∩ M.cutSet k (bit s k) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨M.atom_subset s j hx,M.atom_subset s k hx⟩
      · have hJ := M.atom_subset (flip s i) j hx
        have hK := M.atom_subset (flip s i) k hx
        rw [bit_flip,if_neg h₁] at hJ
        rw [bit_flip,if_neg h₂] at hK
        exact ⟨hJ,hK⟩
    · intro hx
      by_cases h : x ∈ M.cutSet i (bit s i)
      · exact Or.inl (mem_iInter.mpr fun l => by
          rcases hcases l with h' | h' | h'
          · rwa [h']
          · rw [h']; exact hx.1
          · rw [h']; exact hx.2)
      · have ha : x ∈ A := M.cut_subset j (bit s j) hx.1
        apply Or.inr
        apply mem_iInter.mpr
        intro l
        rw [bit_flip]
        rcases hcases l with h' | h' | h'
        · subst l
          rw [if_pos rfl,M.cut_flip]
          exact ⟨ha,h⟩
        · rw [h',if_neg h₁]; exact hx.1
        · rw [h',if_neg h₂]; exact hx.2
  have hne : s ≠ flip s i := by
    intro hh
    have h := congrFun (congrArg bit hh) i
    rw [bit_flip,if_pos rfl] at h
    exact bool_flip_ne (bit s i) h.symm
  rw [← mass_union (M.atom_disjoint hne) (M.atom_measurable _), he]
  exact M.equal_intersections hβ h₃ _ _



private theorem flip_ne (s : Bits) (i : Fin 3) : flip s i ≠ s := by
  intro h
  have he : bit (flip s i) i = bit s i := congrArg (fun x => bit x i) h
  exact bool_flip_ne (bit s i) (by simpa [bit_flip] using he)

private theorem flips_ne (s : Bits) {i j : Fin 3} (h : i ≠ j) : flip s i ≠ flip s j := by
  intro he
  have hb : bit (flip s i) i = bit (flip s j) i := congrArg (fun x => bit x i) he
  exact bool_flip_ne (bit s i) (by simpa [bit_flip,h.symm] using hb)

/-- A positive atom of mass at most one half gives a strict half: take
it for free and the same quota from each of its three neighboring atoms. -/
theorem no_small_positive_atom (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (s : Bits) (hp : 0 < scaledMass (M.atom s))
    (hle : scaledMass (M.atom s) ≤ 1/2) : False := by
  let r := scaledMass (M.atom s)
  let t : ℝ := (2-r)/3
  have htn : 0 ≤ t := by dsimp [t]; linarith only [hle]
  have hfit (i : Fin 3) : t ≤ scaledMass (M.atom (flip s i)) := by
    have h := M.atom_mass_flip hβ s i
    dsimp [t,r]
    linarith only [h,hle]
  have hD (i : Fin 3) := carve_scaled (M.atom_measurable (flip s i)) htn (hfit i)
  choose D hDs hDm hDmass using hD
  let B := M.atom s ∪ ⋃ i : Fin 3, D i
  have hB : MeasurableSet B := (M.atom_measurable s).union (MeasurableSet.iUnion hDm)
  have hBA : B ⊆ A := union_subset (M.atom_subset_anchor s)
    (iUnion_subset fun i => (hDs i).trans (M.atom_subset_anchor (flip s i)))
  have hpair : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j h =>
    (M.atom_disjoint (flips_ne s h)).mono (hDs i) (hDs j)
  have hd : Disjoint (M.atom s) (⋃ i, D i) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (M.atom_disjoint (flip_ne s i).symm) hx (hDs i hi)
  have hsum : scaledMass (⋃ i, D i) = 3*t := by
    unfold scaledMass
    rw [measureReal_iUnion_fintype hpair hDm,Finset.mul_sum]
    change (∑ i, scaledMass (D i)) = _
    simp only [hDmass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hm : scaledMass B = 2 := by
    change scaledMass (M.atom s ∪ ⋃ i, D i) = _
    rw [mass_union hd (MeasurableSet.iUnion hDm),hsum]
    dsimp [t,r]
    ring
  have hdiff (i : Fin 3) : B \ M.cutSet i (bit s i) = D i := by
    ext x
    constructor
    · rintro ⟨hx | hx,hn⟩
      · exact (hn (M.atom_subset s i hx)).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        by_cases he : j = i
        · rwa [he] at hj
        · have hh := M.atom_subset (flip s j) i (hDs j hj)
          rw [bit_flip,if_neg he] at hh
          exact (hn hh).elim
    · intro hx
      have hh := M.atom_subset (flip s i) i (hDs i hx)
      rw [bit_flip,if_pos rfl,M.cut_flip] at hh
      exact ⟨Or.inr (mem_iUnion.mpr ⟨i,hx⟩),hh.2⟩
  have he := M.selection_budget hβ (bit s) hB hBA hm
  simp only [hdiff,hDmass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  dsimp [t,r] at he
  linarith only [he,hp]

/-- Every anchor atom has scaled mass zero or one. -/
theorem atom_mass_endpoint (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (s : Bits) : scaledMass (M.atom s) = 0 ∨ scaledMass (M.atom s) = 1 := by
  by_cases h₀ : scaledMass (M.atom s) = 0
  · exact Or.inl h₀
  right
  by_contra h₁
  have hf := M.atom_mass_flip hβ s 0
  have hp : 0 < scaledMass (M.atom s) := lt_of_le_of_ne (mass_nonneg _) (Ne.symm h₀)
  have hp' : 0 < scaledMass (M.atom (flip s 0)) := by
    apply lt_of_le_of_ne (mass_nonneg _)
    intro he
    exact h₁ (by linarith only [hf,he])
  by_cases h : scaledMass (M.atom s) ≤ 1/2
  · exact M.no_small_positive_atom hβ s hp h
  · exact M.no_small_positive_atom hβ (flip s 0) hp' (by linarith only [hf,lt_of_not_ge h])


def parity (s : Bits) : Bool := xor s.1 (xor s.2.1 s.2.2)

theorem atom_mass_parity (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    (s : Bits) :
    scaledMass (M.atom s) = if parity s then 1-scaledMass (M.atom (false,false,false))
      else scaledMass (M.atom (false,false,false)) := by
  let m (a b c : Bool) := scaledMass (M.atom (a,b,c))
  have h100 : m false false false + m true false false = 1 := M.atom_mass_flip hβ (false,false,false) 0
  have h010 : m false false false + m false true false = 1 := M.atom_mass_flip hβ (false,false,false) 1
  have h001 : m false false false + m false false true = 1 := M.atom_mass_flip hβ (false,false,false) 2
  have h110 : m true false false + m true true false = 1 := M.atom_mass_flip hβ (true,false,false) 1
  have h101 : m true false false + m true false true = 1 := M.atom_mass_flip hβ (true,false,false) 2
  have h011 : m false true false + m false true true = 1 := M.atom_mass_flip hβ (false,true,false) 2
  have h111 : m true true false + m true true true = 1 := M.atom_mass_flip hβ (true,true,false) 2
  obtain ⟨b,c,d⟩ := s
  change m b c d = if parity (b,c,d) then 1-m false false false else m false false false
  cases b <;> cases c <;> cases d <;> simp [parity] <;>
    linarith only [h100,h010,h001,h110,h101,h011,h111]

/-- An orientation change is needed only when the positive atoms have odd parity. -/
def orientBits (p : Bool) (s : Bits) : Bits := if p then flip s 0 else s

def orientSide (p : Bool) (i : Fin 3) (b : Bool) : Bool :=
  if p ∧ i = 0 then !b else b

theorem orientBits_involutive (p : Bool) (s : Bits) :
    orientBits p (orientBits p s) = s := by
  obtain ⟨b,c,d⟩ := s
  cases p <;> cases b <;> rfl

theorem orientSide_involutive (p : Bool) (i : Fin 3) (b : Bool) :
    orientSide p i (orientSide p i b) = b := by
  cases p <;> fin_cases i <;> cases b <;> rfl

theorem orient_incidence (p : Bool) (s : Bits) (i : Fin 3) (b : Bool) :
    (bit (orientBits p s) i ≠ orientSide p i b) ↔ bit s i ≠ b := by
  cases p <;> fin_cases i <;> simp [orientBits,orientSide,bit_flip]

theorem exists_positive_even_orientation (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    ∃ p : Bool, ∀ s : Bits,
      scaledMass (M.atom (orientBits p s)) = if parity s then 0 else 1 := by
  rcases M.atom_mass_endpoint hβ (false,false,false) with h | h
  · refine ⟨true,fun s => ?_⟩
    rw [M.atom_mass_parity hβ,h]
    obtain ⟨b,c,d⟩ := s
    cases b <;> cases c <;> cases d <;> norm_num [parity,orientBits,flip]
  · refine ⟨false,fun s => ?_⟩
    rw [M.atom_mass_parity hβ,h]
    obtain ⟨b,c,d⟩ := s
    cases b <;> cases c <;> cases d <;> norm_num [parity,orientBits,flip]

def evenBits : Fin 4 → Bits :=
  ![(false,false,false),(false,true,true),(true,false,true),(true,true,false)]

theorem evenBits_injective : Function.Injective evenBits := by decide

theorem parity_evenBits (i : Fin 4) : parity (evenBits i) = false := by fin_cases i <;> decide

theorem evenBits_range : ∀ s : Bits, parity s = false ↔ ∃ i, evenBits i = s := by decide

/-- The four surviving anchor atoms have original measure one tenth. -/
theorem four_anchor_cells (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    ∃ p : Bool, (∀ i : Fin 4, μ.real (M.atom (orientBits p (evenBits i))) = 1/10) ∧
      ∀ᵐ x ∂μ.restrict A, x ∈ ⋃ i : Fin 4, M.atom (orientBits p (evenBits i)) := by
  obtain ⟨p,hp⟩ := M.exists_positive_even_orientation hβ
  refine ⟨p,?_,?_⟩
  · intro i
    have h := hp (evenBits i)
    rw [parity_evenBits] at h
    unfold scaledMass at h
    norm_num at h
    linarith only [h]
  have hNull (s : Bits) : ∀ᵐ x ∂μ.restrict A, x ∈ M.atom (orientBits p s) → parity s = false := by
    cases he : parity s
    · exact Eventually.of_forall fun _ _ => rfl
    · have h := hp s
      rw [he] at h
      have hn : μ (M.atom (orientBits p s)) = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
        unfold scaledMass at h
        norm_num at h
        linarith only [h]
      have hnot : ∀ᵐ x ∂μ, x ∉ M.atom (orientBits p s) :=
        by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn
      exact (ae_restrict_of_ae hnot).mono fun _ hn hm => (hn hm).elim
  filter_upwards [ae_all_iff.mpr hNull,ae_restrict_mem P.measurable] with x hx ha
  have hs : x ∈ ⋃ s, M.atom s := by rw [M.atoms_cover]; exact ha
  obtain ⟨s,hs⟩ := mem_iUnion.mp hs
  let s' := orientBits p s
  have hor : orientBits p s' = s := orientBits_involutive p s
  have hc := (evenBits_range s').1 (hx s' (hor.symm ▸ hs))
  obtain ⟨i,hi⟩ := hc
  exact mem_iUnion.mpr ⟨i,by rwa [hi,hor]⟩


/-- Anchor–exterior block adjacency is determined by the cut bit. -/
theorem side_atom_block (M : ThreePairModel P) (i : Fin 3) (b : Bool) (s : Bits) :
    (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (M.side i b ×ˢ M.atom s)]
        fun _ => if bit s i = b then (0:ℝ) else 1 := by
  let f := orientedRow (M.row i) b
  have h := ae_mono (Measure.restrict_mono_set _
    (prod_mono subset_rfl (M.atom_subset_anchor s))) (M.profile i b)
  have h' : (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (M.side i b ×ˢ M.atom s)] fun p : I × I => f.val p.2 := h
  filter_upwards [h',ae_restrict_mem ((P.measurable_side (M.index i,b)).prod (M.atom_measurable s))] with p hp hm
  have he := M.atom_subset s i hm.2
  rw [hp]
  by_cases hb : bit s i = b
  · rw [hb] at he
    exact he.2.trans (if_pos hb).symm
  · have hflip : bit s i = !b := by
      cases he : bit s i <;> cases b <;> simp_all
    rw [hflip,M.cut_flip] at he
    rw [if_neg hb]
    exact (f.binary_val p.2).resolve_left (fun hzero => he.2 ⟨he.1,hzero⟩)

/-- The six exterior cells have just the three matched rectangles. -/
theorem side_side_block (M : ThreePairModel P) (i j : Fin 3) (b c : Bool) :
    (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (M.side i b ×ˢ M.side j c)]
        fun _ => if i = j ∧ b ≠ c then (1:ℝ) else 0 := by
  let ν := (μ.prod μ).restrict (M.side i b ×ˢ M.side j c)
  filter_upwards [ae_restrict_of_ae (exteriorCompletion_ae W A P.measurable),
    ae_restrict_of_ae P.ae_rectangles,
    ae_restrict_mem ((P.measurable_side (M.index i,b)).prod (P.measurable_side (M.index j,c)))]
    with p hp hr hm
  have hmem {a d : P.Index × Bool} {x : I} (hx : x ∈ P.side a) (hy : x ∈ P.side d) : a = d := by
    by_contra hh
    exact Set.disjoint_left.mp (P.side_disjoint hh) hx hy
  have he : p ∈ completionEdges W A ↔ i = j ∧ b ≠ c := by
    constructor
    · intro h
      have hrect := exterior_completion_edge W A (P.side_subset_exterior (M.index i,b) hm.1).1
        (P.side_subset_exterior (M.index j,c) hm.2).1 h
      obtain ⟨a,ha,ha'⟩ := mem_iUnion.mp ((Iff.of_eq hr).mp hrect)
      have eq1 := hmem ha hm.1
      have eq2 := hmem ha' hm.2
      obtain ⟨k,d⟩ := a
      change (k,d) = (M.index i,b) at eq1
      cases eq1
      have eq3 : M.index i = M.index j := congrArg Prod.fst eq2
      have eq4 : (!b) = c := congrArg Prod.snd eq2
      exact ⟨M.index.injective eq3,fun he => bool_flip_ne b (eq4.trans he.symm)⟩
    · rintro ⟨rfl,h⟩
      have he' : c = !b := by cases b <;> cases c <;> simp_all
      exact Or.inl ((Iff.of_eq hr).mpr (mem_iUnion.mpr ⟨(M.index i,b),hm.1,he' ▸ hm.2⟩))
  rw [hp]
  by_cases h : i = j ∧ b ≠ c
  · rw [indicator_of_mem (he.mpr h),if_pos h]
  · rw [indicator_of_notMem (fun hh => h (he.mp hh)),if_neg h]

end ThreePairModel

open ThreePairModel

/-- The combinatorial description of the four anchor cells and six sides. -/
abbrev PetersenBlock := Fin 4 ⊕ (Fin 3 × Bool)

abbrev PetersenLabel := {s : Finset (Fin 5) // s.card = 2}

def blockEdge : PetersenBlock → PetersenBlock → Bool
  | .inl _, .inl _ => false
  | .inl a, .inr (i,b) => bit (evenBits a) i != b
  | .inr (i,b), .inl a => bit (evenBits a) i != b
  | .inr (i,b), .inr (j,c) => (i == j) && (b != c)

def labelSet : PetersenBlock → Finset (Fin 5)
  | .inl a => ![{0,1},{0,2},{0,3},{0,4}] a
  | .inr (i,false) => ![{1,2},{1,3},{1,4}] i
  | .inr (i,true) => ![{3,4},{2,4},{2,3}] i

def blockLabel (a : PetersenBlock) : PetersenLabel :=
  ⟨labelSet a,(show ∀ a, (labelSet a).card = 2 by decide) a⟩

theorem blockLabel_bijective : Function.Bijective blockLabel :=
  ⟨by decide,by decide⟩

/-- A finite certificate for the explicit Petersen labels. -/
theorem blockLabel_disjoint : ∀ a b : PetersenBlock,
    Disjoint (blockLabel a).val (blockLabel b).val ↔ blockEdge a b = true := by decide

/-- A balanced measurable partition whose labels are the two-subsets of
five points, with edges on disjoint labels. -/
def BalancedPetersen (U : GraphonI) : Prop :=
  ∃ cells : PetersenLabel → Set I,
    (∀ a, MeasurableSet (cells a)) ∧
    Pairwise (fun a b => Disjoint (cells a) (cells b)) ∧
    (∀ᵐ x ∂μ, x ∈ ⋃ a, cells a) ∧
    (∀ a, μ.real (cells a) = 1/10) ∧
    ∀ a b, U.toAEEqFun =ᵐ[(μ.prod μ).restrict (cells a ×ˢ cells b)]
      fun _ => if Disjoint a.val b.val then (1:ℝ) else 0


private theorem orientSide_injective (p : Bool) (i : Fin 3) :
    Function.Injective (orientSide p i) := by
  intro b c h
  have he := congrArg (orientSide p i) h
  rwa [orientSide_involutive,orientSide_involutive] at he

variable {P : QuotientPairing W A}

theorem ThreePairModel.balanced_petersen (M : ThreePairModel P)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    BalancedPetersen (exteriorCompletion W A P.measurable) := by
  classical
  let U := exteriorCompletion W A P.measurable
  obtain ⟨p,hm,hae⟩ := M.four_anchor_cells hβ
  let B (i : Fin 4) := M.atom (orientBits p (evenBits i))
  let D (i : Fin 3) (b : Bool) := M.side i (orientSide p i b)
  let cells : PetersenBlock → Set I
    | .inl i => B i
    | .inr (i,b) => D i b
  have hB (i : Fin 4) : MeasurableSet (B i) := M.atom_measurable _
  have hBA (i : Fin 4) : B i ⊆ A := M.atom_subset_anchor _
  have hD (i : Fin 3) (b : Bool) : MeasurableSet (D i b) := P.measurable_side _
  have hDA (i : Fin 3) (b : Bool) : D i b ⊆ Aᶜ :=
    (P.side_subset_exterior _).trans sdiff_subset
  have hmeas (a : PetersenBlock) : MeasurableSet (cells a) := by
    rcases a with i | ⟨i,b⟩
    · exact hB i
    · exact hD i b
  have hmass (a : PetersenBlock) : μ.real (cells a) = 1/10 := by
    rcases a with i | ⟨i,b⟩
    · exact hm i
    · have he := M.side_mass i (orientSide p i b)
      change μ.real (D i b) = _
      change 10 * μ.real (D i b) = 1 at he
      linarith only [he]
  have hd : Pairwise (fun a b => Disjoint (cells a) (cells b)) := by
    intro a d hne
    rcases a with i | ⟨i,b⟩ <;> rcases d with j | ⟨j,c⟩
    · apply M.atom_disjoint
      intro h
      apply hne
      apply congrArg Sum.inl
      apply evenBits_injective
      have he := congrArg (orientBits p) h
      rwa [orientBits_involutive,orientBits_involutive] at he
    · exact Set.disjoint_left.mpr fun x hx hy => hDA j c hy (hBA i hx)
    · exact Set.disjoint_left.mpr fun x hx hy => hDA i b hx (hBA j hy)
    · apply M.side_disjoint_index
      intro he
      have heq : i = j := congrArg Prod.fst he
      subst j
      exact hne (congrArg (fun t => Sum.inr (i,t))
        (orientSide_injective p i (congrArg Prod.snd he)))
  have hC : ∀ᵐ x ∂μ, x ∉ exteriorZero W A := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using M.free_null
  rw [ae_restrict_iff' P.measurable] at hae
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ a, cells a := by
    filter_upwards [hae,hC,P.ae_union_side] with x ha hxc hx
    by_cases hax : x ∈ A
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (ha hax)
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨⟨k,b⟩,hk⟩ := mem_iUnion.mp ((Iff.of_eq hx).mpr ⟨hax,hxc⟩)
      let i := M.index.symm k
      have hi : M.index i = k := M.index.apply_symm_apply k
      refine mem_iUnion.mpr ⟨Sum.inr (i,orientSide p i b),?_⟩
      change x ∈ P.side (M.index i,orientSide p i (orientSide p i b))
      rwa [hi,orientSide_involutive]
  have hcross (a : Fin 4) (i : Fin 3) (b : Bool) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (D i b ×ˢ B a)]
        fun _ => if bit (evenBits a) i != b then (1:ℝ) else 0 := by
    have he := M.side_atom_block i (orientSide p i b) (orientBits p (evenBits a))
    change U.toAEEqFun =ᵐ[(μ.prod μ).restrict (D i b ×ˢ B a)] _ at he
    by_cases h : bit (evenBits a) i = b
    · have h' : bit (orientBits p (evenBits a)) i = orientSide p i b := by
        by_contra hne
        exact ((orient_incidence p (evenBits a) i b).mp hne) h
      simpa [h,h'] using he
    · have h' := (orient_incidence p (evenBits a) i b).mpr h
      simpa [h,h'] using he
  have hblocks (a d : PetersenBlock) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (cells a ×ˢ cells d)]
        fun _ => if blockEdge a d then (1:ℝ) else 0 := by
    rcases a with i | ⟨i,b⟩ <;> rcases d with j | ⟨j,c⟩
    · have he := ae_mono (Measure.restrict_mono_set _ (prod_mono (hBA i) (hBA j)))
        (exteriorCompletion_anchor_independent W A P.measurable)
      exact he
    · have h := ae_block_swap U (hD j c) (hB i) (hcross i j c)
      by_cases he : bit (evenBits i) j = c
      · simpa [cells,blockEdge,he] using h
      · simpa [cells,blockEdge,he] using h
    · exact hcross j i b
    · have h := M.side_side_block i j (orientSide p i b) (orientSide p j c)
      change U.toAEEqFun =ᵐ[(μ.prod μ).restrict (D i b ×ˢ D j c)] _ at h
      by_cases he : i = j
      · subst j
        by_cases hb : b = c
        · subst c
          simpa [blockEdge,cells] using h
        · have hc : orientSide p i b ≠ orientSide p i c :=
            fun he => hb (orientSide_injective p i he)
          simpa [blockEdge,cells,hb,hc] using h
      · simpa [blockEdge,cells,he] using h
  let e := Equiv.ofBijective blockLabel blockLabel_bijective
  refine ⟨fun a => cells (e.symm a),fun a => hmeas _,?_,?_,fun a => hmass _,?_⟩
  · intro a b hn
    exact hd (fun he => hn (e.symm.injective he))
  · filter_upwards [hcover] with x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e a,by rwa [e.symm_apply_apply]⟩
  · intro a b
    have he : Disjoint a.val b.val ↔ blockEdge (e.symm a) (e.symm b) = true := by
      have ha := e.apply_symm_apply a
      have hb := e.apply_symm_apply b
      change blockLabel (e.symm a) = a at ha
      change blockLabel (e.symm b) = b at hb
      have h := blockLabel_disjoint (e.symm a) (e.symm b)
      rwa [ha,hb] at h
    simpa only [he] using hblocks (e.symm a) (e.symm b)

/-- The completed equality quotient is a balanced C5 or balanced Petersen. -/
theorem completed_quotient_dichotomy (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    BalancedPentagon (exteriorCompletion W A P.measurable) ∨
      BalancedPetersen (exteriorCompletion W A P.measurable) := by
  rcases P.pentagon_or_three_pairs hb hα hβ with h | ⟨hf,hc,hm⟩
  · exact Or.inl h
  · obtain ⟨M⟩ := ThreePairModel.exists_model P hb hf hc hm
    exact Or.inr (M.balanced_petersen hβ)

/-- Direct interface from a binary boundary graphon and a maximum measurable
anchor to the classified completed kernel. -/
theorem boundary_completed_dichotomy (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hm : μ.real A = 2/5)
    (hind : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0) :
    let U := exteriorCompletion W A hA
    (∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ U.toAEEqFun p) ∧
      (BalancedPentagon U ∨ BalancedPetersen U) := by
  let P := QuotientPairing.atBoundary W ht hb hα hβ A hA hm hind
  obtain ⟨hle,_,_,_,ha,he⟩ := exteriorCompletion_boundary W ht hb hα hβ A hA hm hind
  exact ⟨hle,P.completed_quotient_dichotomy hb ha he⟩

end QuotientPairing
end Erdos128StripCompactness
