import clebsch.FractionalFloorScale

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.FractionalFloorScale
open Erdos128Research.Clebsch.AdaptiveEndpointGain (slope slope_eq_bilinear energy_polynomial)
open Erdos128Research.Clebsch.TemplateCoverage (orderedEdge)

namespace Erdos128Research.Clebsch.StrictMarginEditTransfer

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

omit [Fintype V] in
/-- Only added edges can raise the energy of a fixed nonnegative selection. -/
theorem energy_edit_le (G H : Finset (V × V)) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    energy G f ≤ energy H f + energy (G \ H) f := by
  have hadd := Finset.sum_sdiff (s₁ := G ∩ H) (s₂ := G) (f := fun e : V × V => f e.1 * f e.2)
    Finset.inter_subset_left
  have he : G \ (G ∩ H) = G \ H := by ext; simp
  rw [he] at hadd
  have hab := Finset.sum_le_sum_of_subset_of_nonneg (s := G ∩ H) (t := H)
    (f := fun e : V × V => f e.1 * f e.2) Finset.inter_subset_right
    (fun e _ _ => mul_nonneg (hf e.1) (hf e.2))
  unfold energy
  linarith only [hadd,hab]

omit [Fintype V] in
theorem added_energy_le_card (G H : Finset (V × V)) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    energy (G \ H) f ≤ ((G \ H).card : ℝ) := by
  unfold energy
  calc
    _ ≤ ∑ _e ∈ G \ H, (1 : ℝ) := Finset.sum_le_sum fun e _ =>
      (mul_le_mul_of_nonneg_right (hf e.1).2 (hf e.2).1).trans (by simpa using (hf e.2).2)
    _ = _ := by simp

/-- A floor-half may be kept verbatim when its original margin covers
the number of added edges inside the chosen set. -/
theorem floor_witness_edit_local (G H : Finset (V × V)) (S : Finset V)
    (hS : S.card=N/2)
    (hcost : (inducedEdges H S).card + (inducedEdges (G \ H) S).card ≤ N^2/50) :
    ∃ T : Finset V, T.card=N/2 ∧ ((inducedEdges G T).card : ℝ) ≤ (N : ℝ)^2/50 := by
  have h := energy_edit_le G H (indicator S) (fun v => by unfold indicator; split <;> norm_num)
  change inside G S ≤ inside H S+inside (G \ H) S at h
  simp only [SmallOrderGreedy.inside_card] at h
  refine ⟨S,hS,?_⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<50)).2
  have hc' : 50*((inducedEdges H S).card + (inducedEdges (G \ H) S).card) ≤ N^2 := by omega
  have hc : (50:ℝ)*((inducedEdges H S).card + (inducedEdges (G \ H) S).card) ≤ (N:ℝ)^2 := by
    exact_mod_cast hc'
  linarith only [h,hc]

/-- The uniform added-edge budget is a sufficient margin for an integral floor-half. -/
theorem floor_witness_edit (G H : Finset (V × V)) (S : Finset V)
    (hS : S.card=N/2) (hcost : (inducedEdges H S).card + (G \ H).card ≤ N^2/50) :
    ∃ T : Finset V, T.card=N/2 ∧ ((inducedEdges G T).card : ℝ) ≤ (N : ℝ)^2/50 := by
  apply floor_witness_edit_local G H S hS
  have hc : (inducedEdges (G \ H) S).card ≤ (G \ H).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- The actual added energy is charged before scaling to the exact
floor size. This retains the odd-order saving and the integer cutoff. -/
theorem fractional_witness_edit_weighted (G H : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (f : V → ℝ) (hf : FractionalHalf f)
    (hcost : (2*((N/2 : ℕ) : ℝ)/(N : ℝ))^2*(energy H f+energy (G \ H) f) <
      ((N^2/50+1 : ℕ) : ℝ)) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  apply sparse_half_of_scaled_cost G hG hN f hf
  exact (mul_le_mul_of_nonneg_left (energy_edit_le G H f (fun v => (hf.1 v).1))
    (sq_nonneg _)).trans_lt hcost

/-- A sufficient budget in terms of the number of added edges.
Neither graph has to be triangle-free for the transfer step. -/
theorem fractional_witness_edit (G H : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (f : V → ℝ) (hf : FractionalHalf f)
    (hcost : (2*((N/2 : ℕ) : ℝ)/(N : ℝ))^2*(energy H f+((G \ H).card : ℝ)) <
      ((N^2/50+1 : ℕ) : ℝ)) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  apply fractional_witness_edit_weighted G H hG hN f hf
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (added_energy_le_card G H f hf.1) _)
    (sq_nonneg _)).trans_lt hcost

private def orientAt (D : Finset V) (e : V × V) : V × V :=
  if e.1 ∈ D then e else e.swap

omit [Fintype V] in
private theorem orient_sorted (D : Finset V) (e : V × V) (h : e.1 < e.2) :
    orderedEdge (orientAt D e).1 (orientAt D e).2 = e := by
  unfold orientAt
  split
  · exact ordered_of_lt h
  · exact (ordered_swap e.2 e.1).trans (ordered_of_lt h)

/-- Additions incident to displaced labels are charged by the selected
mass on those labels, times the whole selected mass. Each edge is charged
to one endpoint even when both endpoints are displaced. -/
theorem covered_energy_le_mass (E : Finset (V × V)) (hE : Ordered E)
    (D : Finset V) (hD : Covers D E) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    energy E f ≤ (∑ v ∈ D, f v) * (∑ v, f v) := by
  have hInj : Set.InjOn (orientAt D) (↑E : Set (V × V)) := by
    intro e he e' he' h
    have hh := congrArg (fun e : V × V => orderedEdge e.1 e.2) h
    rwa [orient_sorted D e (hE e he),orient_sorted D e' (hE e' he')] at hh
  have hsub : E.image (orientAt D) ⊆ D ×ˢ (Finset.univ : Finset V) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product]
    refine ⟨?_,Finset.mem_univ _⟩
    unfold orientAt
    split
    · assumption
    · exact (hD e he).resolve_left (by assumption)
  have hcharge : (∑ e ∈ E.image (orientAt D), f e.1*f e.2)=energy E f := by
    rw [Finset.sum_image hInj]
    unfold energy
    apply Finset.sum_congr rfl
    intro e _
    unfold orientAt
    split
    · rfl
    · exact mul_comm _ _
  rw [← hcharge]
  calc
    _ ≤ ∑ e ∈ D ×ˢ (Finset.univ : Finset V), f e.1*f e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => mul_nonneg (hf e.1) (hf e.2))
    _ = _ := by rw [Finset.sum_product]; simp only [← Finset.mul_sum,← Finset.sum_mul]

/-- When discrepancies touch a small set of vertices, the exact transfer
pays for its selected mass rather than the number of all edited pairs. -/
theorem fractional_witness_edit_cover (G H : Finset (V × V)) (hG : Ordered G) (hN : 0 < N)
    (D : Finset V) (hD : Covers D (G \ H)) (f : V → ℝ) (hf : FractionalHalf f)
    (hcost : (2*((N/2 : ℕ) : ℝ)/(N : ℝ))^2*
      (energy H f+(N : ℝ)/2*(∑ v ∈ D, f v)) < ((N^2/50+1 : ℕ) : ℝ)) :
    ∃ S : Finset V, S.card=N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  apply fractional_witness_edit_weighted G H hG hN f hf
  have he := covered_energy_le_mass (G \ H) (ordered_sdiff G H hG) D hD f
    (fun v => (hf.1 v).1)
  rw [hf.2,mul_comm] at he
  exact (mul_le_mul_of_nonneg_left (add_le_add_right he _) (sq_nonneg _)).trans_lt hcost

/-- Mass removed by changing capacities, equal to half the L1 change
when the total capacity stays fixed. -/
noncomputable def capacityLoss (a b : V → ℝ) : ℝ :=
  ∑ v, max (a v-b v) 0

omit [LinearOrder V] in
theorem capacityLoss_eq_tv (a b : V → ℝ) (hm : (∑ v, a v)=(∑ v,b v)) :
    capacityLoss a b=(1/2)*∑ v, |a v-b v| := by
  have hpt (v : V) : max (a v-b v) 0=((a v-b v)+|a v-b v|)/2 := by
    by_cases h : 0 ≤ a v-b v
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · have h' : a v-b v ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right h',abs_of_nonpos h']; ring
  unfold capacityLoss
  simp_rw [hpt]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hm,sub_self,zero_add]
  ring

private theorem slope_le_mass (G : Finset (V × V)) (hG : Ordered G) (y z : V → ℝ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ v, 0 ≤ z v) :
    slope G y z ≤ (∑ v,y v)*(∑ v,z v) := by
  rw [slope_eq_bilinear G hG]
  unfold bilinear
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  unfold edgeIndicator
  split <;> simp [mul_nonneg (hy u) (hz v)]

private theorem energy_le_mass_sq (G : Finset (V × V)) (hG : Ordered G) (z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v) : energy G z ≤ (∑ v,z v)^2/2 := by
  have hs : slope G z z = 2*energy G z := by
    rw [slope_eq_bilinear G hG,twice_energy G hG]
  have h := slope_le_mass G hG z z hz hz
  rw [hs,← pow_two] at h
  linarith only [h]

/-- With equal total capacity, clip a feasible fractional half and fill
the lost mass along the remaining capacities. If l units were clipped,
the energy increase is at most l(N−l)/2. -/
theorem capacity_transfer_exact (G : Finset (V × V)) (hG : Ordered G)
    (a b x : V → ℝ) (n : ℝ) (hn : 0<n) (hb : ∀ v,0≤b v)
    (hbt : (∑ v,b v)=n) (hx : Feasible a x (n/2)) :
    let l := (∑ v, (x v - min (x v) (b v)))
    ∃ y : V → ℝ, Feasible b y (n/2) ∧ 0≤l ∧ l≤capacityLoss a b ∧ l≤n/2 ∧
      energy G y≤energy G x+l*(n-l)/2 := by
  let c := fun v => min (x v) (b v)
  let C := ∑ v,c v
  let l := n/2-C
  let t := l/(n-C)
  let z := fun v => t*(b v-c v)
  let y := fun v => c v+z v
  have hc (v : V) : 0≤c v := le_min (hx.1 v).1 (hb v)
  have hcx (v : V) : c v≤x v := min_le_left _ _
  have hcb (v : V) : c v≤b v := min_le_right _ _
  have hC : 0≤C := Finset.sum_nonneg (fun v _ => hc v)
  have hC' : C≤n/2 := (Finset.sum_le_sum (fun v _ => hcx v)).trans_eq hx.2
  have hl : 0≤l := sub_nonneg.mpr hC'
  have hln : l≤n/2 := by dsimp [l]; linarith only [hC]
  have hden : 0<n-C := by linarith only [hC',hn]
  have ht : 0≤t := div_nonneg hl hden.le
  have ht' : t≤1 := (div_le_one hden).mpr (by dsimp [l]; linarith only [hn])
  have hz (v : V) : 0≤z v := mul_nonneg ht (sub_nonneg.mpr (hcb v))
  have hz' (v : V) : z v≤b v-c v :=
    mul_le_of_le_one_left (sub_nonneg.mpr (hcb v)) ht'
  have hs : (∑ v,z v)=l := by
    simp only [z,← Finset.mul_sum,Finset.sum_sub_distrib,hbt]
    change (l/(n-C))*(n-C)=l
    exact (div_mul_cancel₀ _ hden.ne')
  have hy : Feasible b y (n/2) := by
    constructor
    · intro v
      exact ⟨add_nonneg (hc v) (hz v),by dsimp [y]; linarith only [hz' v]⟩
    · simp only [y,Finset.sum_add_distrib,hs]
      change C+l=n/2
      dsimp [l]; ring
  have hl_eq : (∑ v, (x v-min (x v) (b v)))=l := by
    simp only [Finset.sum_sub_distrib,hx.2,l,C,c]
  have hbound : l≤capacityLoss a b := by
    rw [←hl_eq,capacityLoss]
    apply Finset.sum_le_sum
    intro v _
    by_cases h : x v≤b v
    · rw [min_eq_left h,sub_self]
      exact le_max_right _ _
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      exact (sub_le_sub_right (hx.1 v).2 _).trans (le_max_left _ _)
  have hcE : energy G c≤energy G x := by
    unfold energy
    exact Finset.sum_le_sum (fun e _ => mul_le_mul (hcx e.1) (hcx e.2) (hc e.2) (hx.1 e.1).1)
  have he := energy_polynomial G c z 1
  have he' : energy G y=energy G c+slope G c z+energy G z := by
    simpa only [y,one_mul,one_pow] using he
  have hq := energy_le_mass_sq G hG z hz
  have hm := slope_le_mass G hG c z hc hz
  rw [hs] at hq hm
  refine ⟨y,hy,?_,?_,?_,?_⟩
  · simpa only [hl_eq] using hl
  · simpa only [hl_eq] using hbound
  · simpa only [hl_eq] using hln
  · rw [hl_eq]
    change slope G c z≤C*l at hm
    dsimp [l] at *
    nlinarith only [he',hq,hm,hcE]

/-- Equal-total capacity perturbations consume at most half the total
capacity times the total variation in the margin. -/
theorem capacity_transfer (G : Finset (V × V)) (hG : Ordered G)
    (a b x : V → ℝ) (n : ℝ) (hn : 0<n) (hb : ∀ v,0≤b v)
    (hbt : (∑ v,b v)=n) (hx : Feasible a x (n/2)) :
    ∃ y : V → ℝ, Feasible b y (n/2) ∧ energy G y≤energy G x+(n/2)*capacityLoss a b := by
  obtain ⟨y,hy,hl,hbnd,_,hE⟩ := capacity_transfer_exact G hG a b x n hn hb hbt hx
  refine ⟨y,hy,?_⟩
  let l := ∑ v, (x v-min (x v) (b v))
  have hmul := mul_le_mul_of_nonneg_left hbnd (show 0≤n/2 by positivity)
  have hsq : 0≤l^2 := sq_nonneg _
  change _≤_+l*(n-l)/2 at hE
  change l≤_ at hbnd
  nlinarith only [hE,hmul,hsq]

/-- Sharper equal-total transfer, using the clipped-mass ceiling and
the quadratic cost of the refill. -/
theorem capacity_transfer_quadratic (G : Finset (V × V)) (hG : Ordered G)
    (a b x : V → ℝ) (n : ℝ) (hn : 0<n) (hb : ∀ v,0≤b v)
    (hbt : (∑ v,b v)=n) (hx : Feasible a x (n/2)) :
    let d := min (capacityLoss a b) (n/2)
    ∃ y : V → ℝ, Feasible b y (n/2) ∧ energy G y≤energy G x+d*(n-d)/2 := by
  obtain ⟨y,hy,_,hbnd,hn',hE⟩ := capacity_transfer_exact G hG a b x n hn hb hbt hx
  let l := ∑ v, (x v-min (x v) (b v))
  let d := min (capacityLoss a b) (n/2)
  have hld : l≤d := le_min hbnd hn'
  have hdn : d≤n/2 := min_le_right _ _
  have hmult := mul_nonneg (sub_nonneg.mpr hld) (show 0≤n-d-l by linarith only [hld,hdn])
  change energy G y≤energy G x+l*(n-l)/2 at hE
  refine ⟨y,hy,?_⟩
  change energy G y≤energy G x+d*(n-d)/2
  nlinarith only [hE,hmult]

/-- An unequal integer-capacity blowup inherits a strict fractional
margin from a reference half at the same total mass. The output gives the
exact selected cardinalities of its fibers. -/
theorem capacity_floor_of_margin (G : Finset (V × V)) (hG : Ordered G)
    (a x : V → ℝ) (b : V → ℕ) (n : ℕ) (hn : 0<n)
    (hbt : (∑ v,b v)=n) (hx : Feasible a x ((n:ℝ)/2))
    (hcost : let d := min (capacityLoss a (fun v => (b v : ℝ))) ((n:ℝ)/2)
      (2*((n/2 : ℕ) : ℝ)/(n:ℝ))^2*(energy G x+d*((n:ℝ)-d)/2) <
        ((n^2/50+1 : ℕ) : ℝ)) :
    ∃ k : V → ℕ, (∀ v,k v≤b v) ∧ (∑ v,k v)=n/2 ∧
      energy G (fun v => (k v : ℝ))≤(n:ℝ)^2/50 := by
  classical
  have hNR : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := min (capacityLoss a (fun v => (b v : ℝ))) ((n:ℝ)/2)
  let s := 2*((n/2 : ℕ) : ℝ)/(n:ℝ)
  have hs0 : 0≤s := by dsimp [s]; positivity
  have hs1 : s≤1 := by
    apply (div_le_one hNR).2
    exact_mod_cast (show 2*(n/2)≤n by omega)
  have hbt' : (∑ v,(b v:ℝ))=n := by exact_mod_cast hbt
  have : Nonempty V := by
    by_contra! he
    rw [Finset.univ_eq_empty_iff.mpr he,Finset.sum_empty] at hbt
    omega
  obtain ⟨y,hy,hey⟩ := capacity_transfer_quadratic G hG a
    (fun v => (b v : ℝ)) x n hNR (fun _ => by positivity) hbt' hx
  let z := fun v => s*y v
  have hz : Feasible (fun v => (b v : ℝ)) z (n/2 : ℕ) := by
    constructor
    · intro v
      exact ⟨mul_nonneg hs0 (hy.1 v).1,
        (mul_le_of_le_one_left (hy.1 v).1 hs1).trans (hy.1 v).2⟩
    · simp only [z,← Finset.mul_sum,hy.2,s]
      field_simp
  have hloop : ∀ e ∈ G, e.1 ≠ e.2 := fun e he => (hG e he).ne
  obtain ⟨k,hcap,hmass,hk⟩ := integral_saturate G hloop b (n/2) hz
  have hsE : energy G z=s^2*energy G y := by
    unfold energy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by dsimp [z]; ring
  have htotal : energy G (fun v => (k v : ℝ))<((n^2/50+1 : ℕ) : ℝ) := by
    change s^2*(energy G x+d*((n:ℝ)-d)/2)<_ at hcost
    rw [hsE] at hk
    exact (hk.trans (mul_le_mul_of_nonneg_left hey (sq_nonneg s))).trans_lt hcost
  let count := ∑ e ∈ G, k e.1*k e.2
  have hcount : energy G (fun v => (k v : ℝ))=(count : ℝ) := by simp [energy,count]
  rw [hcount] at htotal
  have hnat : count<n^2/50+1 := by exact_mod_cast htotal
  have hle : 50*count≤n^2 := by omega
  refine ⟨k,hcap,hmass,?_⟩
  rw [hcount]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<50)).2
  rw [mul_comm]
  exact_mod_cast hle

/-- An addition between two unchanged labels is impossible when both
graphs obey the same label template. -/
theorem label_changes_cover_edits {L : Type*} [DecidableEq L] (G H : Finset (V × V))
    (old new : V → L) (R : L → L → Prop)
    (hG : ∀ e ∈ G, R (new e.1) (new e.2))
    (hH : ∀ e ∈ G, R (old e.1) (old e.2) → e ∈ H) :
    Covers (Finset.univ.filter (fun v => new v≠old v)) (G \ H) := by
  intro e he
  have h := Finset.mem_sdiff.mp he
  by_contra! hn
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hn
  exact h.2 (hH e h.1 (by simpa only [hn.1,hn.2] using hG e h.1))

/-- Capacity perturbations and edge additions can both be charged to
the strict quotient margin, at the same total order and either parity. -/
theorem capacity_and_edit_floor_of_margin (G H : Finset (V × V)) (hG : Ordered G)
    (a x : V → ℝ) (b : V → ℕ) (n : ℕ) (hn : 0<n)
    (hbt : (∑ v,b v)=n) (hx : Feasible a x ((n:ℝ)/2))
    (hcost : let d := min (capacityLoss a (fun v => (b v : ℝ))) ((n:ℝ)/2)
      (2*((n/2 : ℕ) : ℝ)/(n:ℝ))^2*(energy H x+energy (G \ H) x+d*((n:ℝ)-d)/2) <
        ((n^2/50+1 : ℕ) : ℝ)) :
    ∃ k : V → ℕ, (∀ v,k v≤b v) ∧ (∑ v,k v)=n/2 ∧
      energy G (fun v => (k v : ℝ))≤(n:ℝ)^2/50 := by
  apply capacity_floor_of_margin G hG a x b n hn hbt hx
  let d := min (capacityLoss a (fun v => (b v : ℝ))) ((n:ℝ)/2)
  change _^2*(energy G x+d*((n:ℝ)-d)/2)<_
  change _^2*(energy H x+energy (G \ H) x+d*((n:ℝ)-d)/2)<_ at hcost
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_left (energy_edit_le G H x (fun v => (hx.1 v).1)) _) (sq_nonneg _)).trans_lt hcost

end Erdos128Research.Clebsch.StrictMarginEditTransfer
