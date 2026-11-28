import clebsch.FiveBlock
import clebsch.TwoPoolCompletion

open scoped BigOperators
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier

namespace Erdos128Research.Clebsch.EndpointPoolCompletion

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem union_cost (G : Finset (V × V)) (hG : Ordered G)
    (K T : Finset V) (hd : Disjoint K T) (hi : Independent G T) :
    ((inducedEdges G (K ∪ T)).card : ℝ) = (inducedEdges G K).card + cross G K T := by
  have hsel : selection K T ∅ 0 = indicator (K ∪ T) := by
    funext v
    by_cases h : v ∈ K
    · have hn := Finset.disjoint_left.mp hd h
      simp [selection, indicator, h, hn]
    · by_cases ht : v ∈ T <;> simp [selection, indicator, h, ht]
  have he := selection_energy G hG K T ∅ 0
  rw [hsel, ← inside, inside_independent G hG T hi] at he
  simpa [SmallOrderGreedy.inside_card] using he

/-- For a fixed full part and a single independent partial pool, choose the
cheapest vertices. This optimizes the actual retained edge count. -/
theorem cheapest_completion (G : Finset (V × V)) (hG : Ordered G)
    (K P : Finset V) (hd : Disjoint K P) (hi : Independent G P)
    (t : ℕ) (ht : t ≤ P.card) :
    ∃ T ⊆ P, T.card = t ∧
      (K ∪ T).card = K.card + t ∧
      (∀ U ⊆ P, U.card = t → (inducedEdges G (K ∪ T)).card ≤ (inducedEdges G (K ∪ U)).card) ∧
      ((inducedEdges G (K ∪ T)).card : ℝ) ≤
        (inducedEdges G K).card + (t : ℝ) / P.card * cross G K P := by
  obtain ⟨T, hTP, hT, hbest⟩ :=
    TrimmingCriterion.exists_maximum_deletion P t ht (fun v => -degreeInto G K v)
  obtain ⟨U, hUP, hU, hmean⟩ := FiniteSubsetMean.exists_subset_sum_le P t ht (degreeInto G K)
  have hmin (W : Finset V) (hWP : W ⊆ P) (hW : W.card = t) : cross G K T ≤ cross G K W := by
    unfold cross
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hbest W hWP hW
  have hcost (W : Finset V) (hWP : W ⊆ P) :
      ((inducedEdges G (K ∪ W)).card : ℝ) = (inducedEdges G K).card + cross G K W :=
    union_cost G hG K W (hd.mono_right hWP) (fun a ha b hb => hi a (hWP ha) b (hWP hb))
  refine ⟨T,hTP,hT,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint (hd.mono_right hTP), hT]
  · intro W hWP hW
    have hc := add_le_add (le_refl ((inducedEdges G K).card : ℝ)) (hmin W hWP hW)
    rw [← hcost T hTP, ← hcost W hWP] at hc
    exact_mod_cast hc
  · rw [hcost T hTP]
    exact add_le_add (le_refl _) ((hmin U hUP hU).trans hmean)

noncomputable def quotaWeight {I : Type*} (label : V → Option I) (S : Finset V) (v : V) : ℝ :=
  match label v with
  | none => indicator S v
  | some _ => 1

private theorem sum_indicator (S : Finset V) : (∑ v, indicator S v) = (S.card : ℝ) := by
  classical
  unfold indicator
  rw [← Finset.sum_filter]
  simp

/-- Any feasible block-uniform selection with a fixed seed has a no-costlier
endpoint certificate. Full and unused pools stay exactly full or unused;
only the split pool is optimized by individual boundary prices. -/
theorem exists_endpoint_certificate {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : Finset (V × V)) (hG : Ordered G)
    (label : V → Option I) (hblocks : FiveBlock.IndependentBlocks G label)
    (S : Finset V) (hS : ∀ v ∈ S, label v = none)
    (f : I → ℝ) (hf : FiveBlock.UnitFractions f) (m : ℕ)
    (hm : (∑ v, FiveBlock.lift label (quotaWeight label S) f 1 v) = (m : ℝ)) :
    ∃ (i : I) (K T : Finset V),
      S ⊆ K ∧ T ⊆ Finset.univ.filter (fun v => label v = some i) ∧
      Disjoint K (Finset.univ.filter (fun v => label v = some i)) ∧
      (∀ j, j ≠ i → (∀ v, label v = some j → v ∈ K) ∨
        (∀ v, label v = some j → v ∉ K)) ∧
      (∀ v ∈ K, v ∈ S ∨ label v ≠ none) ∧
      (K ∪ T).card = m ∧
      ((inducedEdges G (K ∪ T)).card : ℝ) ≤
        energy G (FiveBlock.lift label (quotaWeight label S) f 1) := by
  classical
  let w := quotaWeight label S
  have hw (v : V) : 0 ≤ w v := by
    cases h : label v <;> simp [w, quotaWeight, h, indicator]; split <;> norm_num
  have hfeas : Feasible w (FiveBlock.lift label w f 1) (m : ℝ) := by
    refine ⟨?_,hm⟩
    intro v
    cases h : label v with
    | none => simpa [FiveBlock.lift,h] using hw v
    | some j => simpa [FiveBlock.lift,w,quotaWeight,h] using hf j
  obtain ⟨g,hg,hgm,hQ,hcard⟩ :=
    FiveBlock.saturate_blocks G label w f 1 (m : ℝ) hw hf (by norm_num) hfeas hblocks
  obtain ⟨i,hi⟩ := FiveBlock.exists_split g hg hcard
  let K := Finset.univ.filter (fun v => v ∈ S ∨ ∃ j, label v = some j ∧ j ≠ i ∧ g j = 1)
  let P := Finset.univ.filter (fun v => label v = some i)
  have hSK : S ⊆ K := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩
  have hKP : Disjoint K P := by
    apply Finset.disjoint_left.mpr
    intro v hv hvP
    have hl := (Finset.mem_filter.mp hvP).2
    rcases (Finset.mem_filter.mp hv).2 with hs | ⟨j,hj,hji,_⟩
    · simp [hS v hs] at hl
    · exact hji (Option.some.inj (hj.symm.trans hl))
  have hPi : Independent G P := by
    intro a ha b hb hab
    have hla := (Finset.mem_filter.mp ha).2
    have hlb := (Finset.mem_filter.mp hb).2
    rcases lt_or_gt_of_ne (OrderedGraphTransport.adj_ne hG hab) with h | h
    · have he : (a,b) ∈ G := by rwa [Adj, ordered_of_lt h] at hab
      exact hblocks (a,b) he i ⟨hla,hlb⟩
    · have hba := (OrderedGraphTransport.adj_symm G a b).mp hab
      have he : (b,a) ∈ G := by rwa [Adj, ordered_of_lt h] at hba
      exact hblocks (b,a) he i ⟨hlb,hla⟩
  have hsel : FiveBlock.lift label w g 1 = selection K ∅ P (g i) := by
    funext v
    cases hl : label v with
    | none => simp [FiveBlock.lift, w, quotaWeight, hl, selection, indicator, K, P]
    | some j =>
      have hv : v ∉ S := fun hs => by simp [hS v hs] at hl
      by_cases hji : j = i
      · subst j
        simp [FiveBlock.lift, w, quotaWeight, hl, selection, indicator, K, P, hv]
      · rcases hi j hji with hz | ho
        · simp [FiveBlock.lift, w, quotaWeight, hl, selection, indicator, K, P, hv, hji, hz]
        · simp [FiveBlock.lift, w, quotaWeight, hl, selection, indicator, K, P, hv, hji, ho]
  have hmass := hgm.2
  rw [hsel] at hmass
  simp only [selection, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator, Finset.card_empty,
    Nat.cast_zero, add_zero] at hmass
  have hmw : (K.card : ℝ) + g i * P.card = m := hmass
  have hgm0 := (hg i).1
  have hgm1 := mul_le_of_le_one_left (show (0 : ℝ) ≤ P.card by positivity) (hg i).2
  have hk : K.card ≤ m := by
    have hp := mul_nonneg hgm0 (show (0 : ℝ) ≤ P.card by positivity)
    exact_mod_cast (show (K.card : ℝ) ≤ m by linarith only [hmw,hp])
  let t := m-K.card
  have htm : K.card + t = m := by dsimp [t]; omega
  have htr : (t : ℝ) = g i * P.card := by
    have ht' : (K.card : ℝ) + t = m := by exact_mod_cast htm
    linarith only [ht',hmw]
  have htp : t ≤ P.card := by exact_mod_cast (htr.trans_le hgm1)
  obtain ⟨T,hT,hTc,hTK,_,hcost⟩ := cheapest_completion G hG K P hKP hPi t htp
  refine ⟨i,K,T,hSK,hT,hKP,?_,?_,hTK.trans htm,?_⟩
  · intro j hji
    rcases hi j hji with hz | ho
    · right
      intro v hl hvK
      rcases (Finset.mem_filter.mp hvK).2 with hs | ⟨k,hk,_,hko⟩
      · simp [hS v hs] at hl
      · have hkj := Option.some.inj (hk.symm.trans hl)
        simp [hkj,hz] at hko
    · exact Or.inl fun v hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨j,hl,hji,ho⟩⟩
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with hs | ⟨j,hj,_,_⟩
    · exact Or.inl hs
    · exact Or.inr (by simp [hj])
  · have hselQ := selection_energy G hG K ∅ P (g i)
    rw [inside_independent G hG P hPi] at hselQ
    have hzeroI : inside G (∅ : Finset V) = 0 := by simp [SmallOrderGreedy.inside_card, inducedEdges]
    have hzeroR : cross G K ∅ = 0 := by simp [cross]
    have hzeroL : cross G (∅ : Finset V) P = 0 := by simp [cross,degreeInto]
    rw [hzeroI,hzeroR,hzeroL,SmallOrderGreedy.inside_card] at hselQ
    simp only [mul_zero, add_zero] at hselQ
    rw [hsel, hselQ] at hQ
    by_cases hp : P.card = 0
    · have he : P = ∅ := Finset.card_eq_zero.mp hp
      have hcut : cross G K P = 0 := by simp [he,cross]
      rw [hcut,mul_zero,add_zero] at hcost hQ
      exact hcost.trans hQ
    · rw [htr, mul_div_cancel_right₀ _ (by exact_mod_cast hp)] at hcost
      exact hcost.trans hQ

end Erdos128Research.Clebsch.EndpointPoolCompletion
