import InsertionOverlap
noncomputable section
namespace Slots
open Insertion AstraA Finset Classical
variable {V : Type*} [Fintype V]
theorem routeCap (E : V → V → Prop) (r c : V → ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hm : M r = M c)
    (hall : ∀ X Y : Finset V, (∀ i ∈ X, ∀ j ∈ Y, ¬ E i j) →
      (∑ i ∈ X, r i) + (∑ j ∈ Y, c j) ≤ M r) :
    ∃ P : V → V → ℝ, (∀ i j, 0 ≤ P i j ∧ (¬ E i j → P i j = 0)) ∧
      (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) := by
  let U := fun i j => if E i j then M r else 0
  have hU : ∀ i j, 0 ≤ U i j := by
    intro i j
    unfold U
    split
    · exact M0 hr
    · exact le_rfl
  have hcut : ∀ X Y : Finset V, (∑ i ∈ X, r i) + (∑ j ∈ Y, c j) - M r
      ≤ Astra.rect U X Y - Astra.rect (fun _ _ => (0:ℝ)) Xᶜ Yᶜ := by
    intro X Y
    simp only [Astra.rect,sum_const_zero,sub_zero]
    by_cases h : ∀ i ∈ X, ∀ j ∈ Y, ¬ E i j
    · exact (sub_nonpos.mpr (hall _ _ h)).trans
        (sum_nonneg fun i _ => sum_nonneg fun j _ => hU i j)
    push Not at h
    obtain ⟨i,hi,j,hj,hij⟩ := h
    have h1 : M r ≤ ∑ k ∈ X, ∑ a ∈ Y, U k a := by
      have he : M r = U i j := (ite_eq_left hij).symm
      rw [he]
      exact (single_le_sum (f := U i) (fun a _ => hU i a) hj).trans
        (single_le_sum (f := fun k => ∑ a ∈ Y, U k a)
          (fun k _ => sum_nonneg fun a _ => hU k a) hi)
    have hl : ∑ i ∈ X, r i ≤ M r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun i _ _ => hr i)
    have hu : ∑ i ∈ Y, c i ≤ M c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun i _ _ => hc i)
    linarith
  obtain ⟨P,hP,hR,hC⟩ := Astra.transport r c (fun _ _ => 0) U hm hU hcut
  exact ⟨P,fun i j => ⟨(hP i j).1,fun h => le_antisymm
    ((hP i j).2.trans (ite_eq_right h).le) (hP i j).1⟩,hR,hC⟩

def addDummy (r : V → ℝ) (b : ℝ) : Option V → ℝ
  | none => b
  | some i => r i

theorem dummy (E : V → V → Prop) (r c : V → ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ X Y : Finset V, (∀ i ∈ X, ∀ j ∈ Y, ¬ E i j) →
      (∑ i ∈ X, r i) + (∑ j ∈ Y, c j) ≤ M c+b) :
    ∃ (P : V → V → ℝ) (z : V → ℝ), (∀ i j, 0 ≤ P i j ∧ (¬ E i j → P i j = 0)) ∧
      (∀ i, 0 ≤ z i ∧ (∑ j, P i j) + z i = r i) ∧ (∀ j, ∑ i, P i j ≤ c j) ∧ M z ≤ b := by
  let R := addDummy r (M c+b-M r)
  let C := addDummy c b
  let H : Option V → Option V → Prop
    | some i,some j => E i j
    | _,_ => True
  have total : M R = M c+b := by simp [M,Fintype.sum_option,R,addDummy]
  have eq : M R = M C := by rw [total];simp [M,Fintype.sum_option,C,addDummy,add_comm]
  have p : 0 ≤ R := by
    rintro (_|i)
    · apply sub_nonneg.mpr
      simpa [M] using h univ ∅ (by simp)
    · exact hr i
  have q : 0 ≤ C := by rintro (_|i); exact hb; exact hc i
  have hall (X Y : Finset (Option V)) (no : ∀ i ∈ X, ∀ j ∈ Y, ¬ H i j) :
      ∑ i ∈ X, R i + ∑ j ∈ Y, C j ≤ M R := by
    rcases X.eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,sum_empty,zero_add,eq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => q i
    rcases Y.eq_empty_or_nonempty with e|⟨j,hj⟩
    · rw [e,sum_empty,add_zero]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => p i
    have a : none ∉ X := fun l => no none l j hj (by cases j <;> trivial)
    have d : none ∉ Y := fun l => no i hi none l (by cases i <;> trivial)
    have eX := image_some_eraseNone X
    have eY := image_some_eraseNone Y
    rw [erase_eq_of_notMem a] at eX
    rw [erase_eq_of_notMem d] at eY
    rw [total,← eX,← eY,sum_image (fun _ _ _ _ e => Option.some.inj e),
      sum_image (fun _ _ _ _ e => Option.some.inj e)]
    exact h _ _ (fun i hi j hj => no _ (mem_eraseNone.mp hi) _ (mem_eraseNone.mp hj))
  obtain ⟨P,hP,hR,hC⟩ := routeCap H R C p q eq hall
  refine ⟨fun i j => P (some i) (some j),fun i => P (some i) none,
    fun i j => hP _ _,fun i => ⟨(hP _ _).1,?_⟩,?_,?_⟩
  · simpa [Fintype.sum_option,R,addDummy,add_comm] using hR (some i)
  · intro j
    have e := hC (some j)
    rw [Fintype.sum_option] at e
    change _ = c j at e
    linarith [(hP none (some j)).1]
  · have e := hC none
    rw [Fintype.sum_option] at e
    change _ = b at e
    unfold M
    linarith [(hP none none).1]

variable {w : V → ℝ} {G : Graph V} {N : Finset V} {β δ : ℝ}

theorem shared (L p : Corner G w β → ℝ) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (hp : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1)
    (eq : ∀ i, 0 < w i → ∑ s, p s*price G s.val (L s) i =
        κ p L+δ*((∑ j ∈ N, w j)-(if i ∈ N then 1 else 0)))
    (ins : ∀ I : Finset V, Indep G I → (∀ i ∈ I, 0 < w i) →
        κ p L-δ*(1-(∑ j ∈ N, w j))-(∑ i ∈ I ∩ N, avg p i) ≤
          ∑ s, p s*max (L s-(∑ i ∈ I, s.val i)) 0)
    (i : V) (hi : 0 < w i) (K : Finset V) (hk : Indep G K) (hkw : ∀ j ∈ K, 0 < w j)
    (hd : ∀ j ∈ K, ¬ G.adj i j)
    (u : Corner G w β → V → ℝ) (hu : ∀ s, 0 ≤ u s)
    (hbox : ∀ s j, u s j ≤ if j ∈ K then s.val j else 0)
    (hprice : ∀ s, M (u s) ≤ price G s.val (L s) i) :
    ∃ (P : V → V → ℝ) (z : V → ℝ), (∀ j k, 0 ≤ P j k ∧ (¬ G.adj j k → P j k = 0)) ∧
      (∀ j, 0 ≤ z j ∧ (∑ k, P j k) + z j = ∑ s, p s * u s j) ∧
      (∀ k, ∑ j, P j k ≤ if k ∈ nbr G w i then avg p k else 0) ∧
      M z ≤ δ*(1-(if i ∈ N then 1 else 0)) + ∑ j ∈ N, w j := by
  let c := fun k => if k ∈ nbr G w i then avg p k else 0
  have py : 0 ≤ avg p := fun j => sum_nonneg fun s _ =>
    mul_nonneg (hp s) (s.property.1.1 j).1
  have pc : 0 ≤ c := by intro k; unfold c; split; exact py k; exact le_rfl
  have upper (j) : avg p j ≤ w j := by
    calc
      _ ≤ ∑ s, p s * w j := sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (s.property.1.1 j).2 (hp s)
      _ = w j := by rw [←sum_mul,h1,one_mul]
  apply dummy G.adj _ c (fun j => sum_nonneg fun s _ => mul_nonneg (hp s) (hu s j)) pc
    (add_nonneg (mul_nonneg hδ (by split <;> norm_num)) (sum_nonneg fun j _ => hw j))
  intro X Y no
  let J := X ∩ K
  have sub : J ⊆ K := inter_subset_right
  have e := overlap L p hp eq ins i hi J (fun j hj k he => hk _ (sub hj) _ (sub he))
    (fun j hj => hkw j (sub hj)) (fun j hj => hd j (sub hj))
  have hl (s : Corner G w β) : ∑ j ∈ X, u s j ≤ min (price G s.val (L s) i) (∑ j ∈ J, s.val j) := by
    apply le_min
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun j _ _ => hu s j)).trans (hprice s)
    · apply (sum_le_sum fun j _ => hbox s j).trans
      rw [← sum_filter,filter_mem_eq_inter]
  have mass : ∑ j ∈ X, ∑ s, p s * u s j ≤
      ∑ s, p s*min (price G s.val (L s) i) (∑ j ∈ J, s.val j) := by
    rw [sum_comm]
    simp only [← mul_sum]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hl s) (hp s)
  have cost : ∑ j ∈ enlarged G w i J ∩ N, avg p j ≤ ∑ j ∈ N, w j :=
    (sum_le_sum (fun j _ => upper j)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => hw j))
  have spare : ∑ k ∈ meet G w i J, avg p k ≤ ∑ k ∈ Yᶜ, c k := by
    have m : meet G w i J ⊆ Yᶜ := by
      intro k h
      obtain ⟨j,hj,he⟩ := (mem_filter.mp h).2
      exact mem_compl.mpr fun hy => no j (mem_inter.mp hj).1 k hy he
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg m (f:=c) fun k _ _ => pc k)
    exact sum_le_sum fun k h => (ite_eq_left (mem_filter.mp h).1).ge
  have tot : ∑ k ∈ Y, c k + ∑ k ∈ Yᶜ, c k = M c := sum_add_sum_compl _ _
  linarith only [mass,e,cost,spare,tot]

end Slots
