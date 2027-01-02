import B.Flow
import Alternative
import Mathlib.Tactic.Positivity
noncomputable section
namespace AuditXXV
open Finset Classical Astra
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V]
def nbr (G : V → V → Prop) (I : Finset V) :=
  univ.filter fun j => ∃ i ∈ I,G i j

theorem positiveMatching (G : V → V → Prop) (sym : ∀ i j,G i j → G j i)
    (U : V → ℝ) (pos : ∀ i,0<U i)
    (exp : ∀ I : Finset V,I.Nonempty → (∀ i ∈ I,∀ j ∈ I,¬G i j) →
      ∑ i ∈ I,U i<∑ i ∈ nbr G I,U i) :
    ∃ P : V → V → ℝ,(∀ i j,P i j=P j i) ∧ (∀ i,∑ j,P i j=U i) ∧
      (∀ i j,G i j → 0<P i j) ∧ (∀ i j,¬G i j → P i j=0) := by
  let A (i j : V) : ℝ := if G i j then 1 else 0
  have an (i j : V) : 0≤A i j := by unfold A;split <;> norm_num
  have rn (X Y : Finset V) : 0≤rect A X Y :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => an i j
  let m := ∑ i,U i
  let B (i j : V) := (m+1)*A i j
  have mn : 0≤m := sum_nonneg fun i _ => (pos i).le
  have bn (i j : V) : 0≤B i j := mul_nonneg (by linarith) (an i j)
  let gap (X Y : Finset V) := rect B X Y+m-(∑ i ∈ X,U i)-(∑ i ∈ Y,U i)
  have alt (X Y : Finset V) : 0<gap X Y ∨ (gap X Y=0 ∧ rect A Xᶜ Yᶜ=0) := by
    have le (Z : Finset V) : ∑ i ∈ Z,U i≤m :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (pos i).le)
    by_cases f : ∃ i ∈ X,∃ j ∈ Y,G i j
    · obtain ⟨i,hi,j,hj,g⟩ := f
      have big : B i j≤rect B X Y :=
        (single_le_sum (f:=B i) (fun k _ => bn i k) hj).trans
          (single_le_sum (f:=fun l => ∑ k ∈ Y,B l k) (fun l _ => sum_nonneg fun k _ => bn l k) hi)
      rw [show B i j=m+1 by simp [B,A,g]] at big
      left;unfold gap;linarith [le X,le Y]
    push Not at f
    have zz : rect B X Y=0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      simp [B,A,f i hi j hj]
    have id : gap X Y=(∑ i ∈ (X∪Y)ᶜ,U i)-(∑ i ∈ X∩Y,U i) := by
      unfold gap m
      linarith [show (∑ i ∈ X∪Y,U i)+(∑ i ∈ X∩Y,U i)=(∑ i ∈ X,U i)+(∑ i ∈ Y,U i) from sum_union_inter,sum_add_sum_compl (X∪Y) U]
    rw [id]
    by_cases ne : (X∩Y).Nonempty
    · have sub : nbr G (X∩Y)⊆(X∪Y)ᶜ := by
        intro j hj
        obtain ⟨i,h,g⟩ := (mem_filter.mp hj).2
        obtain ⟨a,b⟩ := mem_inter.mp h
        apply mem_compl.mpr
        intro e
        exact (mem_union.mp e).elim (fun z => f j z i b (sym i j g)) (fun z => f i a j z g)
      left
      exact sub_pos.mpr ((exp _ ne (fun i hi j hj =>
        f i (mem_inter.mp hi).1 j (mem_inter.mp hj).2)).trans_le
          (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (pos i).le)))
    rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,sub_zero]
    by_cases e : (X∪Y)ᶜ.Nonempty
    · exact .inl (sum_pos (fun i _ => pos i) e)
    right
    refine ⟨by rw [not_nonempty_iff_eq_empty.mp e,sum_empty],?_⟩
    have all (i : V) : i∈X ∨ i∈Y := mem_union.mp (by
      by_contra z
      exact e ⟨i,mem_compl.mpr z⟩)
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      have g : ¬G i j := fun t => f j ((all j).resolve_right (mem_compl.mp hj))
        i ((all i).resolve_left (mem_compl.mp hi)) (sym i j t)
      simp [A,g]
  obtain ⟨ε,hε,lim⟩ := Slots.uniform_pos (fun p : Finset V × Finset V => 0<gap p.1 p.2)
    (fun p => gap p.1 p.2/(rect A p.1ᶜ p.2ᶜ+1)) (fun p h => div_pos h (by linarith [rn p.1ᶜ p.2ᶜ]))
  let a := min ε 1
  have ap : 0<a := lt_min hε one_pos
  let L i j := a*A i j
  have cut (X Y : Finset V) : (∑ i ∈ X,U i)+(∑ i ∈ Y,U i)-m≤rect B X Y-rect L Xᶜ Yᶜ := by
    have h : rect L Xᶜ Yᶜ≤gap X Y := by
      rw [show rect L Xᶜ Yᶜ=a*rect A Xᶜ Yᶜ by simp [L,rect,mul_sum]]
      rcases alt X Y with t|⟨t,z⟩
      · have k : a≤gap X Y/(rect A Xᶜ Yᶜ+1) := (min_le_left _ _).trans (lim (X,Y) t)
        linarith [(le_div_iff₀ (by linarith [rn Xᶜ Yᶜ] : 0<rect A Xᶜ Yᶜ+1)).mp k]
      rw [t,z,mul_zero]
    unfold gap at h
    linarith
  obtain ⟨P,b,r,c⟩ := transport U U L B rfl
    (fun i j => mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (show 1≤m+1 by linarith)) (an i j)) cut
  have yes (i j : V) (e : G i j) : 0<P i j :=
    lt_of_lt_of_le (by simpa [L,A,e] using ap) (b i j).1
  have no (i j : V) (e : ¬G i j) : P i j=0 := by
    have t := b i j
    simp [B,L,A,e] at t
    exact le_antisymm t.2 t.1
  refine ⟨fun i j => (P i j+P j i)/2,fun i j => by ring,fun i => ?_,fun i j h => ?_,fun i j h => ?_⟩
  · rw [←sum_div,sum_add_distrib,r,c];ring
  · exact div_pos (add_pos (yes i j h) (yes j i (sym i j h))) (by norm_num)
  simp [no i j h,no j i (fun e => h (sym j i e))]

theorem robustFlow (G : V → V → Prop) (sym : ∀ i j,G i j → G j i)
    (U W : V → ℝ) (pos : ∀ i,0<W i) (lo : ∀ i,6/7*W i≤U i) (hi : ∀ i,U i≤8/7*W i)
    (exp : ∀ I : Finset V,I.Nonempty → (∀ i ∈ I,∀ j ∈ I,¬G i j) →
      4/3*(∑ i ∈ I,W i)<∑ i ∈ nbr G I,W i) :
    ∃ P : V → V → ℝ,(∀ i j,P i j=P j i) ∧ (∀ i,∑ j,P i j=U i) ∧
      (∀ i j,G i j → 0<P i j) ∧ (∀ i j,¬G i j → P i j=0) := by
  apply positiveMatching G sym U (fun i => by linarith [pos i,lo i])
  intro I n a
  have h := sum_le_sum (s:=I) (fun i _ => hi i)
  have l := sum_le_sum (s:=nbr G I) (fun i _ => lo i)
  rw [←mul_sum] at h l
  linarith [exp I n a]

end AuditXXV
