import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

theorem roundLaw {s : V → ℝ} (hs : Exchange.Half w s) :
    ∃ (S : Type) (_ : Fintype S) (p : S → ℝ) (x : S → V → ℝ), Prob p ∧
      (∀ r, Exchange.Half w (x r) ∧ (Exchange.free w (x r)).card ≤ 1) ∧
      (∀ i, av p (fun r => x r i) = s i) ∧
      ∀ i j, i ≠ j → av p (fun r => x r i*x r j) ≤ s i*s j := by
  by_cases c : (Exchange.free w s).card ≤ 1
  · refine ⟨Unit,inferInstance,fun _ => 1,fun _ => s,⟨fun _ => zero_le_one,by simp⟩,
      fun _ => ⟨hs,c⟩,fun _ => by simp [av],fun _ _ _ => by simp [av]⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge c)
  obtain ⟨a,fa,ea⟩ := Exchange.endpoint hs.1 hi hj ne
  obtain ⟨b,fb,eb⟩ := Exchange.endpoint hs.1 hj hi ne.symm
  obtain ⟨U,fu,p,x,hp,hx,mx,yx⟩ := roundLaw (s:=Exchange.move s i j (Exchange.dist w s i j))
    ⟨fa.1,fa.2.1.trans hs.2⟩
  obtain ⟨T,ft,q,y,hq,hy,my,yy⟩ := roundLaw (s:=Exchange.move s j i (Exchange.dist w s j i))
    ⟨fb.1,fb.2.1.trans hs.2⟩
  let u := Exchange.dist w s i j
  let v := Exchange.dist w s j i
  let d := u+v
  have up : 0 < u := a
  have vp : 0 < v := b
  have dp : 0 < d := add_pos up vp
  let P : U ⊕ T → ℝ := Sum.elim (fun r => v*p r/d) (fun r => u*q r/d)
  let X := Sum.elim x y
  have mix (f : (V → ℝ) → ℝ) : av P (fun r => f (X r)) =
      (v*av p (fun r => f (x r))+u*av q (fun r => f (y r)))/d := by
    simp only [av,Fintype.sum_sum_type,P,X,Sum.elim_inl,Sum.elim_inr,mul_sum,add_div,sum_div,
      div_mul_eq_mul_div,mul_assoc]
  refine ⟨U ⊕ T,inferInstance,P,X,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro (r|r)
    · exact div_nonneg (mul_nonneg vp.le (hp.1 r)) dp.le
    exact div_nonneg (mul_nonneg up.le (hq.1 r)) dp.le
  · simp only [P,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,←sum_div,←mul_sum,hp.2,hq.2,
      mul_one,←add_div,add_comm v u]
    exact div_self dp.ne'
  · rintro (r|r)
    · exact hx r
    exact hy r
  · intro k
    rw [mix (fun z => z k),mx,my,div_eq_iff dp.ne']
    simp only [d,u,v,Exchange.move]
    ring
  intro k l kl
  rw [mix (fun z => z k*z l),div_le_iff₀ dp]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (yx k l kl) vp.le)
    (mul_le_mul_of_nonneg_left (yy k l kl) up.le))
  let z := fun k : V => (if k=i then (1:ℝ) else 0)-(if k=j then 1 else 0)
  have non : z k*z l ≤ 0 := by
    unfold z
    split_ifs <;> norm_num
    all_goals grind
  have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg up.le vp.le) dp.le) non
  unfold z d u v at h
  simp only [Exchange.move,d,u,v]
  linarith only [h]
termination_by (Exchange.free w s).card
decreasing_by all_goals assumption

theorem integral (he : Even (Fintype.card V)) (hn : 0 < (Fintype.card V:ℝ))
    (hs : Exchange.Half (fun _ => 1/(Fintype.card V:ℝ)) s)
    (hf : (Exchange.free (fun _ => 1/(Fintype.card V:ℝ)) s).card ≤ 1) :
    ∃ R : V → Prop, s = cut R (fun _ => 1/(Fintype.card V:ℝ)) := by
  let n : ℝ := Fintype.card V
  let u : V → ℝ := fun _ => 1/n
  change 0 < n at hn
  change Exchange.Half u s at hs
  change (Exchange.free u s).card ≤ 1 at hf
  let S := univ.filter fun i => s i = u i
  let b : V → ℝ := fun i => if i ∈ S then 1 else 0
  let y := n • s
  have yy (i : V) : y i = n*s i := rfl
  have le : b ≤ y := by
    intro i
    rw [yy]
    by_cases a : i ∈ S
    · rw [(mem_filter.mp a).2]
      simp only [b,a,ite_true,u]
      exact le_of_eq (by field_simp)
    · simp only [b,a,ite_false]
      exact mul_nonneg hn.le (hs.1 i).1
  have hb : 0 ≤ b := by intro i; dsimp [b]; split <;> norm_num
  have bm : M b = S.card := by simp [b,M]
  have ym : M y = n/2 := by
    rw [Mscale,show M s = 1/2 from hs.2]
    ring
  have low : M (y-b) < 1 := by
    have su : M (y-b) = ∑ i ∈ Exchange.free u s, (y-b) i := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro i _ hi
      by_cases e : s i = u i
      · have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,e⟩
        simp only [Pi.sub_apply,yy,e,b,mem,ite_true,u]
        field_simp
        ring
      · have a : i ∉ S := fun a => e (mem_filter.mp a).2
        have z : s i = 0 := le_antisymm (le_of_not_gt (fun lt =>
          hi (mem_filter.mpr ⟨mem_univ i,lt,lt_of_le_of_ne (hs.1 i).2 e⟩))) (hs.1 i).1
        simp [yy,b,a,z]
    rw [su]
    by_cases ne : (Exchange.free u s).Nonempty
    · obtain ⟨i,r⟩ := card_eq_one.mp (le_antisymm hf (card_pos.mpr ne))
      have hi := (mem_filter.mp (show i ∈ Exchange.free u s by rw [r]; simp)).2.2
      have lt : n*s i < 1 := by
        have t := (lt_div_iff₀ hn).mp (show s i < 1/n from hi)
        rwa [mul_comm]
      rw [r,sum_singleton,Pi.sub_apply,yy]
      linarith [show 0 ≤ b i from hb i]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [Msub,ym,bm] at low
  have top := Mmono le
  rw [bm,ym] at top
  have l : Fintype.card V < 2*S.card+2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) < 2*(S.card:ℝ)+2 by linarith)
  have h : 2*S.card ≤ Fintype.card V := by
    exact_mod_cast (show 2*(S.card:ℝ) ≤ (Fintype.card V : ℝ) by linarith)

  obtain ⟨m,em⟩ := he
  have c : S.card+S.card = Fintype.card V := by omega
  have ce : (S.card:ℝ)+S.card = n := by unfold n; exact_mod_cast c
  have eq : M b = M y := by linarith
  have byeq : b = y := by
    ext i
    apply le_antisymm (le i)
    by_contra! e
    exact (ne_of_lt (sum_lt_sum (s:=univ) (fun j _ => le j) ⟨i,mem_univ _,e⟩)) eq
  refine ⟨fun i => i ∈ S,?_⟩
  ext i
  by_cases l : i ∈ S
  · simp only [cut,l,ite_true]
    exact (mem_filter.mp l).2
  have z : b i = 0 := by simp [b,l]
  rw [byeq,yy] at z
  simpa [cut,l] using (mul_eq_zero.mp z).resolve_left hn.ne'

end Joint
