import Sample
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

theorem rangeLow (hw : PackingGap.Prob w) (hs : Exchange.Half w s) {l : ℝ}
    (hl : Low w (D G s) l) : 0 ≤ l ∧ l ≤ 1/2 := by
  have sn : 0 ≤ s := fun i => (hs.1 i).1
  obtain ⟨i,h⟩ := AstraA.nonempty (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hl.1)
  have lo : D G s i ≤ l := by by_contra e; simp [cut,e] at h
  refine ⟨(D0 G sn i).trans lo,hl.2 _ ?_⟩
  have eq : cut (fun j => D G s j ≤ 1/2) w = w := by
    funext j; exact ite_eq_left ((Dle G sn j).trans hs.2.le)
  rw [eq,show M w = 1 from hw.2]; norm_num

theorem minimix {S I : Type} [Fintype S] [Nonempty S] [Fintype I] [Nonempty I]
    (A : S → I → ℝ)
    (h : ∀ p, PackingGap.Prob p → ∃ s, av p (A s) ≤ 0) :
    ∃ p, PackingGap.Prob p ∧ ∀ i, av p (fun s => A s i) ≤ 0 := by
  suffices ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → ∃ s, (∑ i, z i*A s i) ≤ 0 by
    obtain ⟨p,hp,m,c⟩ := Insertion.minimax A this
    exact ⟨p,⟨hp,m⟩,c⟩
  intro z zn
  by_cases m : 0 < M z
  · obtain ⟨s,e⟩ := h (fun i => (M z)⁻¹*z i)
      ⟨fun i => mul_nonneg (inv_nonneg.mpr m.le) (zn i),by rw [← mul_sum]; exact inv_mul_cancel₀ m.ne'⟩
    simp only [av,mul_assoc,← mul_sum] at e
    exact ⟨s,nonpos_of_mul_nonpos_right e (inv_pos.mpr m)⟩
  have zero (i : I) : z i = 0 := le_antisymm
    ((single_le_sum (f:=z) (fun j _ => zn j) (mem_univ i)).trans (not_lt.mp m)) (zn i)
  exact ⟨Classical.arbitrary _,by simp [zero]⟩

theorem indicator (G : Graph V) (hw : PackingGap.Prob w)
    (ht : 0 < t) (ts : t ≤ 1/4) (gap : Slots.B-β ≤ t^2) (be : β ≤ 1/8)
    (k : ℕ) (hk : 1 ≤ k*t^2) (ku : k*t^2 ≤ 1+t^2) :
    ∃ (S : Type) (_ : Fintype S) (p : S → ℝ) (x : S → V → ℝ) (l : S → ℝ),
      PackingGap.Prob p ∧ (∀ a, Exchange.Half w (x a) ∧ Low w (D G (x a)) (l a)) ∧
      ∀ I : V → Prop, av p (fun a => payoff G β t (x a) (l a) I) ≤
        14*t/3+Q G (cut I w)/t^3 := by
  have kp : 0 < (k:ℝ) := by by_contra! e; nlinarith [mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg t)]
  let S := Fin k → V → Prop
  have one : ∑ _ : Fin k, (k:ℝ)⁻¹ = 1 := by simp [kp.ne']
  choose x l h using fun a : S => tuple G a (w:=w) (fun i => hw.1 i) hw.2 ht ts gap be
    (k:ℝ)⁻¹ (inv_nonneg.mpr kp.le) one
  let C (i : V → Prop) := Q G (cut i w)
  let q i := (k:ℝ)*((1-t)/t)*C i
  let A (a : S) i := payoff G β t (x a) (l a) i - q i - 14*t/3
  have pr (p : (V → Prop) → ℝ) (hp : PackingGap.Prob p) : ∃ a, av p (A a) ≤ 0 := by
    let L (a : S) i := l a-M (cut i (x a))
    let f (i : V → Prop) j : ℝ := if i j then -1/2 else 1/2
    have eq (a : S) i : L a i = l a-1/4 + ∑ j, x a j*f i j := by
      have b (j : V) : x a j*f i j = x a j/2-cut i (x a) j := by
        by_cases e : i j <;> simp [f,cut,e] <;> ring
      simp only [L,b,sum_sub_distrib,← sum_div,(h a).1.2,M]
      ring
    have b (a : S) : (l a-1/4)^2 ≤ 1/16 := by
      obtain ⟨u,v⟩ := rangeLow hw (h a).1 (h a).2.1
      nlinarith
    obtain ⟨a,ha⟩ := sample hp L q w hw x (fun a => l a-1/4) f eq (fun a => (h a).1) b
      (fun i j => by unfold f; split <;> norm_num) ht k hk
    refine ⟨a,?_⟩
    have emp := (h a).2.2
    have noiseB := ha a
    let H i := max (L a i) 0
    let D := l a/2-2*β+(1-t)/t*(Q G (x a)-β)
    have id (i) : payoff G β t (x a) (l a) i = D-H i := by unfold D H L payoff; ring
    simp only [id,mul_sub,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at emp
    have emp' := mul_le_mul_of_nonneg_left emp kp.le
    simp only [mul_sub,← mul_assoc,mul_inv_cancel₀ kp.ne',one_mul] at emp'
    have nn (i) : noise p L q i a = H i-av p H + (q i-av p q) := rfl
    simp only [nn,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at noiseB
    have qe : ∑ j, q (a j) = k*((1-t)/t)*(∑ j, Q G (cut (a j) w)) := by simp [q,C,mul_sum]
    rw [qe] at noiseB
    have pop : av p (A a) = D-av p H-av p q-14*t/3 := by
      simp only [av,A,id,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
    rw [pop]
    apply nonpos_of_mul_nonpos_right _ kp
    have td : 2*t/(1-t) ≤ 8*t/3 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith only [emp',noiseB,mul_le_mul_of_nonneg_left td kp.le]
  obtain ⟨p,hp,e⟩ := minimix A pr
  refine ⟨S,inferInstance,p,x,l,hp,fun a => ⟨(h a).1,(h a).2.1⟩,fun i => ?_⟩
  have a := e i
  simp only [av,A,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul] at a
  have le : (k:ℝ)*((1-t)/t) ≤ 1/t^3 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ku (show 0 ≤ 1-t by linarith),pow_pos ht 3]
  have cn : 0 ≤ Q G (cut i w) := by
    have z := cut0 i (show 0 ≤ w from fun j => hw.1 j)
    exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (z j) (D0 G z j)) (by norm_num)
  unfold q C at a
  unfold av
  rw [show Q G (cut i w)/t^3 = 1/t^3*Q G (cut i w) by ring]
  linarith [mul_le_mul_of_nonneg_right le cn]

end Pressure
