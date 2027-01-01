import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def edge (G : Graph V) (w : V → ℝ) (i : V × V) : ℝ :=
  if G.adj i.1 i.2 then w i.1*w i.2/2 else 0

theorem energy (G : Graph V) (w : V → ℝ) : Q G w = ∑ i, edge G w i := by
  simp [Q,E,D,M,Fintype.sum_prod_type,edge,cut,mul_sum,mul_ite,sum_div,ite_div]

omit [Fintype S] in
theorem actual (G : Graph V) (w : V → ℝ) (R : S → V → Prop) (s : S) :
    Q G (cut (R s) w) = ∑ i, edge G w i * both R s i := by
  rw [energy]
  apply sum_congr rfl
  intro i _
  by_cases h : R s i.1 <;> by_cases k : R s i.2 <;> simp [edge,cut,both,h,k]

def prune (G : Graph V) (P : V × V → Prop) (h : ∀ i j, P (i,j) ↔ P (j,i)) : Graph V where
  adj i j := G.adj i j ∧ P (i,j)
  symm := fun e => ⟨G.symm e.1,(h _ _).mp e.2⟩
  free := fun x y z => G.free x.1 y.1 z.1

theorem loss (G : Graph V) (P : V × V → Prop) (h : ∀ i j, P (i,j) ↔ P (j,i))
    (an : 0 ≤ a) (aw : a ≤ w) :
    Q (prune G P h) a ≤ Q G a ∧ Q G a ≤ Q (prune G P h) a + deleted (edge G w) P := by
  rw [energy,energy,deleted,←sum_add_distrib]
  have step (i : V × V) : 0 ≤ a i.1*a i.2/2 ∧ a i.1*a i.2/2 ≤ w i.1*w i.2/2 :=
    ⟨div_nonneg (mul_nonneg (an _) (an _)) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul (aw _) (aw _) (an _) (an.trans aw _)) (by norm_num)⟩
  constructor <;> apply sum_le_sum <;> intro i _ <;>
    by_cases e : G.adj i.1 i.2 <;> by_cases k : P i <;> simp [edge,prune,e,k,(step i).1,(step i).2]

theorem host [Nonempty S] (hw : Prob w) (R : S → V → Prop)
    (half : ∀ s, Exchange.Half w (cut (R s) w))
    (he : 0 < η) (hu : η ≤ 1/4) (ht : 0 < t) (ts : t ≤ η/256)
    (lo : ∀ a, Exchange.Half w a → β ≤ Q G a)
    (near : 1/50-t^2 ≤ β-η*Q G w)
    (opt : ∀ k : V × V → ℝ, (∀ i, 0 ≤ k i ∧ k i ≤ 1) →
      ∃ s, score (edge G w) (both R) η k s ≤ β-η*Q G w+t^2) :
    ∃ (H : Graph V) (q : S → ℝ) (b : ℝ), Prob q ∧ (∀ i j, H.adj i j → G.adj i j) ∧
      Q G w ≤ Q H w+t/128 ∧ Has H w (1/2) b ∧ (∀ a, Exchange.Half w a → b ≤ Q H a) ∧
      1/50+η/25 ≤ b ∧ (∀ s, 0 < q s → Exchange.Half w (cut (R s) w) ∧ Q H (cut (R s) w) ≤ b+2*t) ∧
      (∀ i j, H.adj i j → η/4 ≤ joint q (both R) (i,j)) := by
  have wn : 0 ≤ w := hw.1
  have wm : M w = 1 := hw.2
  rw [energy] at opt
  obtain ⟨P,q,hq,sy,del,u,cov,_⟩ := common (edge G w)
    (fun i => by unfold edge; split; exact div_nonneg (mul_nonneg (wn _) (wn _)) (by norm_num); exact le_rfl)
    (both R) (fun s i => by unfold both; split <;> norm_num) he hu ht ts
    (fun s => by rw [←actual]; exact lo _ (half s)) opt
  have sym (i j) : P (i,j) ↔ P (j,i) := sy _ _ (fun s => by simp [both,and_comm])
  let H := prune G P sym
  obtain ⟨b,d,hb⟩ := Slots.attained H wn wm
  have bl : β ≤ b+t/128 := by
    obtain ⟨a,an,aw,am,aq⟩ := hb
    have l := lo a ⟨fun i => ⟨an i,aw i⟩,am⟩
    exact l.trans ((loss G P sym an aw).2.trans (add_le_add aq del))
  refine ⟨H,q,b,hq,fun _ _ e => e.1,(loss G P sym wn le_rfl).2.trans
    (add_le_add le_rfl del),hb,d.2.2.2,?_,?_,fun i j e => cov _ e.2⟩
  · have l := lo ((1/2:ℝ) • w) ⟨fun i => by simp only [Pi.smul_apply,smul_eq_mul]; constructor <;> linarith [show 0 ≤ w i from wn i],
      by change M ((1/2:ℝ) • w) = 1/2; rw [Mscale,wm,mul_one]⟩
    rw [Qscale] at l
    have qn : 0 ≤ Q G w := div_nonneg (massBound G wn wn).1 (by norm_num)
    have vol : 1/16 ≤ Q G w := by nlinarith [mul_nonneg he.le qn]
    nlinarith [mul_le_mul_of_nonneg_left vol he.le]
  intro s hs
  have a := u s hs
  rw [←actual] at a
  exact ⟨half s, (loss G P sym (cut0 _ wn) (cutle _ wn)).1.trans (by linarith)⟩

end Joint
