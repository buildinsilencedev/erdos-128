import Tags
import Prune
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

theorem pick (hp : Prob p) (f : S → ℝ) : ∃ s, 0 < p s ∧ av p f ≤ f s := by
  by_contra! e
  obtain ⟨i,hi⟩ := AstraA.nonempty (x:=p) (by rw [show M p=1 from hp.2]; norm_num)
  have z : av p f < av p (fun _ => av p f) := by
    unfold av
    refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (e i hi) hi⟩
    intro j _
    rcases (hp.1 j).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (e j h).le h.le
  rw [ac hp] at z
  exact lt_irrefl _ z

def both (R : S → V → Prop) (s : S) (i : V × V) : ℝ :=
  if R s i.1 ∧ R s i.2 then 1 else 0

theorem jointGain (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) (R : S → V → Prop)
    (cover : ∀ i j, G.adj i j → θ ≤ joint p (both R) (i,j)) :
    θ*E G a b ≤ av p (fun s => Y G a b (R s)) := by
  unfold Y E D M
  simp only [mul_sum]
  rw [swap]
  apply sum_le_sum
  intro i _
  rw [swap]
  apply sum_le_sum
  intro j _
  by_cases h : G.adj i j
  · have z (s : S) : cut (R s) a i * cut (G.adj i) (cut (R s) b) j =
        (a i*b j)*both R s (i,j) := by
      by_cases u : R s i <;> by_cases v : R s j <;> simp [cut,both,h,u,v]
    simp only [z,avMul,show cut (G.adj i) b j = b j from ite_eq_left h]
    rw [mul_comm θ]
    exact mul_le_mul_of_nonneg_left (cover i j h) (mul_nonneg (an i) (bn j))
  simp [av,cut,h]

variable {C : Type} [Fintype C] {z : C → ℝ} {A B O : C → V → ℝ} {R : S → V → Prop}
def total (G : Graph V) (z : C → ℝ) (A B : C → V → ℝ) := ∑ c, z c*E G (A c) (B c)

theorem first (hp : Prob p) (cover : ∀ i j, G.adj i j → θ ≤ joint p (both R) (i,j))
    (hz : 0 ≤ z) (an : ∀ c, 0 ≤ A c) (bn : ∀ c, 0 ≤ B c) :
    ∃ s, 0 < p s ∧ θ*total G z A B ≤ ∑ c, z c*Y G (A c) (B c) (R s) := by
  obtain ⟨s,hs,e⟩ := pick hp (fun s => ∑ c, z c*Y G (A c) (B c) (R s))
  refine ⟨s,hs,le_trans ?_ e⟩
  rw [swap,total,mul_sum]
  apply sum_le_sum
  intro c _
  rw [avMul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (jointGain G (an c) (bn c) R cover) (hz c)

def Family (G : Graph V) (w : V → ℝ) (O A B : C → V → ℝ) :=
  ∀ c, Exchange.Half w (O c) ∧ Exchange.Legal (matrix G) (O c) (w-O c) (A c) (B c)
theorem one (hp : Prob p) (cover : ∀ i j, G.adj i j → θ ≤ joint p (both R) (i,j))
    (tn : 0 ≤ θ) (hz : 0 ≤ z) (f : Family G w O A B)
    (budget : 2*∑ c, z c*M (A c) ≤ 1) :
    ∃ s U V', 0 < p s ∧ Family G w O U V' ∧ (∀ c, Sub (A c) (B c) (U c) (V' c) (R s)) ∧
      4*θ^2*(total G z A B)^2 ≤ total G z U V' := by
  have an (c) : 0 ≤ A c := fun i => ((f c).2.left i).1
  have bn (c) : 0 ≤ B c := fun i => ((f c).2.right i).1
  obtain ⟨s,hs,b⟩ := first hp cover hz an bn
  choose U V' ok using fun c => solo G (an c) (bn c) (show M (A c) = M (B c) from (f c).2.eq) (R s)
  refine ⟨s,U,V',hs,fun c => ⟨(f c).1,legal (f c).2 (ok c).1⟩,fun c => (ok c).1,?_⟩
  let d := 4*θ*total G z A B
  have dn : 0 ≤ d := mul_nonneg (by positivity) (sum_nonneg fun c _ =>
    mul_nonneg (hz c) (massBound G (an c) (bn c)).1)
  have step (c) : 2*d*(z c*Y G (A c) (B c) (R s))-d^2/2*(z c*M (A c)) ≤
      z c*E G (U c) (V' c) := by
    have m : M (A c) ≤ 1/2 := (Mmono (show A c ≤ O c from fun i => ((f c).2.left i).2)).trans (f c).1.2.le
    have q : M (A c)^2 ≤ M (A c)/2 := by nlinarith [M0 (an c)]
    linarith only [mul_le_mul_of_nonneg_left ((ok c).2 d) (hz c),
      mul_le_mul_of_nonneg_left q (mul_nonneg (hz c) (sq_nonneg d))]
  have e := sum_le_sum (s:=univ) (fun c _ => step c)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at e
  change _ ≤ total G z U V' at e
  have k := mul_le_mul_of_nonneg_left b dn
  have w' := mul_le_mul_of_nonneg_left budget (sq_nonneg d)
  unfold d at *
  linarith only [k,w',e]

end Joint
