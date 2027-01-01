import Quadratic
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

theorem guards {W r h : V → ℝ} (m : ∑ i,W i=1)
    (a : ∑ i,r i=0) (b : ∑ i,h i=0) (u : ∀ i,|r i| ≤ W i-|h i|) :
    legal W (W+r+h) ∧ legal W (W+r-h) := by
  have e (i) := abs_le.mp (u i)
  constructor
  · refine ⟨by simp [sum_add_distrib,m,a,b],fun i => ?_⟩
    simp only [Pi.add_apply]
    constructor <;> linarith [(e i).1,(e i).2,le_abs_self (h i),neg_le_abs (h i)]
  refine ⟨by simp [sum_add_distrib,sum_sub_distrib,m,a,b],fun i => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  constructor <;> linarith [(e i).1,(e i).2,le_abs_self (h i),neg_le_abs (h i)]

theorem signs {A : V → V → ℝ} {W x : V → ℝ} {l : ℝ}
    (sym : ∀ i j,A i j=A j i) (p : ∀ i,0<W i) (m : ∑ i,W i=1)
    (v : legal W x) (q : price A W x l) (r h : V → ℝ)
    (a : ∑ i,r i=0) (b : ∑ i,h i=0) (u : ∀ i,|r i| ≤ W i-|h i|) :
    legal W (W+r+h) ∧ legal W (W+r-h) ∧
    min (B A (W+r+h) (W+r+h)) (B A (W+r-h) (W+r-h))-B A x x =
    H A (gap A W x l) h+H A (gap A W x l) (r-(x-W))+
    (∑ i,gap A W x l i*(W i^2-r i^2-h i^2))-2*|B A (W+r) h| := by
  obtain ⟨c,d⟩ := guards m a b u
  refine ⟨c,d,?_⟩
  have e := expand sym p v q (W+r) (by simp [sum_add_distrib,m,a])
  rw [show W+r-x=r-(x-W) by funext i; simp; ring] at e
  let D := gap A W x l
  have f (i) : D i*(W i^2-r i^2-h i^2)=
      D i*(W+r) i*(2*W i-(W+r) i)-D i*h i^2 := by simp only [Pi.add_apply]; ring
  have z := sum_congr (s₁:=univ) rfl (fun i _ => f i)
  rw [sum_sub_distrib] at z
  unfold D at z
  have k := plus sym (W+r) (-h)
  have t (s : V → ℝ) : B A s (-h)= -B A s h := by
    simp [B,T,sum_neg_distrib]
  have j : B A (-h) (-h)=B A h h := by simp [B,T,sum_neg_distrib]
  rw [←sub_eq_add_neg,j,t] at k
  rw [plus sym,k,z]
  unfold H at *
  rcases le_total 0 (B A (W+r) h) with w|w
  · rw [abs_of_nonneg w,min_eq_right (by linarith)]
    linarith
  rw [abs_of_nonpos w,min_eq_left (by linarith)]
  linarith

end CenterXI
