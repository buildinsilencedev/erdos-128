import Mathlib.Data.Fintype.BigOperators
import Links13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}
variable {I : Type} [Fintype I]

theorem feasible87 (J v : V → ℝ) (n : ∀ i,0≤W i) (balanced : ∑ i,J i*W i=0)
    (center : ∑ i,J i*W i*v i=0) :
    ∃ (r : Bool → ℝ) (m : V → Bool → ℝ),
      (∀ i j,0≤m i j) ∧ (∀ i,∑ j,m i j=W i) ∧
      (∀ i,∑ j,r j*m i j=W i*v i) ∧ ∀ j,∑ i,J i*m i j=0 := by
  let R := 1+∑ i,|v i|
  have g (i) : |v i|≤R := by
    unfold R
    linarith [single_le_sum (s:=univ) (f:=fun k => |v k|) (fun k _ => abs_nonneg _) (mem_univ i)]
  have p : 0<R := by unfold R;positivity
  let r := fun j : Bool => if j then R else -R
  let m := fun i (j : Bool) => W i*(R+(if j then v i else -v i))/(2*R)
  refine ⟨r,m,fun i j => ?_,fun i => ?_,fun i => ?_,fun j => ?_⟩
  · apply div_nonneg _ (by positivity)
    apply mul_nonneg (n i)
    split <;>linarith [(abs_le.mp (g i)).1,(abs_le.mp (g i)).2]
  · rw [Fintype.sum_bool]
    simp [m]
    field_simp;ring
  · rw [Fintype.sum_bool]
    simp [m,r]
    field_simp;ring
  have f (i) : J i*m i j=((J i*W i)*R+(if j then 1 else -1)*(J i*W i*v i))/(2*R) := by
    unfold m;split <;> ring
  simp only [f,←sum_div,sum_add_distrib,←sum_mul,←mul_sum,balanced,center,zero_mul,mul_zero,add_zero,zero_div]

def call (w r : I → ℝ) (t : ℝ) := ∑ i,w i*max (r i-t) 0

theorem calls (w v : V → ℝ) (m : V → I → ℝ) (r : I → ℝ)
    (n : ∀ i j,0≤m i j) (row : ∀ i,∑ j,m i j=w i) (mom : ∀ i,∑ j,r j*m i j=w i*v i)
    (t : ℝ) : call w v t≤call (fun j => ∑ i,m i j) r t := by
  unfold call
  simp only [sum_mul]
  rw [sum_comm (f:=fun j i => m i j*max (r j-t) 0)]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (v i-t) 0 with e|e
  · rw [max_eq_right e,mul_zero]
    exact sum_nonneg fun j _ => mul_nonneg (n i j) (le_max_right _ _)
  rw [max_eq_left e,mul_sub,←mom,←row i,sum_mul,←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (r j-t) 0) (n i j)]

theorem variance87 (w v : V → ℝ) (m : V → I → ℝ) (r : I → ℝ)
    (row : ∀ i,∑ j,m i j=w i) (mom : ∀ i,∑ j,r j*m i j=w i*v i) :
    (∑ i,∑ j,m i j*(r j-v i)^2)=(∑ j,(∑ i,m i j)*r j^2)-∑ i,w i*v i^2 := by
  simp only [sum_mul]
  rw [sum_comm (f:=fun j i => m i j*r j^2),←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e (j) : m i j*(r j-v i)^2=m i j*r j^2-2*v i*(r j*m i j)+m i j*v i^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,mom,row]
  ring

theorem charge89 {E : Type} [Fintype E] (k x f : E → ℝ) (a cut : I → ℝ) (d b t : ℝ)
    (bounds : ∀ e,x e^2-(1-b)≤f e ∧ f e≤x e^2+d)
    (nonneg : ∀ i,0≤a i) (total : ∑ i,a i=b) (lo : ∀ i,t≤cut i)
    (count : ∑ i,a i*cut i=∑ e,k e*f e) :
    b*t≤(∑ e,k e*x e^2)+d*(∑ e,max (k e) 0)+(1-b)*(∑ e,max (-k e) 0) := by
  have u := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (lo i) (nonneg i)
  rw [←sum_mul,total,count] at u
  refine u.trans ?_
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rcases le_total 0 (k e) with g|g
  · rw [max_eq_left g,max_eq_right (neg_nonpos.mpr g)]
    linarith only [mul_le_mul_of_nonneg_left (bounds e).2 g]
  rw [max_eq_right g,max_eq_left (neg_nonneg.mpr g)]
  linarith only [mul_le_mul_of_nonpos_left (bounds e).1 g]

end AuditXIII
