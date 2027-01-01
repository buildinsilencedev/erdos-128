import Joint13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}
variable {I : Type} [Fintype I]

def links (A : V → V → ℝ) (W : V → ℝ) (D : I → V → ℝ) (r : I → ℝ) :=
  (∑ i,r i^2*B A (D i) W)-(∑ i,∑ j,B A (D i) (D j)*(r i-r j)^2)/2

theorem expansion88 (s : ∀ i j,A i j=A j i) (D : I → V → ℝ) (r : I → ℝ)
    (x : V → ℝ) (tot : ∀ k,∑ i,D i k=W k-x k) :
    links A W D r=B A (blend r D) (blend r D)+∑ i,r i^2*B A (D i) x := by
  have row (i) : (∑ j,B A (D i) (D j))=B A (D i) W-B A (D i) x := by
    have h := lin A (fun _ => 1) D (D i)
    have z : blend (fun _ => 1) D=step W x (-1) := by funext k;simp [blend,tot,step,sub_eq_add_neg]
    rw [z,symmetry s,stepB] at h
    simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at h
    rw [h]
    exact sum_congr rfl fun j _ => symmetry s _ _
  have swap : (∑ i,∑ j,r j^2*B A (D i) (D j))=∑ i,∑ j,r i^2*B A (D i) (D j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symmetry s]
  have e (i j) : B A (D i) (D j)*(r i-r j)^2=
      r i^2*B A (D i) (D j)+r j^2*B A (D i) (D j)-2*(r i*r j*B A (D i) (D j)) := by ring
  unfold links
  rw [bil s]
  simp only [e,sum_sub_distrib,sum_add_distrib,swap]
  simp only [←mul_sum,row,mul_sub,sum_sub_distrib]
  ring

theorem cut88 (s : ∀ i j,A i j=A j i) (D : I → V → ℝ) (r : I → ℝ)
    (x : V → ℝ) (tot : ∀ k,∑ i,D i k=W k-2*x k) (bit : ∀ i,r i=0 ∨ r i=1) :
    links A W D r=2*(Q A (x+blend r D)-Q A x) := by
  rw [expansion88 s D r (fun k => 2*x k) tot,qadd s,symmetry s x,lin A r D x]
  have e (i) : r i^2*B A (D i) (fun k => 2*x k)=2*(r i*B A (D i) x) := by
    have f : B A (D i) (fun k => 2*x k)=2*B A (D i) x := by
      simp only [B,T,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [f];rcases bit i with g|g <;>rw [g] <;>ring
  simp only [e,←mul_sum,Q]
  ring

def blocks (J : V → ℝ) (m : V → I → ℝ) (r : I) (i : V) := -J i*m i r

theorem legal87 (J y : V → ℝ) (m : V → I → ℝ)
    (n : ∀ i j,0≤m i j) (rows : ∀ i,∑ j,m i j=W i)
    (bal : ∀ j,∑ i,J i*m i j=0) (quota : mass y=1/2)
    (sign : ∀ i,(J i=1 ∧ y i=W i) ∨ (J i= -1 ∧ y i=0))
    (a : I → ℝ) (box : ∀ j,0≤a j ∧ a j≤1) :
    (∀ k,∑ i,blocks J m i k=W k-2*y k) ∧ ok W (y+blend a (blocks J m)) := by
  refine ⟨fun k => ?_,fun i => ?_,?_⟩
  · simp only [blocks,←mul_sum,rows]
    rcases sign k with ⟨e,g⟩|⟨e,g⟩ <;> rw [e,g] <;> ring
  · have h := sum_le_sum (s:=univ) fun j _ => mul_le_of_le_one_left (n i j) (box j).2
    rw [rows] at h
    have f := sum_nonneg (s:=univ) fun j _ => mul_nonneg (box j).1 (n i j)
    rcases sign i with ⟨e,g⟩|⟨e,g⟩ <;> simp only [Pi.add_apply,blend,blocks,e,g,
      neg_neg,neg_one_mul,one_mul,mul_neg,sum_neg_distrib] <;> constructor <;>linarith
  unfold mass blend blocks
  simp only [Pi.add_apply,sum_add_distrib,neg_mul,mul_neg,sum_neg_distrib]
  rw [sum_comm (f:=fun i j => a j*(J i*m i j))]
  simp only [←mul_sum,bal,mul_zero,sum_const_zero,neg_zero,add_zero]
  exact quota

theorem moment88 (s : ∀ i j,A i j=A j i) (J x v : V → ℝ) (m : V → I → ℝ)
    (r : I → ℝ) (l : ℝ) (rows : ∀ i,∑ j,m i j=W i)
    (bal : ∀ j,∑ i,J i*m i j=0) (mom : ∀ i,∑ j,r j*m i j=W i*v i)
    (tot : ∀ k,∑ i,blocks J m i k=W k-x k) :
    let h := fun i => J i*W i*v i
    let p := fun i => J i*(l-T A x i)
    links A W (blocks J m) r=B A h h+(∑ i,W i*p i*v i^2)+
      ∑ i,∑ j,p i*m i j*(r j-v i)^2 := by
  let p := fun i => J i*(l-T A x i)
  let h := fun i => J i*W i*v i
  have b : blend r (blocks J m)=fun i => -h i := by
    funext i
    have e (j) : r j*blocks J m j i= -J i*(r j*m i j) := by unfold blocks;ring
    simp only [blend,e,←mul_sum,mom,h];ring
  have q : B A (fun i => -h i) (fun i => -h i)=B A h h := by simp [B,T,sum_neg_distrib]
  have f (j) : B A (blocks J m j) x=∑ i,p i*m i j := by
    have e (i) : p i*m i j=l*(J i*m i j)+blocks J m j i*T A x i := by unfold p blocks;ring
    simp only [e,sum_add_distrib,←mul_sum,bal,mul_zero,zero_add,B]
  have k (i j) : p i*m i j*(r j-v i)^2=r j^2*(p i*m i j)-
      (2*p i*v i)*(r j*m i j)+(p i*v i^2)*m i j := by ring
  dsimp only
  rw [expansion88 s _ _ _ tot,b,q]
  change _+_=_+(∑ i,W i*p i*v i^2)+∑ i,∑ j,p i*m i j*(r j-v i)^2
  rw [add_assoc]
  congr 1
  simp only [f,mul_sum]
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [k,sum_sub_distrib,sum_add_distrib,←mul_sum,mom,rows]
  ring

end AuditXIII
