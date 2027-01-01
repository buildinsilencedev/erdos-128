import LapX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]
variable {A : V → V → ℝ} {p : V → ℝ}
variable (s : ∀ i j,A i j=A j i) (bA : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)

omit [Fintype V] in
include s in
theorem ws (i j : V) : wt A p i j=wt A p j i := by unfold wt; rw [s]; ring

theorem rowW (i : V) : (∑ j,wt A p i j)=p i*T A p i := by simp [wt,T,mul_sum]

include s bA tf m in
theorem sumsX :
    let d := T A p
    let l := lap (wt A p) d
    let t := action A p d
    let E := ∑ i,l i*d i
    let D := ∑ i,p i*d i*d i
    let X := 2*edge (wt A p) (fun i j => B A (p*A i) (p*A j))
    edge (wt A p) (fun i j => innerP p (diff A p i j) (diff A p i j))=D-E ∧
    edge (wt A p) (fun i j => num A p (diff A p i j))=
      X+2*(∑ i,l i*t i)-B A p p*E-(B A p p-c)*(D-E) := by
  let d := T A p
  let t := action A p d
  have h (i j) : wt A p i j*innerP p (diff A p i j) (diff A p i j) =
      wt A p i j*(d i+d j-(d i-d j)^2) := by
    rcases bA i j with e|e
    · simp [wt,e]
    rw [edgeVar bA tf p m i j e]
  have h1 := edgeNorm _ (ws (p:=p) s) d
  simp only [rowW] at h1
  have h2 := edgeEnergy _ (ws (p:=p) s) d t (fun i j => B A (p*A i) (p*A j)) (B A p p)
  dsimp only
  constructor
  · unfold edge
    simp only [h]
    exact h1
  have a (i j) : wt A p i j*num A p (diff A p i j)=
      wt A p i j*(2*B A (p*A i) (p*A j)+2*(d i-d j)*(t i-t j)-B A p p*(d i-d j)^2)-
      (B A p p-c)*(wt A p i j*(d i+d j-(d i-d j)^2)) := by
    unfold num
    rw [mul_sub,localEnergy s bA tf p i j, mul_left_comm (wt A p i j) (B A p p-c),h]
  unfold edge at *
  simp only [a,sum_sub_distrib,←mul_sum]
  unfold t d at *
  linarith only [h2,congrArg (fun x => (B A p p-c)*x) h1]

include s bA n m in
theorem normsX (u : B A p p ≤ 1/2) :
    (B A p p)^3 ≤ (∑ i,p i*T A p i*T A p i)-(∑ i,lap (wt A p) (T A p) i*T A p i) := by
  let d := T A p
  let W := fun i j => p i*p j
  have e := dirichlet W (fun i j => mul_comm _ _) d d
  have f (i) : lap W d i=p i*(d i-B A p p) := by
    simp only [lap,W,mul_sub,mul_assoc,sum_sub_distrib,←mul_sum,←sum_mul,m,one_mul]
    unfold B d
    ring
  have h : edge (wt A p) (fun i j => (d i-d j)*(d i-d j)) ≤
      edge W (fun i j => (d i-d j)*(d i-d j)) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
    rcases bA i j with a|a <;> simp [wt,W,a,mul_nonneg (n i) (n j)]
  rw [dirichlet _ (ws s),e] at h
  have k (i) : lap W d i*d i=p i*d i*d i-B A p p*(p i*d i) := by rw [f];ring
  simp only [k,sum_sub_distrib,←mul_sum] at h
  change (∑ i,lap (wt A p) d i*d i) ≤ (∑ i,p i*d i*d i)-B A p p*B A p p at h
  unfold d at h
  nlinarith [mul_nonneg (sq_nonneg (B A p p)) (show 0≤1-B A p p by linarith)]

end AuditXII
