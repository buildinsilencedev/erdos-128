import LayersX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

def zMass (W J v : V → ℝ) (i : V) := J i*W i*v i
def discrepancy (A : V → V → ℝ) (W J v : V → ℝ) :=
  ∑ i,∑ j,J i*W i*(A i j*(J j*W j))*(joint (v i) (v j)-v i*v j)

theorem level70 {I : Type} [Fintype I] (A : V → V → ℝ) (W J p v : V → ℝ)
    (a : I → ℝ) (L : I → V → ℝ)
    (h : ∀ i, (∑ k,a k*L k i)=v i^2)
    (g : ∀ i j,(∑ k,a k*(L k i*L k j))=joint (v i) (v j)) :
    (∑ k,a k*(∑ i,zMass W J (L k) i))=(∑ i,J i*W i*v i^2) ∧
    (∑ k,a k*((∑ i,p i*W i*L k i)+B A (zMass W J (L k)) (zMass W J (L k))))=
      (∑ i,p i*W i*v i^2)+B A (zMass W J v) (zMass W J v)+discrepancy A W J v := by
  have lin (b : V → ℝ) : (∑ k,a k*(∑ i,b i*W i*L k i))=(∑ i,b i*W i*v i^2) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [←h,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine ⟨lin J,?_⟩
  simp only [mul_add,sum_add_distrib,lin]
  rw [add_assoc]
  congr 1
  unfold discrepancy B T zMass
  simp only [mul_sum]
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [←g]
  have e (k) : a k*(J i*W i*L k i*(A i j*(J j*W j*L k j)))=
      J i*W i*(A i j*(J j*W j))*(a k*(L k i*L k j)) := by ring
  simp only [e,←mul_sum]
  ring

theorem field70 (A : V → V → ℝ) (W x J h : V → ℝ) (l : ℝ)
    (p : ∀ i,0<W i) (pm : ∀ i,J i=1 ∨ J i= -1) :
    let v := fun i => J i*h i/W i
    (∑ i,J i*W i*v i^2)=slope W J h ∧
    (∑ i,J i*(l-T A x i)*W i*v i^2)+B A (zMass W J v) (zMass W J v)=
      H A (diag A W x J l) h := by
  let v := fun i => J i*h i/W i
  have e : zMass W J v=h := by
    funext i
    unfold zMass v
    have := p i
    rcases pm i with g|g <;> rw [g] <;> field_simp
  dsimp only
  constructor
  · refine sum_congr rfl fun i _ => ?_
    have := p i
    rcases pm i with g|g <;> rw [g] <;> field_simp
  change _+B A (zMass W J v) (zMass W J v)=_
  rw [e,add_comm]
  unfold H
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold diag
  have := p i
  rcases pm i with g|g <;> rw [g] <;> field_simp

end AuditXII
