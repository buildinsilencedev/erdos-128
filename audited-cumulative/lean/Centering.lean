import Branches
import EdgeSums
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def innerP (p v w : V → ℝ) := ∑ i,p i*v i*w i
def center (p v : V → ℝ) (i : V) := v i-(∑ j,p j*v j)
def action (A : V → V → ℝ) (p v : V → ℝ) := T A (p*v)

theorem centered (p v : V → ℝ) (m : ∑ i,p i=1) :
    (∑ i,p i*center p v i)=0 := by
  simp only [center,mul_sub,sum_sub_distrib,←sum_mul,m,one_mul,sub_self]

theorem degreeCenter {A : V → V → ℝ} (sym : ∀ i j,A i j=A j i)
    (p : V → ℝ) (m : ∑ i,p i=1) :
    let d := T A p
    let v := center p d
    let u := action A p v
    (∑ i,p i*u i)=innerP p v v := by
  let d := T A p
  let v := center p d
  change B A p (p*v)=innerP p v v
  rw [symmetry sym]
  unfold B innerP
  have e (i) : p i*v i*v i=(p*v) i*T A p i-p i*v i*(∑ j,p j*d j) := by
    unfold v center d
    simp only [Pi.mul_apply]
    ring
  simp only [e,sum_sub_distrib,←sum_mul,show (∑ i,p i*v i)=0 from centered p d m,zero_mul,sub_zero]

theorem correctionCenter (p v f : V → ℝ) (m : ∑ i,p i=1) (q : (∑ i,p i*v i)=0)
    (L : ℝ) : (∑ i,p i*(L*v i-center p f i))=0 := by
  have e (i) : p i*(L*v i-center p f i)=L*(p i*v i)-p i*center p f i := by ring
  simp only [e,sum_sub_distrib,←mul_sum,q,centered p f m,mul_zero,sub_zero]

theorem edgeCenter (A : V → V → ℝ) (p : V → ℝ) (m : ∑ i,p i=1) (i j : V) :
    (∑ k,p k*(A i k-A j k-(T A p i-T A p j)))=0 := by
  have e (k) : p k*(A i k-A j k-(T A p i-T A p j))=
      A i k*p k-A j k*p k-p k*(T A p i-T A p j) := by ring
  simp only [e,sum_sub_distrib,←sum_mul,m,one_mul]
  unfold T
  ring

theorem varianceEdge (p v : V → ℝ) (m : ∑ i,p i=1) :
    innerP p (center p v) (center p v)=innerP p v v-(∑ i,p i*v i)^2 := by
  let t := ∑ i,p i*v i
  have e (i) : p i*center p v i*center p v i=p i*v i*v i-
      (p i*v i)*(2*t)+p i*t^2 := by unfold center t; ring
  simp only [innerP,e,sum_add_distrib,sum_sub_distrib,←sum_mul,m]
  unfold t
  ring

theorem list49 {A : V → V → ℝ} {p : V → ℝ} (r : c < B A p p) (s : supply A p) :
    ∃ y : V → ℝ,(∑ j,y j)=0 ∧ 0 < norm p y ∧ (B A p p-c)*norm p y ≤ -B A y y := by
  obtain ⟨I,inst,a,y,n,_,h,q,z⟩ := s
  obtain ⟨i,b⟩ := centeredList A p a y n h r q z
  exact ⟨_,b⟩

end CenterXI
