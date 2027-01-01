import LocalEdge
import Correction
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

def wt (A : V → V → ℝ) (p : V → ℝ) (i j : V) := p i*(A i j*p j)
def num (A : V → V → ℝ) (p z : V → ℝ) :=
  -B A (p*z) (p*z)-(B A p p-c)*innerP p z z

theorem lapCalc (A : V → V → ℝ) (p d : V → ℝ) (i : V) :
    lap (wt A p) d i=p i*(T A p i*d i-action A p d i) := by
  unfold lap wt action T
  simp only [Pi.mul_apply,sum_mul,mul_sub,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem actionSub (A : V → V → ℝ) (p v w : V → ℝ) (a : ℝ) (i : V) :
    action A p (fun j => a*v j-w j) i=a*action A p v i-action A p w i := by
  unfold action T
  simp only [Pi.mul_apply,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem assemble50 (p d v t w l : V → ℝ) (r Z : ℝ)
    (rv : ∀ i,d i=v i+r) (rt : ∀ i,t i=w i-(r-c)*v i+Z+r*d i)
    (rl : ∀ i,l i=p i*(d i*d i-t i))
    (z : ∑ i,p i*v i=0) (u : ∑ i,p i*w i=0)
    (o : ∑ i,l i=0) (m : ∑ i,p i=1) :
    let U := ∑ i,p i*(d i*v i^2)
    let V2 := ∑ i,p i*v i^2
    let vw := ∑ i,p i*(v i*w i)
    let dw := ∑ i,p i*(d i*v i*w i)
    let ww := ∑ i,p i*w i^2
    let E := ∑ i,l i*d i
    let D := ∑ i,p i*d i*d i
    let C := ∑ i,p i*d i*t i
    2*(∑ i,l i*t i)-r*E-(r-c)*(D-E)+C-c*D =
      c*(1+(r-c))*V2+c*U+(1-r+3*(r-c))*vw+2*dw-2*ww := by
  have a (i) : l i*d i = p i*(d i*v i^2)-p i*(v i*w i)+(r-c)*(p i*v i^2)-
      Z*(p i*v i)+r*l i := by rw [rl,rt,rv]; ring
  have b (i) : l i*t i=p i*(d i*v i*w i)-p i*w i^2+(r-c)*(p i*(v i*w i))-
      Z*(p i*w i)-(r-c)*(l i*d i)+((r-c)*r+Z)*l i+r*(l i*d i) := by
    rw [rl,rt,rv]; ring
  have e (i) : p i*d i*t i=r*(p i*d i*d i)+p i*(v i*w i)-(r-c)*(p i*v i^2)+
      Z*(p i*v i)+r*(p i*w i)-r*(r-c)*(p i*v i)+(r*Z)*p i := by rw [rt,rv]; ring
  have g (i) : l i=p i*v i^2+(2*r-c)*(p i*v i)-p i*w i-Z*p i := by rw [rl,rt,rv]; ring
  have k := o
  simp only [g,sum_add_distrib,sum_sub_distrib,←mul_sum,z,u,m] at k
  dsimp only
  simp only [b,e,a,sum_add_distrib,sum_sub_distrib,←mul_sum,z,u,m,o]
  rw [show Z=∑ i,p i*v i^2 by linarith]
  ring

theorem psdX {A : V → V → ℝ} (s : ∀ i j,A i j=A j i) (p v w : V → ℝ)
    (L Z : ℝ) (vw : ∀ i,action A p v i=w i-(B A p p-c)*v i+Z)
    (z : ∑ i,p i*v i=0) (u : ∑ i,p i*w i=0)
    (h : innerP p w (action A p w) ≤ L*innerP p w w) :
    let k := L+B A p p-c;
    -num A p (fun i => k*v i-w i) ≤
      k*(k*(∑ i,p i*(v i*w i))-(∑ i,p i*w i^2)) := by
  let k := L+B A p p-c
  let y := fun i => k*v i-w i
  have e (i) : (p*y) i*action A p y i+(B A p p-c)*(p i*y i*y i) =
      k*(k*(p i*(v i*w i))-p i*w i^2)-(L*(p i*w i*w i)-p i*w i*action A p w i)
      +k*(p i*w i*action A p v i-p i*v i*action A p w i)
      +k^2*Z*(p i*v i)-2*k*Z*(p i*w i) := by
    unfold y
    rw [actionSub,vw]
    simp only [Pi.mul_apply]
    unfold k
    ring
  have a := congrArg (fun f : V → ℝ => ∑ i,f i) (funext e)
  have b := balance s p v w
  unfold innerP at h b
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,z,u,b] at a
  change -(- (∑ i,(p*y) i*action A p y i)-(B A p p-c)*(∑ i,p i*y i*y i)) ≤
    k*(k*(∑ i,p i*(v i*w i))-(∑ i,p i*w i^2))
  linarith only [a,h]

end AuditXII
