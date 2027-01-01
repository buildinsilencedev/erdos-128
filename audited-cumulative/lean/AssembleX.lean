import DegreeX
import PathsX
import EdgesX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]
variable {A : V → V → ℝ} {p : V → ℝ}
variable (s : ∀ i j,A i j=A j i) (bA : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)

set_option maxHeartbeats 1600000
def corr (A : V → V → ℝ) (p : V → ℝ) (L : ℝ) (i : V) :=
  let v := center p (T A p)
  L*v i-center p (action A p v) i

include s bA tf n m in
theorem full48 (r : c < B A p p) :
    let d := T A p
    let v := center p d
    let P := 2*edge (wt A p) (fun i j => B A (p*A i) (p*A j))-
      (∑ i,p i*d i*action A p d i)+c*(∑ i,p i*d i*d i)
    B A p p ≤ 1/2 ∧ ∃ L K : ℝ, 0<L ∧ L≤1/2 ∧ 0<K ∧ K≤12 ∧ 0 ≤ P ∧
      P+c*(∑ i,p i*(d i*v i^2))+9/1000*(∑ i,p i*v i^2) ≤
      edge (wt A p) (fun i j => num A p (diff A p i j))+K*num A p (corr A p L) := by
  obtain ⟨ub,L,M,a,K,h,lp,lu,ls,mu⟩ := rowsX bA tf n m r
  refine ⟨ub,L,K,lp,lu,h.2.1,h.2.2.1,slackX s bA tf n m,?_⟩
  let d := T A p
  let v := center p d
  let t := action A p d
  let ρ := B A p p
  let Z := ∑ i,p i*action A p v i
  let w := fun i => center p (action A p v) i+(ρ-c)*v i
  let l := lap (wt A p) d
  have z := centered p d m
  have u : ∑ i,p i*w i=0 := by
    have e (i) : p i*w i=p i*center p (action A p v) i+(ρ-c)*(p i*v i) := by unfold w; ring
    simp only [e,sum_add_distrib,←mul_sum,centered p _ m,show ∑ i,p i*v i=0 from z,mul_zero,add_zero]
  have o : ∑ i,l i=0 := by
    have q := dirichlet _ (ws (p:=p) s) d (fun _ => 1)
    simpa [edge,l] using q.symm
  have rv (i) : d i=v i+ρ := by unfold v center ρ B d; ring
  have vw (i) : action A p v i=w i-(B A p p-c)*v i+Z := by unfold w center Z ρ; ring
  have rt (i) : t i=w i-(ρ-c)*v i+Z+ρ*d i := by
    rw [show w i-(ρ-c)*v i+Z=action A p v i from (vw i).symm]
    unfold t action
    change T A (p*d) i=T A (p*v) i+ρ*T A p i
    simp only [T,Pi.mul_apply,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [rv j];ring
  have e := assemble50 p d v t w l ρ Z rv rt (lapCalc A p d) z u o m
  have y := young p v w d M a h.1 n (fun i => ⟨(unitD bA n m i).1,mu i⟩)
  have sc := schur s (fun i j => by rcases bA i j with f|f <;> simp [f]) p n L lp
    (fun i => (rowBound s bA tf p n i).trans ls) w
  have ps := psdX s p v w L Z vw z u sc
  have cy : corr A p L=(fun i => (L+B A p p-c)*v i-w i) := by
    funext i
    change L*v i-center p (action A p v) i=_
    unfold w ρ
    ring
  rw [cy]
  refine correction _ _ _ _ _ _ _ _ _ _ _ _ _ h
    (sum_nonneg fun i _ => mul_nonneg (n i) (sq_nonneg _)) ?_ y ps
  rw [(sumsX s bA tf m).2]
  dsimp only at e ⊢
  unfold l t v d ρ at e
  linarith only [e]

end AuditXII
