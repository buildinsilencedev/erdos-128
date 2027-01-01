import UniformX
import PairsX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

variable {U : Type} [Fintype U]
def push (π : U → V) (w : U → ℝ) (i : V) := ∑ k,if π k=i then w k else 0
def up (π : U → V) (A : V → V → ℝ) (i j : U) := A (π i) (π j)

theorem dotPush (π : U → V) (w : U → ℝ) (f : V → ℝ) :
    (∑ i,push π w i*f i)=∑ k,w k*f (π k) := by
  simp only [push,sum_mul]
  rw [sum_comm]
  simp

theorem pushMass (π : U → V) (w : U → ℝ) : (∑ i,push π w i)=∑ k,w k := by
  simpa using dotPush π w (fun _ => 1)

theorem pushB (π : U → V) (A : V → V → ℝ) (w : U → ℝ) :
    B A (push π w) (push π w)=B (up π A) w w := by
  unfold B
  rw [dotPush]
  refine sum_congr rfl fun i _ => ?_
  have e := dotPush π w (A (π i))
  simpa only [T,up,mul_comm] using congrArg (fun t => w i*t) e

theorem project (π : U → V) (A : V → V → ℝ) (w y : U → ℝ) (h : half w y) :
    half (push π w) (push π y) ∧ B A (push π y) (push π y)=B (up π A) y y := by
  refine ⟨⟨(pushMass π y).trans h.1,fun i => ?_⟩,pushB π A y⟩
  exact ⟨sum_nonneg fun k _ => by split;exact (h.2 k).1;exact le_rfl,
    sum_le_sum fun k _ => by split;exact (h.2 k).2;exact le_rfl⟩

def cap (W x : V → ℝ) (i : V × Bool) := if i.2 then x i.1/2 else W i.1-x i.1/2

theorem splitX (v : legal W x) (m : ∑ i,W i=1) (A : V → V → ℝ) :
    ∃ (I : Type) (_ : Fintype I) (π : I → V) (w y j : I → ℝ),
      push π w=W ∧ push π y=x ∧ (∀ i,0<w i) ∧ (∑ i,w i=1) ∧ legal w y ∧
      (∀ i,y i=w i*(1+j i)) ∧ (∀ i,j i=1 ∨ j i= -1) ∧ twins (up π A) w j := by
  let S := {i : V × Bool // 0<cap W x i}
  let I := S × Bool
  let π : I → V := fun i => i.1.val.1
  let w : I → ℝ := fun i => cap W x i.1.val/2
  let j : I → ℝ := fun i => if i.1.val.2 then 1 else -1
  let y : I → ℝ := fun i => w i*(1+j i)
  have h (k : V × Bool) : 0≤cap W x k := by
    unfold cap
    split <;> linarith [(v.2 k.1).1,(v.2 k.1).2]
  have g (f : Bool → ℝ) (i : V) :
      push π (fun k => w k*f k.1.val.2) i=cap W x (i,true)*f true+cap W x (i,false)*f false := by
    let F := fun k : V × Bool => if k.1=i then cap W x k*f k.2 else 0
    have e : push π (fun k => w k*f k.1.val.2) i=∑ k : S,F k.val := by
      unfold push
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool]
      unfold π w F
      split <;> ring
    rw [e,←Finset.sum_subtype (univ.filter (fun k => 0<cap W x k)) (by simp) F]
    have a : (∑ k ∈ univ.filter (fun k => 0<cap W x k),F k)=∑ k,F k := by
      refine sum_subset (filter_subset _ _) fun k _ u => ?_
      have z : cap W x k=0 := le_antisymm (le_of_not_gt (by simpa using u)) (h k)
      simp [F,z]
    rw [a,Fintype.sum_prod_type]
    simp [F]
  have pw : push π w=W := by
    funext i
    have e := g (fun _ => 1) i
    simp only [mul_one,cap,ite_true,Bool.false_eq_true,ite_false] at e
    rw [e]; ring
  have py : push π y=x := by
    funext i
    have e := g (fun b => 1+(if b then 1 else -1)) i
    unfold y j
    rw [e]
    simp [cap];ring
  have p (i : I) : 0<w i := half_pos i.1.property
  have pm (i : I) : j i=1 ∨ j i= -1 := by unfold j;split <;> simp
  refine ⟨I,inferInstance,π,w,y,j,pw,py,p,by rw [←pushMass π,pw,m],
    ⟨by rw [←pushMass π,py,v.1],fun i => ?_⟩,fun i => rfl,pm,?_⟩
  · unfold y
    rcases pm i with e|e <;> rw [e] <;> constructor <;> linarith [p i]
  let σ : Equiv.Perm I := ⟨fun i => (i.1,!i.2),fun i => (i.1,!i.2),by intro i;simp,by intro i;simp⟩
  refine ⟨σ,fun i => if i.2 then 1 else -1,fun i => by dsimp only; split <;> simp,
    fun i => ?_,fun i => rfl,fun i => rfl,fun i j => rfl⟩
  change (if !i.2 then (1:ℝ) else -1)= -(if i.2 then 1 else -1)
  cases i.2 <;> simp

theorem lift67 (v : legal W x) (m : ∑ i,W i=1) (s : ∀ i j,A i j=A j i)
    (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (cost : 4/25 ≤ B A x x) :
    ∃ (I : Type) (_ : Fintype I) (π : I → V) (w y j h : I → ℝ),
      push π w=W ∧ push π y=x ∧ (∀ i,0<w i) ∧ (∑ i,w i=1) ∧ legal w y ∧
      (∀ i,y i=w i*(1+j i)) ∧ (∀ i,j i=1 ∨ j i= -1) ∧ twins (up π A) w j ∧
      box w h ∧ slope w j h=0 ∧ ∀ l,value (up π A) w y j l h≤ -(1/(2*10^15)) := by
  obtain ⟨I,inst,π,w,y,j,pw,py,p,mw,vy,sat,pm,t⟩ := splitX v m A
  have c : 4/25 ≤ B (up π A) y y := by rw [←pushB,py];exact cost
  obtain ⟨h,z,g⟩ := (full67 t (fun i j => s _ _) (fun i j => bi _ _)
    (fun i j k => tf _ _ _) p mw vy sat pm c).1
  exact ⟨I,inst,π,w,y,j,h,pw,py,p,mw,vy,sat,pm,t,z,g⟩

end AuditXII
