import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def T (A : V → V → ℝ) (x : V → ℝ) (i : V) := ∑ j,A i j*x j
def B (A : V → V → ℝ) (x y : V → ℝ) := ∑ i,x i*T A y i
def H (A : V → V → ℝ) (D x : V → ℝ) := B A x x+∑ i,D i*x i^2
def legal (W x : V → ℝ) := (∑ i,x i)=1 ∧ ∀ i,0 ≤ x i ∧ x i ≤ 2*W i
def price (A : V → V → ℝ) (W x : V → ℝ) (l : ℝ) :=
  ∀ i,(0 < x i → T A x i ≤ l) ∧ (x i < 2*W i → l ≤ T A x i)
def gap (A : V → V → ℝ) (W x : V → ℝ) (l : ℝ) (i : V) := |T A x i-l|/W i

variable {A : V → V → ℝ} {W x : V → ℝ} {l : ℝ}
theorem symmetry (sym : ∀ i j,A i j=A j i) (x y : V → ℝ) :
    B A x y=B A y x := by
  unfold B T
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]; ring

theorem plus (sym : ∀ i j,A i j=A j i) (x y : V → ℝ) :
    B A (x+y) (x+y)=B A x x+B A y y+2*B A x y := by
  have h := symmetry sym x y
  unfold B T at *
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  linarith

theorem stat (p : ∀ i,0<W i) (v : legal W x) (q : price A W x l) (i : V) :
    T A x i+gap A W x l i*(x i-W i)=l ∧ gap A W x l i*x i*(x i-2*W i)=0 := by
  unfold gap
  rcases (v.2 i).1.eq_or_lt with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr ((q i).2 (by linarith [p i]))),←a]
    have := p i
    constructor <;> field_simp <;> ring
  rcases (v.2 i).2.eq_or_lt with b|b
  · rw [abs_of_nonpos (sub_nonpos.mpr ((q i).1 a)),b]
    have := p i
    constructor <;> field_simp <;> ring
  simp [le_antisymm ((q i).1 a) ((q i).2 b)]

theorem expand (sym : ∀ i j,A i j=A j i) (p : ∀ i,0<W i)
    (v : legal W x) (q : price A W x l) (y : V → ℝ) (m : ∑ i,y i=1) :
    B A y y-B A x x=H A (gap A W x l) (y-x)+
      ∑ i,gap A W x l i*y i*(2*W i-y i) := by
  let D := gap A W x l
  have e (i) : D i*((y-x) i)^2+D i*y i*(2*W i-y i) =
      2*((y-x) i*T A x i)-2*l*((y-x) i) := by
    obtain ⟨a,b⟩ := stat p v q i
    unfold D
    simp only [Pi.sub_apply]
    linarith only [b,congrArg (fun t => 2*(y i-x i)*t) a]
  have z := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    show (∑ i,(y-x) i)=0 by simp [sum_sub_distrib,m,v.1]] at z
  have h := plus sym (y-x) x
  rw [sub_add_cancel] at h
  unfold H
  change _ = B A (y-x) (y-x)+(∑ i,D i*((y-x) i)^2)+_
  change _ = 2*B A (y-x) x-2*l*0 at z
  unfold D at *
  linarith

end CenterXI
