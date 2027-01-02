import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXII
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

theorem action (x : ℝ) (lo : 0≤x) (hi : x≤1) :
    0≤1-x ∧ 1-x≤1 := ⟨by linarith,by linarith⟩

theorem pullback (y t f W : V → ℝ) (m : ℝ)
    (bound : ∀ i,0≤y i ∧ 0≤t i ∧ t i≤W i-y i)
    (restore : ∑ i,t i=m/2+∑ i,f i) (half : ∑ i,(y i+f i)=(1-m)/2) :
    (∀ i,0≤y i+t i ∧ y i+t i≤W i) ∧ ∑ i,(y i+t i)=1/2 := by
  rw [sum_add_distrib] at half
  refine ⟨fun i => ⟨add_nonneg (bound i).1 (bound i).2.1,by linarith [(bound i).2.2]⟩,?_⟩
  rw [sum_add_distrib];linarith

theorem midpoint (a b x y : ℝ) :
    (a+x)*(b+y)-a*b=x*(b+y/2)+y*(a+x/2) := by ring

theorem signed (a b x m p : ℝ) :
    (1-x)*a+x*b-4*p*(1-m/2)=
       2*(a/2-2*p*(1-m/2))-x*(a-b) := by ring

theorem H1 (S d Z A : V → ℝ) (m p q Q k h : ℝ)
    (mass : ∑ i,S i*d i=m)
    (inc : q-k-(Q-h)=∑ i,S i*Z i)
    (score : ∀ i,A i=Z i-d i*(2*p*(1-m/2))) :
    q-Q-p*(2*m-m^2)=k-h+∑ i,S i*A i := by
  simp only [score,mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,mass]
  linarith

theorem fixedPoint (x D : V → ℝ) (a r : ℝ)
    (n : ∀ i,0≤x i) (law : ∑ i,x i=1) (avg : ∑ i,x i*D i=a)
    (regret : r=∑ i,max (a-D i) 0)
    (fp : ∀ i,x i*(1+r)=x i+max (a-D i) 0) :
    r=0 ∧ (∀ i,a≤D i) ∧ ∀ i,0<x i → D i=a := by
  have eq (i : V) : x i*r=max (a-D i) 0 := by linarith [fp i]
  have nn (i : V) := le_max_right (a-D i) 0
  have zero : r=0 := by
    have rn : 0≤r := regret.symm ▸ sum_nonneg fun i _ => nn i
    by_contra e
    have rp := lt_of_le_of_ne rn (Ne.symm e)
    obtain ⟨j,hj⟩ : ∃ j,0<x j := by
      by_contra! z
      linarith [sum_nonpos (s:=univ) fun i _ => z i]
    have lt (i : V) (p : 0<x i) : x i*D i<x i*a := by
      have u := mul_pos p rp
      rw [eq] at u
      exact mul_lt_mul_of_pos_left (by
        by_contra! g
        rw [max_eq_right (by linarith)] at u;linarith) p
    have v : ∑ i,x i*D i<∑ i,x i*a := by
      refine sum_lt_sum ?_ ⟨j,mem_univ _,lt j hj⟩
      intro i _
      rcases (n i).eq_or_lt with b|b
      · rw [←b,zero_mul,zero_mul]
      exact (lt i b).le
    rw [avg,←sum_mul,law,one_mul] at v
    exact lt_irrefl _ v
  have low (i : V) : a≤D i := by
    have t := eq i
    rw [zero,mul_zero] at t
    linarith [le_max_left (a-D i) 0]
  refine ⟨zero,low,fun i p => le_antisymm ?_ (low i)⟩
  by_contra! t
  have v := sum_lt_sum (s:=univ) (f:=fun i => x i*a) (g:=fun i => x i*D i)
    (fun j _ => mul_le_mul_of_nonneg_left (low j) (n j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left t p⟩
  rw [avg,←sum_mul,law,one_mul] at v
  exact lt_irrefl _ v

theorem H2 (b p q Q m k h A : ℝ) (id : q-Q-p*(2*m-m^2)=k-h+A) :
    b-p+(q-b)+(p*(1-m)^2-Q)=k-h+A := by linarith

theorem H3 (s a c v : ℝ) (_sn : 0≤s) (plus : v≤s*a) (minus : v≤s*(2*c-a)) :
    v≤s*(c-|a-c|) := by
  rcases le_total a c with t|t
  · rw [abs_of_nonpos (by linarith)];linarith
  rw [abs_of_nonneg (by linarith)];linarith

theorem H7 (b p R F losses K w s A C slack : ℝ)
    (sp : 0<s) (n : 0≤slack)
    (eq : b-p+R+F+losses+slack=K*(w-s)*C+s*A) (own : A≤K*C) :
    b-p+R+F+losses≤K*(w-s)*C+s*A ∧ K*(w-s)*C+s*A≤K*w*C := by
  constructor <;> linarith [mul_le_mul_of_nonneg_left own sp.le]

variable {I : Type} [Fintype I]
theorem quota (S m : I → ℝ) (z : I → V → ℝ) (ξ R : V → ℝ)
    (half : ∑ j,(R j+∑ i,S i*z i j)*ξ j=(1-∑ i,S i*m i)/2) :
    (∑ j,R j*ξ j)+(∑ i,S i*(m i/2+∑ j,z i j*ξ j))=1/2 := by
  have e : ∑ i,S i*(∑ j,z i j*ξ j)=∑ j,(∑ i,S i*z i j)*ξ j := by
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [add_mul,sum_add_distrib] at half
  simp only [mul_add,sum_add_distrib,e,←mul_div_assoc,←sum_div]
  linarith

theorem H1full (S m K : I → ℝ) (z : I → V → ℝ) (ξ H : V → ℝ) (p M : ℝ)
    (mass : ∑ i,S i*m i=M) :
    (∑ i,S i*(m i/2+∑ j,z i j*ξ j)*K i)-
    (∑ j,(∑ i,S i*z i j)*ξ j*H j)-p*(2*M-M^2)=
    ∑ i,S i*(m i*(K i/2-2*p*(1-M/2))+∑ j,z i j*ξ j*(K i-H j)) := by
  have f : (∑ j,(∑ i,S i*z i j)*ξ j*H j)=∑ i,S i*∑ j,z i j*ξ j*H j := by
    simp only [sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [f]
  have g (i : I) : S i*(m i/2+∑ j,z i j*ξ j)*K i-S i*(∑ j,z i j*ξ j*H j)-
      S i*m i*(2*p*(1-M/2)) =
      S i*(m i*(K i/2-2*p*(1-M/2))+∑ j,z i j*ξ j*(K i-H j)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  simp only [←g,sum_sub_distrib,←sum_mul,mass]
  ring

theorem H5 (b p m k h x y g q r : ℝ)
    (id : x-y-p*(2*m-m^2)=k-h+g-q) (lost : h-k=r) :
    b-p+(x-b)+(p*(1-m)^2-y)+r+q=g := by linarith

theorem H6 (u a s t c gap : ℝ)
    (n : 0≤gap) (eq : u+c+gap=s*a-t) : u+c+t≤s*a := by linarith

end AuditXXII
