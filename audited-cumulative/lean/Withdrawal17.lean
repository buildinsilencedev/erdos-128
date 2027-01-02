import Wall16
import Reserve16
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {I : Type} [Fintype I]
def priced17 (A : V → V → ℝ) (l : ℝ) (x : V → ℝ) := Q A x-l*mass x

theorem massBlend17 (p : I → ℝ) (y : I → V → ℝ) :
    mass (blend p y)=∑ i,p i*mass (y i) := by
  unfold mass blend
  simp only [mul_sum]
  rw [sum_comm]

theorem distributedK8 (s : ∀ i j,A i j=A j i) (l : ℝ) (x : V → ℝ)
    (p : I → ℝ) (y : I → V → ℝ) (one : ∑ i,p i=1)
    (pure : ∀ i,Q A (y i)=0) :
    priced17 A l (x-blend p y)=(∑ i,p i*priced17 A l (x-y i))+Q A (blend p y) := by
  have eq (z : V → ℝ) : priced17 A l (x-z)=
      priced17 A l x + Q A z - B A z x + l*mass z := by
    unfold priced17
    rw [diffQ s,massSub16,symmetry s x z]
    ring
  simp only [eq,pure,add_zero,lin,massBlend17,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,←sum_mul,one,one_mul]
  simp only [mul_left_comm l, mul_sum]
  ring

theorem fullSimplex (s : ∀ i j,A i j=A j i) (a0 : ∀ i j,0≤A i j)
    (l c : ℝ) (x : V → ℝ) (p : I → ℝ) (y : I → V → ℝ) (one : ∑ i,p i=1)
    (np : ∀ i,0≤p i) (ny : ∀ i j,0≤y i j) (pure : ∀ i,Q A (y i)=0)
    (okv : ∀ i,c≤priced17 A l (x-y i)) :
    c≤priced17 A l (x-blend p y) ∧
    (priced17 A l (x-blend p y)=c →
      Q A (blend p y)=0 ∧ ∀ i,0<p i → priced17 A l (x-y i)=c) := by
  have b := qn a0 (x:=blend p y) (fun j => sum_nonneg fun i _ => mul_nonneg (np i) (ny i j))
  have e : ∑ i,p i*c=c := by rw [←sum_mul,one,one_mul]
  have ub (i : I) (_ : i∈univ) := mul_le_mul_of_nonneg_left (okv i) (np i)
  have h := sum_le_sum ub
  rw [distributedK8 s l x p y one pure]
  refine ⟨by linarith,fun he => ⟨by linarith,?_⟩⟩
  intro i hi
  by_contra ne
  have st := sum_lt_sum ub ⟨i,mem_univ i,mul_lt_mul_of_pos_left (lt_of_le_of_ne (okv i) (Ne.symm ne)) hi⟩
  linarith

theorem classifyK8 (a b u v D : ℝ) 
    (quota : a+b=u+v-D) (forbidden : (u-a)*(v-b)=0) :
    (a=u ∧ b=v-D) ∨ (a=u-D ∧ b=v) := by
  rcases mul_eq_zero.mp forbidden with e|e
  · left;constructor <;> linarith
  right;constructor <;> linarith

theorem reserveK7 (theta h U Vv p r : ℝ) (a : r-(theta-min theta h)*U≤p)
    (b : r-(theta-min theta h)*Vv≤p) :
    r-max (theta-h) 0*min U Vv≤p := by
  have eq : max (theta-h) 0=theta-min theta h := by
    rcases le_total theta h with e|e
    · rw [max_eq_right (by linarith),min_eq_left e];ring
    rw [max_eq_left (by linarith),min_eq_right e]
  rw [eq]
  rcases le_total U Vv with e|e
  · rwa [min_eq_left e]
  rwa [min_eq_right e]

theorem returnK11 (s : ∀ i j,A i j=A j i) (D J L : V → ℝ) (r : V → ℝ) (t : ℝ)
    (pj : Q A J=0) (pl : Q A L=0) :
    let reward := fun x : V → ℝ => (∑ i,x i*r i)-Q A x
    reward D-reward (step D (J-L) t)=
      t*((∑ i,L i*r i)-B A L D-((∑ i,J i*r i)-B A J D))-t^2*B A J L := by
  dsimp only
  rw [stepQ s,diffQ s,pj,pl,symmetry s (J-L) D,bsub16,symmetry s D J,symmetry s D L]
  simp only [step,Pi.sub_apply,add_mul,mul_assoc,sub_mul,mul_sub,sum_add_distrib,
    sum_sub_distrib,←mul_sum]
  ring

theorem poolT7 (s : ∀ i j,A i j=A j i) (O D E r : V → ℝ)
    (m x y l : ℝ) (mx : mass D=x) (my : mass E=y)
    (cost : Q A (D+E)=0) (unit : mass r=1) (loopless : Q A r=0)
    (price : B A r O=l) (miss : B A r D=0) (see : B A r E=y) :
    mass (step (O+(D+E)) r (m-x-y))=mass O+m ∧
    Q A (step (O+(D+E)) r (m-x-y))=
      Q A O+B A O D+B A O E+(m-x-y)*(l+y) := by
  constructor
  · rw [stepMass,massAdd16,massAdd16,mx,my,unit];ring
  rw [stepQ s,qadd s,badd,badd,badd,cost,price,miss,see,loopless];ring

theorem reflectedJ1 (a t u v w x : ℝ) (ap : 0<a) (hi : a+t<u)
    (low : 0<w) (spare : v=w+a) (start : 0≤x) (stop : x≤t) :
    0<u-x ∧ 0<w+x ∧ w+x<v+x ∧
    0<u-a-x ∧ u-a-x<u-x ∧ 0<v+x ∧
    u-x+(w+x)=u+w ∧ u-a-x+(v+x)=u+w := by
  repeat' apply And.intro
  all_goals linarith

theorem strictInterior (t x c : ℝ) (p : 0<t) (l : 0<x) (u : x<t)
    (A B : ℝ) (non : 0≤B) (pos : 0<A) (law : c*t=(t-x)*A+x*B) : 0<c := by
  apply pos_of_mul_pos_left _ p.le
  rw [law]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr u) pos) (mul_nonneg l.le non)


end AuditXVII
