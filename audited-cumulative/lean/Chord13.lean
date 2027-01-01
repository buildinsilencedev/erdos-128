import Quadratic
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def Q (A : V → V → ℝ) (x : V → ℝ) := B A x x/2
def mass (x : V → ℝ) := ∑ i,x i
def ok (W x : V → ℝ) := (∀ i,0≤x i ∧ x i≤W i) ∧ mass x=1/2
def step (x y : V → ℝ) (t : ℝ) := fun i => x i+t*y i
theorem stepMass (x y : V → ℝ) (t : ℝ) :
    mass (step x y t)=mass x+t*mass y := by simp [step,mass,sum_add_distrib,←mul_sum]
theorem stepB (A : V → V → ℝ) (z x y : V → ℝ) (t : ℝ) :
    B A z (step x y t)=B A z x+t*B A z y := by
  unfold B T step
  simp only [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem stepQ (s : ∀ i j,A i j=A j i) (x y : V → ℝ) (t : ℝ) :
    Q A (step x y t)=Q A x+t*B A y x+t^2*Q A y := by
  unfold Q
  rw [stepB,symmetry s (step _ _ _) x,symmetry s (step _ _ _) y,stepB,stepB,symmetry s x y]
  ring
theorem badd (A : V → V → ℝ) (z x y : V → ℝ) :
    B A z (x+y)=B A z x+B A z y := by
  rw [show x+y=step x y 1 by funext i;simp [step],stepB,one_mul]
theorem qadd (s : ∀ i j,A i j=A j i) (x y : V → ℝ) :
    Q A (x+y)=Q A x+Q A y+B A x y := by unfold Q;rw [plus s];ring
theorem bn (ab : ∀ i j,0≤A i j) {x y : V → ℝ} (u : ∀ i,0≤x i) (v : ∀ i,0≤y i) :
    0≤B A x y := sum_nonneg fun i _ => mul_nonneg (u i)
      (sum_nonneg fun j _ => mul_nonneg (ab i j) (v j))
theorem qn (ab : ∀ i j,0≤A i j) {x : V → ℝ} (u : ∀ i,0≤x i) :
    0≤Q A x := div_nonneg (bn ab u u) (by norm_num)

theorem trials78 (s : ∀ i j,A i j=A j i) (C X Y : V → ℝ) (u v M l L b : ℝ)
    (mp : 0<M) (ch : Q A (C+X)=L+v*l) (cl : Q A (C+Y)=L-u*l)
    (bb : b=M*l-B A X C-Q A X) :
    Q A (step (C+X) X (-v/M))-L=v/M*(b-(1-v/M)*Q A X) ∧
    Q A (step (C+Y) X (u/M))-L=u/M*(B A X Y-b-(1-u/M)*Q A X) := by
  rw [stepQ s,stepQ s,badd,badd,ch,cl,bb]
  unfold Q
  constructor <;> field_simp <;> ring

theorem cheaper79 (u v M m P E b : ℝ) (mp : 0<M) (d : M=m+u+v) (dp : 0<u+v) :
    let x := v/M*(b-(1-v/M)*E)
    let y := u/M*(P-b-(1-u/M)*E)
    min x y=u*v/((u+v)*M^2)*(M*P-(M+m)*E)-
      u/(u+v)*max (x-y) 0-v/(u+v)*max (y-x) 0 := by
  have a (x y : ℝ) : min x y=(u*x+v*y)/(u+v)-u/(u+v)*max (x-y) 0-v/(u+v)*max (y-x) 0 := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      field_simp;ring
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    field_simp;ring
  dsimp only
  rw [a]
  congr 2
  rw [show m=M-u-v by linarith]
  field_simp
  ring

theorem third80 (s : ∀ i j,A i j=A j i) (I R : V → ℝ) (a u v l L q : ℝ)
    (p : 0<1/2+v-a) (ind : Q A I=0) (hi : Q A (I+R)=L+v*l) (lo : q=L-u*l) :
    let t := v/(1/2+v-a)
    Q A (step I R (1-t))-L=t*((1/2-u-a)*l-q)-t*(1-t)*Q A R := by
  dsimp only
  rw [qadd s,ind,symmetry s I R] at hi
  rw [stepQ s,ind,lo,show B A R I=L+v*l-Q A R by linarith]
  linarith only [congrArg (fun z => z*l) (div_mul_cancel₀ v p.ne')]

end AuditXIII
