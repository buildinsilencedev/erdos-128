import Wall16
noncomputable section
namespace AuditXVIII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem sweep18 (s : ∀ i j,A i j=A j i) (X Y P J L M : V → ℝ)
    (eq : Y-X=L-M) :
    Q A (X+(P-J))+Q A (Y-(P-J))-Q A X-Q A Y =
    B A P (M-J)+B A J (L-P)-B A P (L-P)-B A J (M-J) := by
  have e (z : V → ℝ) : B A z Y-B A z X=B A z L-B A z M := by
    rw [←bsub16,eq,bsub16]
  rw [qadd s,diffQ s Y _,diffQ s P J,bsub16,bsub16,bsub16,bsub16,bsub16,bsub16,
    symmetry s X P,symmetry s X J,symmetry s Y P,symmetry s Y J,symmetry s J P]
  unfold Q
  linarith [e P,e J]

theorem S26 (w u v a b C D k l S Z : ℝ)
    (sum : C+D=S) (sub : C-D=Z)
    (h : k≤C-(a-b)*w/2+(a-b)*max (w-u) 0)
    (r : l≤D-(a-b)*w/2+(a-b)*max (w-v) 0) :
    (a-b)*min (min w u) (min v (u+v-w))+k+l+
      |Z+(a-b)*(max (w-u) 0-max (w-v) 0)-k+l|≤S := by
  have e : min (min w u) (min v (u+v-w))=w-max (w-u) 0-max (w-v) 0 := by
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [e,←le_sub_iff_add_le',abs_le];constructor <;> linarith

def pressure18 (A : V → V → ℝ) (x : V → ℝ) (l : ℝ) (i : V) := max (l-T A x i) 0

theorem atContact (s : ∀ i j,A i j=A j i) (x K : V → ℝ) (l : ℝ)
    (eq : mass K=mass x) (low : ∀ i,T A x i<l → x i=W i)
    (high : ∀ i,l<T A x i → x i=0) :
    -Q A (K-x)=(∑ i,(W i-K i)*pressure18 A x l i)+
      (∑ i,K i*max (T A x i-l) 0)-(Q A K-Q A x) := by
  have e (i : V) : (W i-K i)*pressure18 A x l i+K i*max (T A x i-l) 0 =
      K i*T A x i-x i*T A x i-l*(K i-x i) := by
    unfold pressure18
    rcases lt_trichotomy (T A x i) l with h|h|h
    · rw [low i h,max_eq_left (by linarith),max_eq_right (by linarith)];ring
    · rw [h];simp;ring
    rw [high i h,max_eq_right (by linarith),max_eq_left (by linarith)];ring
  rw [diffQ s,←sum_add_distrib]
  simp only [e,sum_sub_distrib,←mul_sum]
  unfold mass at eq
  rw [eq]
  unfold B Q
  unfold B
  ring

variable {I : Type} [Fintype I]
theorem S27 (s : ∀ i j,A i j=A j i) (x : I → V → ℝ) (l p : I → ℝ)
    (K R : V → ℝ) (c t β h : ℝ)
    (eq : mass K=h) (mw : mass W=2*h) (mx : ∀ j,mass (x j)=h)
    (low : ∀ j i,T A (x j) i<l j → x j i=W i)
    (high : ∀ j i,l j<T A (x j) i → x j i=0)
    (opt : ∀ j,Q A (x j)=β) (one : ∑ j,p j=1)
    (law : ∀ i,∑ j,p j*pressure18 A (x j) (l j) i=c+t*R i) :
    (∑ j,p j*(-Q A (K-x j)))=c*h+t*(∑ i,(W i-K i)*R i)+
      (∑ j,p j*∑ i,K i*max (T A (x j) i-l j) 0)-(Q A K-β) := by
  have a (j : I) := atContact s (x j) K (l j) (eq.trans (mx j).symm) (low j) (high j)
  simp only [a,opt,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,←sum_mul,one,one_mul]
  congr 2
  simp only [mul_sum]
  rw [sum_comm]
  have d (i : V) : (∑ j,p j*((W i-K i)*pressure18 A (x j) (l j) i))=
      (W i-K i)*(c+t*R i) := by
    rw [←law,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [d,mul_add,sum_add_distrib,←sum_mul,sum_sub_distrib]
  unfold mass at eq mw
  rw [eq,mw]
  simp only [mul_left_comm t]
  ring

theorem S24 (U Vv h d a b u v M m : ℝ)
    (diff : U-Vv=h*d+a*u+b*v) (top : U≤u*(h-u)*M)
    (bottom : u*(h-u)*m≤Vv) (pos : 0<u*(h-u)) :
    (h*d+a*u+b*v)/(u*(h-u))≤M-m := by
  rw [div_le_iff₀ pos]
  linarith

theorem S25ab (u v t m : ℝ) (a : u-t≠0) (b : v-t≠0) :
    t*(u*m)/(u-t)-t*(v*m)/(v-t)=t^2*m*(v-u)/((u-t)*(v-t)) := by
  field_simp
  ring

theorem S25bc (u v t c m E : ℝ) (a : u+t≠0) (b : v≠0) (h : u≠0) :
    -t*c/(u+t)+(t*(v*m-v*(m-c/u))+E*t^2)/v=t^2*(c/(u*(u+t))+E/v) := by
  field_simp
  ring

theorem S25ac (u v t d m E : ℝ) (a : v-t≠0) (b : v≠0) (h : u≠0) :
    (t*(u*m-u*(m-d/v))+E*t^2)/u-t*d/(v-t)=t^2*(E/u-d/(v*(v-t))) := by
  field_simp
  ring

theorem priceVelocity (A : V → V → ℝ) (x g f : V → ℝ) (l : ℝ)
    (quota : mass g=0) (low : ∀ i,T A x i<l → g i≤f i)
    (high : ∀ i,l<T A x i → 0≤g i) :
    -(∑ i,pressure18 A x l i*f i)≤B A g x := by
  have e (i : V) : -(pressure18 A x l i*f i)≤g i*T A x i-l*g i := by
    unfold pressure18
    rcases lt_trichotomy (T A x i) l with h|h|h
    · rw [max_eq_left (by linarith)]
      linarith [mul_le_mul_of_nonneg_left (low i h) (sub_nonneg.mpr h.le)]
    · rw [h];simp;linarith
    rw [max_eq_right (by linarith)]
    linarith [mul_nonneg (high i h) (sub_nonneg.mpr h.le)]
  have d := sum_le_sum (s:=univ) fun i _ => e i
  unfold mass at quota
  rw [sum_neg_distrib,sum_sub_distrib,←mul_sum,quota,mul_zero,sub_zero] at d
  exact d

end AuditXVIII
