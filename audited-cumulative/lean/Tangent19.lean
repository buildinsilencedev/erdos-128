import Law18
import Return18
noncomputable section
namespace AuditXIX
open Finset Classical CenterXI AuditXIII AuditXVI AuditXVIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

open ExactLaw
variable {J : Type} [Fintype J]

def pair19 (x y : V → ℝ) := ∑ i,x i*y i

theorem pairStep (x y f : V → ℝ) (t : ℝ) :
    pair19 x (step y f t)=pair19 x y+t*pair19 x f := by
  simp only [pair19,step,mul_add,sum_add_distrib,mul_left_comm (x _) t,←mul_sum]

theorem A1 (d f g : V → ℝ) (l b : ℝ) (quota : mass g=0)
    (full : ∀ i,d i<l → g i=f i) (empty : ∀ i,l<d i → g i=0)
    (vel : pair19 d g=b) :
    pair19 (fun i => max (l-d i) 0) f= -b := by
  have e (i : V) : max (l-d i) 0*f i=l*g i-d i*g i := by
    rcases lt_trichotomy (d i) l with h|h|h
    · rw [max_eq_left (by linarith),full i h];ring
    · rw [h];simp
    rw [max_eq_right (by linarith),empty i h];ring
  unfold mass at quota
  unfold pair19 at *
  simp only [e,sum_sub_distrib,←mul_sum,quota,vel];ring

theorem A2 [Nonempty J] [Nonempty V] (P : J → V → ℝ) (R f : V → ℝ)
    (mf : mass f=0) (track : ∀ j,pair19 (P j) f= -1)
    (spread : ∃ x,mass x=0 ∧ 0<pair19 R x)
    (optimal : ∀ x,mass x=0 → 0<pair19 R x → ∃ j,0≤pair19 (P j) x) :
    pair19 R f<0 ∧ ∃ p c,Law p ∧ ∀ i,(∑ j,p j*P j i)=c+(-1/pair19 R f)*R i := by
  have mx (x : V → ℝ) := exists_max_image univ (fun j => pair19 (P j) x) univ_nonempty
  have shift (x : V → ℝ) (h : mass x=0) (t : ℝ)
      (ht : ∀ j,pair19 (P j) x<t) : pair19 R x+t*pair19 R f≤0 := by
    by_contra! ne
    obtain ⟨j,u⟩ := optimal (step x f t) (by rw [stepMass,h,mf];ring) (by rw [pairStep];exact ne)
    rw [pairStep,track] at u
    linarith [ht j]
  have neg : pair19 R f<0 := by
    by_contra! e
    obtain ⟨x,h,g⟩ := spread
    obtain ⟨j,_,m⟩ := mx x
    let t := max 0 (pair19 (P j) x)+1
    have v := shift x h t (fun i => by unfold t;linarith [m i (mem_univ _),le_max_right 0 (pair19 (P j) x)])
    have tp : 0≤t := by unfold t;linarith [le_max_left 0 (pair19 (P j) x)]
    linarith [mul_nonneg tp e]
  refine ⟨neg,contactLaw P R _ ?_⟩
  intro x h
  obtain ⟨j,_,m⟩ := mx x
  refine ⟨j,?_⟩
  simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  change 0≤pair19 (P j) x-(-1/pair19 R f)*pair19 R x
  by_contra! e
  let t := (pair19 (P j) x+(-1/pair19 R f)*pair19 R x)/2
  have v := shift x h t (fun i => by unfold t;linarith [m i (mem_univ _)])
  have u : t<(-1/pair19 R f)*pair19 R x := by unfold t;linarith
  have w := mul_lt_mul_of_neg_right u neg
  rw [mul_right_comm (-1/_),div_mul_cancel₀ _ neg.ne] at w
  linarith

theorem lawCurve (P : J → V → ℝ) (R j : V → ℝ) (p q : J → ℝ) (c t : ℝ)
    (law : ∀ i,(∑ a,p a*P a i)=c+t*R i)
    (zero : mass j=0) (track : ∀ a,pair19 (P a) j=q a) :
    mean p q=t*pair19 R j := by
  unfold pair19 at *
  unfold mean
  simp_rw [←track]
  simp only [mul_sum]
  rw [sum_comm]
  have e (i : V) : (∑ a,p a*(P a i*j i))=c*j i+t*(R i*j i) := by
    rw [show (∑ a,p a*(P a i*j i))=(∑ a,p a*P a i)*j i by simp only [←mul_assoc,←sum_mul],law];ring
  simp only [e,sum_add_distrib,←mul_sum]
  unfold mass at zero
  rw [zero];ring

theorem A6 (t H d r b : ℝ) (ht : 0<t) (fixed : H+r≤0)
    (moving : d/2=H+r+d) (law : b=t*r) :
    b+t*H= -t*d/2 ∧ -t*d/2≤0 := by
  have u : t*(d/2)=t*(H+r+d) := by rw [moving]
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos ht.le fixed]

theorem determined (P : J → V → ℝ) (R f : V → ℝ) (p : J → ℝ) (c t : ℝ)
    (hp : Law p) (law : ∀ i,(∑ a,p a*P a i)=c+t*R i)
    (zero : mass f=0) (track : ∀ a,pair19 (P a) f= -1) :
    t= -1/pair19 R f := by
  have g := lawCurve P R f p (fun _ => -1) c t law zero track
  simp only [mean,←sum_mul,hp.2,one_mul] at g
  have ne : pair19 R f≠0 := by intro e;rw [e,mul_zero] at g;norm_num at g
  exact (eq_div_iff ne).mpr g.symm

theorem auxiliary (P : J → V → ℝ) (R f : V → ℝ) (p : J → ℝ) (c t : ℝ)
    (tp : 0<t) (law : ∀ i,(∑ a,p a*P a i)=c+t*R i)
    (zero : mass f=0) (track : ∀ a,pair19 (P a) f=0) :
    pair19 R f=0 := by
  have g := lawCurve P R f p (fun _ => 0) c t law zero track
  simp only [mean,mul_zero,sum_const_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left tp.ne'

theorem A3 {I K : Type} [Nonempty I] [Nonempty K] (u : I → ℝ) (v : K → ℝ)
    (d : ℝ) (deriv : ∀ i k,1/u i+1/v k=d) :
    (∀ i j,u i=u j) ∧ (∀ i j,v i=v j) := by
  constructor
  · intro i j
    have g := deriv i (Classical.arbitrary K)
    have h := deriv j (Classical.arbitrary K)
    exact inv_injective (by simp only [one_div] at g h;linarith)
  intro i j
  have g := deriv (Classical.arbitrary I) i
  have h := deriv (Classical.arbitrary I) j
  exact inv_injective (by simp only [one_div] at g h;linarith)

theorem ratioExpansion (A u v q m c t : ℝ) (start : A=c*u)
    (d : u-t*m≠0) (e : v*u=c*m-q) :
    (A-t*q)/(u-t*m)=c+t*v+t^2*(v*m)/(u-t*m) := by
  field_simp
  have h : t*(v*u)=t*(c*m-q) := by rw [e]
  linarith

theorem A5 (P : J → V → ℝ) (R j : V → ℝ) (p q : J → ℝ) (c t H d : ℝ)
    (law : ∀ i,(∑ a,p a*P a i)=c+t*R i)
    (zero : mass j=0) (track : ∀ a,pair19 (P a) j=q a)
    (coef : d/2=H+pair19 R j) : mean p q+t*H=t*d/2 := by
  rw [lawCurve P R j p q c t law zero track]
  linarith [show t*(d/2)=t*(H+pair19 R j) by rw [coef]]

theorem rankControl (a b c : ℝ) (tot : a+b+c=0)
    (ab : a+b≤0) (ac : a+c≤0) (hb : b≤0) (hc : c≤0) :
    a=0 ∧ b=0 ∧ c=0 := by constructor <;> [linarith;constructor <;> linarith]

theorem extraDeletion (t : ℝ) (p : 4/3<t) :
    9649-(5+3*t)*((96+3*t)-100)<9649 := by
  have g := mul_pos (show 0<5+3*t by linarith) (show 0<96+3*t-100 by linarith)
  linarith

end AuditXIX
