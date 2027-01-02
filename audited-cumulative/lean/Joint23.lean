import Exchange
noncomputable section
namespace AuditXXIII
open Finset Classical Exchange
set_option maxHeartbeats 2000000
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]

theorem tagMarginal (m b : ℝ) (cost : E → ℝ) (p : b≠0) (law : ∑ e,cost e=b) :
    ∑ e,m*cost e/b=m := by rw [←sum_div,←mul_sum,law,mul_div_cancel_right₀ _ p]

theorem preserve (π : ℝ) (μ : J → ℝ) (n : ∑ i,μ i=1) :
    ∑ i,μ i*π=π := by rw [←sum_mul,n,one_mul]

theorem markShift : (1/2*2/((1/2:ℝ)*2+1/2))≠1/2 := by norm_num

theorem pin (x y : ℝ) (a : 0≤x) (b : 0≤y) (prod : 1≤x*y) :
    0≤x+y-2 ∧ (x+y-2=0 ↔ x=1 ∧ y=1) := by
  have l : 2≤x+y := by
    by_contra! h
    linarith [mul_self_lt_mul_self (add_nonneg a b) h,sq_nonneg (x-y)]
  refine ⟨by linarith,?_,by rintro ⟨rfl,rfl⟩;norm_num⟩
  intro h
  have e : (x-y)^2=0 := by linarith [sq_nonneg (x-y),congrArg (fun z : ℝ => z^2) (show x+y=2 by linarith)]
  have := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  constructor <;> linarith

theorem X11 (x y : ℝ) : x^2+y^2-2=(x-y)^2+2*(x*y-1) := by ring

theorem variation (u v x y : ℝ) (a : 0≤u) (b : 0≤v) (c : 0≤x) (d : 0≤y)
    (tight : x*y≤u*v) : 0≤u*y+v*x-2*x*y := by
  by_contra! h
  linarith [mul_self_lt_mul_self (add_nonneg (mul_nonneg a d) (mul_nonneg b c)) (sub_neg.mp h),
    mul_le_mul_of_nonneg_right tight (mul_nonneg c d),sq_nonneg (u*y-v*x)]

theorem X13 (g w c C k A B t : ℝ) (q : c*w=4/25*(C-c)) (slack : k*(C-c)=0)
    (pair : g-c*w+4/25*(1-c)-t*A=B-k*(1-c)) :
    g=(4/25+k)*(C-1)+B+t*A := by linarith

theorem trimReserve (g b x z : ℝ) (ng : 0≤g) (opt : b≤z)
    (scale : x=(1+2*g)^2*z) : 4*b*g^2≤x-z-4*b*g := by
  linarith [mul_le_mul_of_nonneg_left opt (show 0≤4*g+4*g^2 by positivity)]

theorem X6 (q missing b x z mark g : ℝ) (split : x=q+missing) :
    missing=mark*g+(b-q)+(x-z-mark*g)+(z-b) := by linarith

theorem X14 (μ γ g s r z e : J → ℝ) (Pmt : ℝ)
    (row : ∀ j,e j=γ j*g j+s j+r j+z j)
    (pay : ∑ j,μ j*(γ j*g j)=(∑ j,μ j*γ j)*Pmt) :
    ∑ j,μ j*e j=(∑ j,μ j*γ j)*Pmt+∑ j,μ j*(s j+r j+z j) := by
  rw [←pay,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [row];ring

theorem pinBound (b t A γ top : ℝ) (a : 0≤A) (p : 0<t) (bp : 0<b) (low : 4*b≤γ)
    (cap : γ*(t*A)≤top/b) : A≤top/(4*b^2*t) := by
  apply (le_div_iff₀ (by positivity : 0<4*b^2*t)).mpr
  linarith [(le_div_iff₀ bp).mp ((mul_le_mul_of_nonneg_right low (mul_nonneg p.le a)).trans cap)]

theorem jointMarginals (L : J → E → ℝ) (p : J → ℝ) (q : E → ℝ) (x : J → ℝ) (y : E → ℝ)
    (left : ∀ i,∑ j,L i j=p i) (right : ∀ j,∑ i,L i j=q j) :
    ∑ i,∑ j,L i j*(x i+y j)=∑ i,p i*x i+∑ j,q j*y j := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [←sum_mul,left]
  rw [sum_comm]
  simp only [←sum_mul,right]

theorem D2quota (y f a : Vec V) (m : ℝ) (h : ∑ i,y i=1/2)
    (q : ∑ i,a i= -m/2-∑ i,f i) : ∑ i,(y+f+a) i=(1-m)/2 := by
  simp only [Pi.add_apply,sum_add_distrib,h,q];ring

theorem mixedQ {K : V → V → ℝ} (h : ∀ i j,K i j=K j i) (x a : Vec V) :
    Q K (x+a)=Q K x+B K a x+Q K a := by
  have add (u v w : Vec V) : B K (u+v) w=B K u w+B K v w := by
    simp [B,dot,add_mul,sum_add_distrib]
  unfold Q
  rw [add,Exchange.symm h x (x+a),Exchange.symm h a (x+a),add,add,Exchange.symm h x a]
  ring

theorem D2 {K : V → V → ℝ} (h : ∀ i j,K i j=K j i) (x f a : Vec V)
    (m l d z : ℝ) (q : ∑ i,a i= -m/2-∑ i,f i) (diff : d=Q K (x+f+a)-z) :
    Q K x-z=(l*(∑ i,f i)-B K f x)+l*m/2-Q K f+
      (d-(B K a x-l*(∑ i,a i))-B K f a-Q K a) := by
  rw [mixedQ h,mixedQ h,Exchange.symm h a (x+f)] at diff
  have add : B K (x+f) a=B K x a+B K f a := by simp [B,dot,add_mul,sum_add_distrib]
  rw [add,Exchange.symm h x a] at diff
  rw [q];linarith

theorem D3edge (u v f g r s k σ : ℝ) :
    -σ*k*r*(f*v+u*g)-k*(s+σ*r)*f*g=
    -k*s*f*g-σ*k*r*((u+f)*(v+g)-u*v) := by ring

theorem D5 (b B X U C P A G N R : ℝ) (fwd : b-U=C+P+A)
    (ret : N=X-B-R) (legal : b+B≤X+U-G) :
    C≤N+R-P-A-G := by linarith

theorem X15 (b B X U C P A G : ℝ) (opt : b≤X)
    (fwd : b-U=C+P+A) (legal : b+B≤X+U-G) :
    max 0 (C+P+A+G-b+B)≤X-b := by apply max_le <;> linarith

theorem D6 (b B X p m : ℝ) :
    X-B-p*(2*m-m^2)-(b-p)=X-b+p*(1-m)^2-B := by ring

theorem typeOne (x q : ℝ) (n : 0≤x) (cap : x≤1/2) (lo : 4/50*x*(1-x)<q) (hi : q≤x^2/4) :
    8/33<x ∧ 16/1089<q := by
  have l : 8/33<x := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h n]
  refine ⟨l,?_⟩
  linarith [mul_nonneg (sub_nonneg.mpr l.le) (show 0≤1-8/33-x by linarith)]

theorem typeTwo (a x v : ℝ) (n : 0≤a) (ax : a≤x) (u : x≤2/5)
    (h : 4/50*x*(1-x)<a*v) : 2/27<max a v := by
  by_contra! z
  obtain ⟨s,t⟩ := max_le_iff.mp z
  linarith [mul_le_mul_of_nonneg_left t n,
    mul_nonneg (sub_nonneg.mpr ax) (show 0≤1-x-a by linarith),mul_le_mul_of_nonneg_left s n]

end AuditXXIII
