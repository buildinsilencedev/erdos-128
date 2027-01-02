import Quota23
noncomputable section
namespace AuditXXIII
open Finset Classical
set_option maxHeartbeats 2000000
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]

theorem range23 (C c w : ℝ) (pos : 0<c) (cap : c≤C) (floor : 8*C≤33*c)
    (quota : c*w=4/25*(C-c)) :
    0≤w ∧ w≤1/2 ∧ c^2*P w=C^2/50 := by
  refine ⟨nonneg_of_mul_nonneg_right (by linarith : 0≤c*w) pos,
    le_of_mul_le_mul_left (by linarith : c*w≤c*(1/2)) pos,?_⟩
  rw [square]
  have eq : c*(1+25*w/4)=C := by linarith
  linarith [congrArg (fun z : ℝ => z^2) eq]

theorem X3 (p q r : E → ℝ) (b : ℝ) (dom : ∀ i,q i≤p i) (nn : ∀ i,0≤r i)
    (aff : ∑ i,p i*r i≤b) :
    0≤b-∑ i,q i*r i ∧ b-∑ i,q i*r i=b-∑ i,p i*r i+∑ i,(p i-q i)*r i := by
  constructor
  · exact sub_nonneg.mpr ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (dom i) (nn i)).trans aff)
  simp only [sub_mul,sum_sub_distrib]
  ring

theorem upperSign (c C w κ L : ℝ) (h : κ*(C-c)=0)
    (q : c*w=4/25*(C-c)) (kkt : L-κ*c=c*w+4/25*c) :
    L=(4/25+κ)*C := by linarith

theorem normalization (κ : ℝ) (n : 0≤κ) :
    0<1/(4/25+κ) ∧ 1/(4/25+κ)≤25/4 ∧ 1/(4/25+κ)*(4/25+κ)=1 := by
  have p : 0<4/25+κ := by linarith
  exact ⟨by positivity,(div_le_iff₀ p).mpr (by linarith),one_div_mul_cancel p.ne'⟩

theorem endpointBudget (θ κ r s : ℝ) (eq : θ*(4/25+κ)=1)
    (stat : r-1/2+4/25=s-κ) : θ*s=1+θ*(r-1/2) := by
  linarith [congrArg (fun z => θ*z) stat]

theorem tightEdge (x y k q θ : ℝ) (active : k*(x*y-q)=0) :
    x*(θ*k*y)=y*(θ*k*x) ∧ q*(θ*k*y)*(θ*k*x)=(θ*k*x*y)^2 := by
  constructor
  · ring
  linarith [congrArg (fun z => θ^2*k*x*y*z) active]

theorem sharpRow (x y : ℝ) (u : x≤1) (v : y≤1) (q : x*y≤8/25) :
    x+y≤33/25 := by linarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem sharp (a b θ : ℝ) (h : 4≤a*b) (n : 0≤a) (m : 0≤b)
    (budget : a+b≤2+θ*(8/25)) : 25/4≤θ := by
  by_contra! e
  linarith [sq_nonneg (a-b),mul_self_lt_mul_self (add_nonneg n m) (show a+b<4 by linarith)]

theorem equalityRow : (1:ℝ)*8/25/16=1/50 ∧
    1+25/4*((1+8/25)/2-1/2)=(2:ℝ) ∧ P (4/25)=2/25 := by norm_num [P]

theorem edgeAM (x y h : ℝ) (n : 0≤x) (m : 0≤y) (e : h^2=x*y) : 2*h≤x+y := by
  by_contra! g
  linarith [mul_self_lt_mul_self (add_nonneg n m) g,sq_nonneg (x-y)]

theorem obstruction (W S : V → ℝ) (r : J → V → ℝ) (θ : J → ℝ)
    (w : ∀ i,0≤W i) (mass : ∑ i,W i<1) (n : ∀ j,0≤θ j)
    (rows : ∀ j,∑ i,W i*r j i≤(∑ i,W i)/2)
    (bud : ∀ i,S i≤1+∑ j,θ j*(r j i-1/2))
    (obj : 1≤∑ i,W i*S i) : False := by
  have h := obj.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bud i) (w i))
  simp only [mul_add,mul_one,sum_add_distrib,mul_sum] at h
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset J))] at h
  have neg : ∑ j,∑ i,W i*(θ j*(r j i-1/2))≤0 := by
    apply sum_nonpos
    intro j _
    simp only [mul_left_comm (W _) (θ j),←mul_sum]
    simp only [mul_sub,sum_sub_distrib,mul_one_div,←sum_div]
    rw [←mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (n j) (sub_nonpos.mpr (rows j))
  linarith

theorem trimFailure (p t b q a : ℝ) (nn : 0≤q) (pos : 0<t) (h : p<t*b)
    (cap : t*q≤p) (small : a^2≤1) (opt : b≤a^2*q) : False := by
  have le := opt.trans (mul_le_of_le_one_left nn small)
  exact h.not_ge ((mul_le_mul_of_nonneg_left le pos.le).trans cap)

theorem X9 (E R W V F θ A : ℝ) (t : 0<θ)
    (price : E=W/2+A) (bud : F=V+θ*(R-V/2)) :
    E-R=(W-V)/2+A-(F-V)/θ := by
  rw [price,bud];field_simp;ring

end AuditXXIII
