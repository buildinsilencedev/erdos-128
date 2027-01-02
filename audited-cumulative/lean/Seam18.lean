import Wall16
noncomputable section
namespace AuditXVIII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem interiorTie (a b q t r : ℝ) (ht : 0<t) (hr : t<r)
    (start : 0≤a) (stop : 0≤a+r*b) (pos : 0≤q)
    (tie : a+t*b+t^2*q=0) : a=0 ∧ b=0 ∧ q=0 := by
  have n := mul_nonneg (sq_nonneg t) pos
  have h : 0≤a+t*b := by
    rcases le_total 0 b with hb|hb
    · exact add_nonneg start (mul_nonneg ht.le hb)
    linarith [mul_le_mul_of_nonpos_right hr.le hb]
  have z : t^2*q=0 := by linarith
  have e : b=0 := by
    rcases lt_trichotomy b 0 with u|u|u
    · linarith [mul_lt_mul_of_neg_right hr u]
    · exact u
    linarith [mul_pos ht u]
  exact ⟨by rw [e] at tie;linarith,e,(mul_eq_zero.mp z).resolve_left (by positivity)⟩

theorem seamEnd (l c u v : ℝ) (p : c<l) (h : v<u) :
    (c-l)*(u-v)<0 := mul_neg_of_neg_of_pos (sub_neg.mpr p) (sub_pos.mpr h)

def wall18 (p E l h F : ℝ) := E+l*(h-F)-4*p*h^2
theorem movingQuota (p E l h F y d t : ℝ) :
    wall18 p (E+y*d) (l+d) (h+t) (F+d)-wall18 p E l h F =
    (y+h-F-l)*d+(l-8*p*h)*t+d*t-d^2-4*p*t^2 := by unfold wall18;ring

theorem quotaSlope (p l h F y k δ κ : ℝ)
    (gap : y+h-F-l= -δ) (slope : l-8*p*h=2*κ)
    (dp : 0<δ) (kp : 0<κ) (root : (y+h-F-l)*(-1)+(l-8*p*h)*k=0) :
    k= -δ/(2*κ) ∧ k<0 := by
  rw [gap,slope] at root
  have e : k= -δ/(2*κ) := (eq_div_iff (by positivity)).mpr (by linarith)
  exact ⟨e,by rw [e];exact div_neg_of_neg_of_pos (by linarith) (by positivity)⟩

theorem stationaryValue (s : ∀ i j,A i j=A j i) (x y r : V → ℝ)
    (hx : ∀ i,T A x i=r i) (hy : ∀ i,T A y i=r i) :
    (∑ i,x i*r i)-Q A x=(∑ i,y i*r i)-Q A y := by
  have e := symmetry s x y
  unfold Q B
  unfold B at e
  simp only [hx,hy] at e ⊢
  rw [e]

theorem rewardArc (s : ∀ i j,A i j=A j i) (x f b : V → ℝ) (t : ℝ) :
    Q A (step (step x f t) b (t^2)) - Q A x =
    t*B A f x+t^2*(B A b x+Q A f)+t^3*B A b f+t^4*Q A b := by
  rw [stepQ s,stepQ s,stepB];ring

end AuditXVIII
