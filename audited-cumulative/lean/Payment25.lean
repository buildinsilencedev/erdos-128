import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
noncomputable section
namespace AuditXXV
open Finset Classical
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V]

theorem I1 (g T s : ℝ) (p : 0<g) (u : g<9/100) (h : T<42/1000)
    (l : g-T≤s) (a : s≤2*g) :
    (2*g-s)/(1/10+g-s)<14/15 := by
  apply (div_lt_iff₀ (by linarith : 0<1/10+g-s)).mpr
  linarith

theorem I2 (x K a b l : ℝ) (p : 0<a) (q : 0<b) :
    min (x+a*l-K*a^2) (x-b*l-K*b^2)≤x-K*a*b := by
  by_contra! e
  rw [lt_min_iff] at e
  linarith [mul_lt_mul_of_pos_left e.1 q,mul_lt_mul_of_pos_left e.2 p]

theorem I3 (m D q g : ℝ) (h : m=1/2+g)
    (t : m*D-2*q≥g*D) : 4*q≤D := by rw [h] at t;linarith

theorem I4 (m g b q D E a : ℝ) (h : m=1/2+g)
    (u : g<1/2) (n : 0<g) (eq : E=q-g*D-b) (avg : a*m=2*q) :
    q-b-4*b*g=4*b*g^2+(4*b*g^2+g*(D-a)+E)/(1-2*g/m) := by
  have p : 0<m := by linarith
  have d : 0<1-2*g/m := sub_pos.mpr ((div_lt_one p).mpr (by linarith))
  rw [←sub_eq_iff_eq_add']
  rw [eq_div_iff d.ne']
  field_simp
  rw [eq,h]
  rw [h] at avg
  linarith [congrArg (fun z => g*z) avg]

theorem A4 (c L w l y cost : ℝ) (trial :
    cost≤y+l*(c/4-L/2)+(w-l)*(c/4+l/2)) :
    l*(L-w+l)/2≤y+c*w/4-cost := by linarith

theorem splitPay (w l L δ : ℝ) (p : 0<δ) (h : 12*δ/5<l)
    (b : 3*δ<L) (u : w-l≤δ) : 12*δ^2/5<l*(L-w+l)/2 := by
  linarith [mul_lt_mul_of_pos_left (show 2*δ<L-w+l by linarith)
    (show 0<l by linarith),mul_lt_mul_of_pos_left h p]

theorem donorPay (a b c d δ J : ℝ) (p : 0<δ)
    (h : 2*a*b*c*d≤J)
    (cases : (2/5≤a ∧ 3/5*δ≤b ∧ δ/3≤c ∧ 488/10000≤d) ∨
      (1/15≤a ∧ 3/5*δ≤b ∧ 3/5*δ≤c ∧ 9/1000≤d)) : δ^2/2500<J := by
  rcases cases with ⟨x,y,z,k⟩|⟨x,y,z,k⟩
  · have e := mul_le_mul x y (by positivity) (by linarith)
    have f := mul_le_mul e z (by positivity) (by exact le_trans (by positivity) e)
    linarith [mul_le_mul_of_nonneg_left f (show 0≤d by linarith),
      mul_le_mul_of_nonneg_right k (sq_nonneg δ),sq_pos_of_pos p]
  have e := mul_le_mul x y (by positivity) (by linarith)
  have f := mul_le_mul e z (by positivity) (by exact le_trans (by positivity) e)
  linarith [mul_le_mul_of_nonneg_left f (show 0≤d by linarith),
    mul_le_mul_of_nonneg_right k (sq_nonneg δ),sq_pos_of_pos p]

theorem stationaryPay (δ g J : ℝ) (p : 0<δ) (h : 349/100*δ<g)
    (pay : 2*(2/3)*(g/4)^2*(64/1000)≤J) : δ^2/20<J := by
  linarith [mul_self_lt_mul_self (by positivity) h,sq_pos_of_pos p]

theorem A5 (b q miss r Q H P B L c w g rem : ℝ)
    (scale : b=c^2/50+c*w/4+25*w^2/32)
    (split : Q=H-P+miss*r) (save : L=c^2*B+c*w/4-H)
    (donor : Q-b-4*b*g=4*b*g^2+rem) (tag : q=miss) :
    q-4*b*g=miss*(1-r)+c^2*(1/50-B)+P+25*w^2/32+4*b*g^2+L+rem := by linarith

theorem nine (η F old ε : ℝ) (p : 0<η) (n : 0≤F) (o : 0<old)
    (cap : ε≤9*old)
    (control : F*old≤η/(8*(3*(2*(79/15)+1/2)+2*(79/15)+4/25+17/50*(79/15)))) :
    9*(243/100)*old<2*(2*(79/15)+1/2)*old ∧
    9*(298/100)*old<2*(3*(2*(79/15)+1/2)+2*(79/15)+4/25)*old ∧
    ε*F*(2*(471/100)+(1+5/8)*(79/15))<η/2 := by
  norm_num at control
  exact ⟨by linarith,by linarith,by linarith [mul_le_mul_of_nonneg_right cap n]⟩

theorem changedPenalty (η F W : ℝ) (p : 0<η) (n : 0≤F) (u : 0<W) :
    let t := min (η/(4*(1+F))) W
    0<t ∧ t/W≤1 ∧ t*F≤η/4 := by
  intro t
  have l : t≤η/(4*(1+F)) := min_le_left _ _
  have a : 0<t := lt_min (by positivity) u
  exact ⟨a,(div_le_one u).mpr (min_le_right _ _),by
    linarith [(le_div_iff₀ (by positivity : 0<4*(1+F))).mp l]⟩

theorem D8 (η ε L s payment : ℝ) (old : s≤ -η)
    (test : 0≤s+η/4+η/4+ε*L+payment) :
    η/2-ε*L≤payment := by linarith

theorem D10 (δ W P τ d : ℝ) (h : 10*δ<W) (u : P≤47/15*τ)
    (r : τ≤δ) (s : W-3*P+τ≤d) : 8/5*δ<d := by linarith

end AuditXXV
