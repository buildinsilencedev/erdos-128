import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXIII
open Finset Classical
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V]

def P (w : ℝ) := 1/50+w/4+25*w^2/32
def paid (x : ℝ) := x/4+x^2/4
def delta (x w b : ℝ) := (1/2-x)*P w-(1/2-w)*(b+paid x)-(w-x)/4
def disc (x b : ℝ) := ((1/2-x)/4+b+paid x-1/4)^2 -
  4*(25*(1/2-x)/32)*((1/2-x)/50-(b+paid x)/2+x/4)

theorem square (w : ℝ) : P w=1/50*(1+25*w/4)^2 := by unfold P;ring

theorem complete (x w b : ℝ) :
    4*(25*(1/2-x)/32)*delta x w b =
    (2*(25*(1/2-x)/32)*w+(1/2-x)/4+b+paid x-1/4)^2-disc x b := by
  unfold delta disc P paid;ring

theorem disc1 (x : ℝ) : disc x (x*(1/2-x)/2)=x^2*(8*x^2+34*x-17)/128 := by
  unfold disc paid;ring

theorem disc2 (x : ℝ) : disc x (1/50)=
    (25*x^2-25*x+2)*(200*x^2-1050*x+441)/80000 := by unfold disc paid;ring

theorem dneg (x b : ℝ) (h : 0<x) (u : x≤21/50)
    (branch : (x≤1/10 ∧ b=x*(1/2-x)/2) ∨ (1/10≤x ∧ b=1/50)) :
    disc x b<0 := by
  rcases branch with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [disc1]
    have z : 8*x^2+34*x-17<0 := by linarith [mul_le_mul_of_nonneg_left l h.le]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) z) (by norm_num)
  rw [disc2]
  have a : 25*x^2-25*x+2<0 := by
    linarith [mul_nonneg (sub_nonneg.mpr l) (show 0≤9/10-x by linarith)]
  have d : 0<200*x^2-1050*x+441 := by linarith [sq_pos_of_pos h]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a d) (by norm_num)

theorem X2 (x w b : ℝ) (n : 0≤x) (u : x≤21/50)
    (branch : (x≤1/10 ∧ b=x*(1/2-x)/2) ∨ (1/10≤x ∧ b=1/50)) :
    0≤delta x w b ∧ (delta x w b=0 ↔ x=0 ∧ w=4/25) := by
  rcases n.eq_or_lt with e|e
  · subst x
    have z : b=0 := by rcases branch with h|h <;> linarith
    subst b
    have id : delta 0 w 0=25/64*(w-4/25)^2 := by unfold delta P paid;ring
    rw [id]
    constructor
    · positivity
    constructor
    · intro t
      have v : (w-4/25)^2=0 := by linarith
      exact ⟨rfl,sub_eq_zero.mp (sq_eq_zero_iff.mp v)⟩
    rintro ⟨_,rfl⟩
    norm_num
  have a : 0<4*(25*(1/2-x)/32) := by linarith
  have z : 0<4*(25*(1/2-x)/32)*delta x w b := by
    rw [complete]; exact sub_pos.mpr ((dneg x b e u branch).trans_le (sq_nonneg _))
  have t := pos_of_mul_pos_right z a.le
  exact ⟨t.le,iff_of_false t.ne' (fun g => e.ne' g.1)⟩

theorem finish (x w b q v r : ℝ) (n : 0≤x) (u : x≤w) (cap : w≤21/50)
    (branch : (x≤1/10 ∧ b=x*(1/2-x)/2) ∨ (1/10≤x ∧ b=1/50))
    (old : q≤b+paid x) (mantel : v≤1/4)
    (aff : (1/2-x)*r=(1/2-w)*q+(w-x)*v) :
    r≤P w ∧ (r=P w → 0<w → x=0 ∧ w=4/25 ∧ q=0 ∧ v=1/4) := by
  have l := mul_le_mul_of_nonneg_left old (show 0≤1/2-w by linarith)
  have t := mul_le_mul_of_nonneg_left mantel (sub_nonneg.mpr u)
  have d := X2 x w b n (u.trans cap) branch
  have a : delta x w b≤(1/2-x)*(P w-r) := by unfold delta;linarith
  refine ⟨le_of_mul_le_mul_left (by linarith [d.1] : (1/2-x)*r≤(1/2-x)*P w)
    (by linarith),?_⟩
  intro eq _
  obtain ⟨e,f⟩ := d.2.mp (le_antisymm (by rw [eq] at a;linarith) d.1)
  subst x;subst w
  unfold P at eq
  unfold paid at old
  have z : b=0 := by rcases branch with g|g <;> linarith
  exact ⟨rfl,rfl,by linarith,by linarith⟩

theorem big (w : ℝ) (h : 21/50≤w) : 1/4<P w := by
  unfold P
  linarith [mul_self_le_mul_self (by norm_num) h]

theorem step (x d a : ℝ) (cheap : d≤(1/2+x)/2) (ap : 0<a) :
    paid x+a*d<paid (x+a) := by
  unfold paid;linarith [mul_le_mul_of_nonneg_left cheap ap.le,sq_pos_of_pos ap]

end AuditXXIII
