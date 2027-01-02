import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXI
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

theorem projected (x y : ℝ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) :
    x*y+(1-x)*(1-y)=1-x-y+2*x*y ∧
    x*y+(1-x)*(1-y)≤1 ∧ |x+y-1|≤1-x-y+2*x*y := by
  refine ⟨by ring,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2),mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]
  · linarith [mul_nonneg hx.1 hy.1]
  linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]

theorem U3 (p l x y : V → ℝ) (M C : ℝ) (nonneg : ∀ i,0≤p i)
    (bound : ∀ i,l i≤1/4 ∧ 0≤x i ∧ 0≤y i)
    (cancel : ∑ i,p i*(l i*(1-x i-y i))≤4*M)
    (occup : ∑ i,p i*(x i*y i)=C) :
    ∑ i,p i*(l i*(1-x i-y i+2*x i*y i))≤4*M+C/2 := by
  rw [←occup]
  refine le_trans ?_ (add_le_add_left cancel _)
  rw [sum_div,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨h,a,b⟩ := bound i
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (nonneg i) (mul_nonneg a b))]

theorem U4 (d q l t u v e f : ℝ)
    (id : d=q+l*(u-v)-e) (spare : t*u≤e+f) (box : f≤u*v) :
    d≤q+(l-t)*u+(u-l)*v := by linarith

theorem U5 (d q l t u v : ℝ) (dp : 0<d) (lp : 0<l) (lu : l≤1/4)
    (tp : 0<t) (tu : t≤1/4) (un : 0≤u) (vn : 0≤v) (qn : 0≤q)
    (mass : d≤q+l*(u-v)) (price : d≤q+(l-t)*u+(u-l)*v) :
    max (t-l) 0≤t*u/(4*l)+(1-4*l)*t*q/d := by
  have z : 0≤1-4*l := by linarith
  have n : 0≤(1-4*l)*t*q/d := by positivity
  have y : 0≤t*u/(4*l) := by positivity
  rcases le_or_gt t l with e|e
  · rw [max_eq_right (by linarith)];linarith
  rw [max_eq_left (by linarith)]
  rcases le_or_gt d q with a|a
  · have g : (1-4*l)*t≤(1-4*l)*t*q/d := by
      rw [le_div_iff₀ dp];exact mul_le_mul_of_nonneg_left a (by positivity)
    linarith [mul_le_mul_of_nonneg_left tu lp.le]
  have h : v<u := by
    by_contra! r
    linarith [mul_nonpos_of_nonneg_of_nonpos lp.le (sub_nonpos.mpr r)]
  have k : l<u := by
    by_contra! r
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e.le) un,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r) vn]
  have b : t<u := by
    by_contra! r
    linarith [mul_le_mul_of_nonneg_right r un,
      mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr k.le)]
  suffices t-l≤t*u/(4*l) by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (t-2*l),mul_le_mul_of_nonneg_left b.le tp.le]

theorem U2 (d M r s : ℝ) (dp : 0<d) (du : d≤1/20)
    (mn : 0≤M) (rp : 0≤r) (ru : r≤1/4) (su : s≤13/10)
    (test : d≤M ∨ d^2≤(d+r*(4*d+s))*M) : 40/17*d^2≤M := by
  rcases test with t|t
  · linarith [mul_le_mul_of_nonneg_right du dp.le]
  have e : d+r*(4*d+s)≤17/40 := by
    linarith [mul_le_mul_of_nonneg_left (show 4*d+s≤3/2 by linarith) rp]
  linarith [mul_le_mul_of_nonneg_right e mn]

theorem U8small (r m : ℝ) (rp : 0<r) (ru : r≤9/200)
    (_mn : 0≤m) (test : r≤41/10*m+6*m^2/r^2) : r^3/10≤m^2 := by
  by_contra! e
  have a : 6*m^2/r^2<3*r/5 := by
    rw [div_lt_iff₀ (by positivity)];linarith
  have b : 4*r/41<m := by linarith
  linarith [sq_nonneg r,mul_self_lt_mul_self (by positivity) b,mul_le_mul_of_nonneg_right ru (sq_nonneg r)]

theorem U8large (r M : ℝ) (rp : 0<r) (lo : 1/500≤r^2)
    (u : 40/17*(r^2)^2≤M) : r^3/10≤M := by
  have z : 17/400≤r := by
    by_contra! h
    linarith [mul_self_lt_mul_self rp.le h]
  linarith [mul_le_mul_of_nonneg_right z (show 0≤r^3 by positivity)]

end AuditXXI
