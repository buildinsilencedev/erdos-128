import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXII
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

theorem P1 (s h q t : ℝ) (sn : 0≤h) (excess : h<s) (tp : 0<t)
    (budget : q≤t) : q*(h/s)^2<t := by
  have sp := sn.trans_lt excess
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right budget (sq_nonneg h))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ excess sn (by decide : (2:ℕ)≠0)) tp)

theorem P2 (x y : ℝ) (xn : 0≤x) (yn : 0≤y) (cap : 1≤x^2*y^2) :
    (x-y)^2≤x^2+y^2-2 := by
  have h : 1≤x*y := by
    by_contra! a
    linarith [mul_self_lt_mul_self (mul_nonneg xn yn) a]
  linarith

theorem P3 (x y h l u t : ℝ) (low : x<h) (high : h<y)
    (a : l<t) (b : t<u) :
    h<x+(t-l)/(u-l)*(y-x) ↔ l+(h-x)/(y-x)*(u-l)<t := by
  have c : 0<u-l := by linarith
  have d : 0<y-x := by linarith
  rw [←sub_lt_iff_lt_add',div_mul_eq_mul_div,lt_div_iff₀ c,
    ←lt_sub_iff_add_lt',div_mul_eq_mul_div,div_lt_iff₀ d]

theorem endPay (x y a b z t : ℝ) (xn : 0≤x) (yn : 0≤y)
    (an : 0≤a) (bn : 0≤b) (cap : z≤x*y) (sq : t^2=z*a*b) :
    2*t≤x*a+y*b := by
  by_contra! e
  have h := mul_self_lt_mul_self (add_nonneg (mul_nonneg xn an) (mul_nonneg yn bn)) e
  linarith [sq_nonneg (x*a-y*b),mul_le_mul_of_nonneg_right cap (mul_nonneg an bn)]

theorem P6weak {I : Type} [Fintype I] (x y : I → ℝ) (θ slack : V → ℝ) (obj : ℝ)
    (n : ∀ i,0≤θ i) (test : ∀ i,slack i≤0)
    (paid : obj≤∑ i,x i) (budget : ∑ i,x i≤(∑ i,y i)+∑ i,θ i*slack i) :
    obj≤∑ i,y i := by
  have h := sum_nonpos (s:=univ) fun i _ => mul_nonpos_of_nonneg_of_nonpos (n i) (test i)
  linarith

theorem P6normalize (m a ε A B : ℝ) (en : 0<ε) (mass : 0≤m)
    (coef : 0≤A) (small : ε*a<1) (sep : 1≤A*(m-a)+B) :
    a<m+B/(A+ε) := by
  have h : 0<A+ε := by positivity
  rw [←sub_lt_iff_lt_add',lt_div_iff₀ h]
  linarith [mul_nonneg en.le mass]

theorem P7 (θ u s : V → ℝ) (a b : ℝ)
    (n : ∀ i,0≤θ i) (cap : ∀ i,u i≤s i/2)
    (cost : a*b≤1+∑ i,θ i*(u i-1/2)) :
    2*(a*b-1)≤∑ i,θ i*(s i-1) := by
  have h : 2*(∑ i,θ i*(u i-1/2))≤∑ i,θ i*(s i-1) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (cap i) (n i)]
  linarith

theorem P8 (a c L s l η h M : ℝ) (mp : 0<M)
    (row : a=c+s*l*η+h) (tot : L=2*c+s*l+4*M) :
    1+(a-L/2)/(2*M)-s*l/(2*M)*(η-1/2)=h/(2*M) := by
  rw [row,tot];field_simp;ring

theorem P9 (b t τ l L : ℝ) (tp : 0<t) (lp : 0<l)
    (sum : b*t=τ*L/l+1/2) : b-τ/(l*t)*L=1/(2*t) := by
  field_simp at sum ⊢
  linarith

theorem P10 (x y a b z t : ℝ) (cap : z=x*y) (tight : 2*t=x*a+y*b)
    (sq : t^2=z*a*b) : x*a=y*b := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [cap] at sq
  linarith [congrArg (fun v : ℝ => v^2) tight]

end AuditXXII
