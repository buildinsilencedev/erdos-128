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

theorem cap (a b f g r t q l m x : ℝ) :
    (a+x*f+x^2*r)*(b+x*g+x^2*t)-(q+x*l+x^2*m)=
    (a*b-q)+x*(a*g+b*f-l)+x^2*(a*t+b*r-m+f*g)+x^3*(f*t+g*r)+x^4*r*t := by ring

theorem J4 (w f r x a b c p z h k : ℝ) (price : a=w*p) (deriv : b=w*z+p*f) :
    (x*h+x^2*k)*(a+x*b+x^2*c)-
    (w+x*f+x^2*r)*(x*h*p+x^2*(k*p+h*z))=
    x^3*(h*c+k*b-r*h*p-f*(k*p+h*z))+x^4*(k*c-r*(k*p+h*z)) := by
  rw [price,deriv];ring

theorem drift (L U p s l : ℝ) (low : L≤p) (hi : p≤U) :
    l-p*s≤max (l-L*s) (l-U*s) ∧
    (0≤s → max (l-L*s) (l-U*s)=l-L*s) ∧
    (s≤0 → max (l-L*s) (l-U*s)=l-U*s) := by
  have a := low.trans hi
  refine ⟨?_,fun h => max_eq_left (by linarith [mul_le_mul_of_nonneg_right a h]),
    fun h => max_eq_right (by linarith [mul_le_mul_of_nonpos_right a h])⟩
  rcases le_total 0 s with h|h
  · exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_right low h])
  exact le_max_of_le_right (by linarith [mul_le_mul_of_nonpos_right hi h])

theorem worst (s a b : ℝ) (h : (0<s → b≤a) ∧ (s<0 → a≤b)) : -s*a≤ -s*b := by
  rcases lt_trichotomy s 0 with e|e|e
  · exact mul_le_mul_of_nonneg_left (h.2 e) (by linarith)
  · simp [e]
  exact mul_le_mul_of_nonpos_left (h.1 e) (by linarith)

theorem mixed (a b f g K J x : ℝ) :
    (K+x*J)*(a+x*f)*(b+x*g)=K*a*b+x*(a*b*J+K*(a*g+b*f))+
       x^2*(K*f*g+J*(a*g+b*f))+x^3*J*f*g := by ring

theorem J10 (A B R σ l t β : ℝ) (cancel : A-σ*B+R=0) (chord : B=l+t*β^2/2) :
    -A+σ*l-R= -σ*t*β^2/2 := by rw [chord] at cancel;linarith

theorem B10 (M θ E A x σ ω β : ℝ)
    (pay : θ*M≤A) (dual : -E+σ*x+A≤ω*β^2) :
    θ*M≤ω*β^2+E-σ*x := by linarith

end AuditXXII
