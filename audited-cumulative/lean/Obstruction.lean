import InsertionMini
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def avg (w x : I → ℝ) := ∑ i,w i*x i

theorem holder (w x : I → ℝ) (n : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ x i)
    (a : ℝ) (ap : 0 < a) (mass : ∑ i,w i ≤ a) :
    (avg w x)^3 ≤ a^2*avg w (fun i => x i^3) := by
  let m := avg w x
  have mn : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (n i) (p i)
  have h (i) : 3*m^2*a*(w i*x i) ≤ a^3*(w i*x i^3)+2*m^3*w i := by
    linarith only [mul_nonneg (n i) (mul_nonneg (sq_nonneg (a*x i-m))
      (show 0 ≤ a*x i+2*m from add_nonneg (mul_nonneg ap.le (p i)) (by positivity)))]
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,←mul_sum,←mul_sum] at e
  change 3*m^2*a*m ≤ a^3*avg w (fun i => x i^3)+_ at e
  apply (mul_le_mul_iff_right₀ ap).mp
  change a*m^3 ≤ _
  linarith only [e,mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*m^3 by positivity)]

variable {c D N Δ h t : ℝ}
theorem floorBound (cp : 0 < c) (dn : 0 ≤ D) (lo : c/64*N^3 < Δ)
    (up : Δ ≤ N/2-c/8*D) (nn : 0 ≤ N) :
    c*D/4 < N ∧ c^4*D^3/4096 < Δ := by
  have pos : 0 < Δ := lt_of_le_of_lt (by positivity) lo
  have m : c*D/4 < N := by linarith
  refine ⟨m,?_⟩
  linarith only [lo,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ c*D/4 by positivity) m.le 3) cp.le]

theorem cutoff {b : ℝ} (tp : 0 ≤ t)
    (bp : 0 < b) (cube : b^3=c^4) (lo : c^4*D^3/4096 < Δ)
    (up : Δ ≤ t^3) : D < 16*t/b := by
  apply (lt_div_iff₀ bp).mpr
  by_contra! h
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 16*t) h 3
  rw [mul_pow D,cube] at e
  linarith

theorem exceptional (cp : 0 < c) (dn : 0 ≤ D) (hp : 0 < h)
    (lo : c/64*N^3 < Δ*(2*h)^2) (n : c*D/4 < N) :
    c^4*D^3/(16384*h^2) < Δ := by
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [lo,mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ c*D/4 by positivity) n.le 3) cp.le]

theorem robust {a : ℝ} (ap : 0 < a) (hp : 0 < h) (v : a*h ≤ D)
    (lo : c^4*D^3/(16384*h^2) < Δ) :
    c^4*a^3*h/16384 ≤ c^4*a^2*D/16384 ∧ c^4*a^2*D/16384 < Δ := by
  have e := (div_lt_iff₀ (by positivity : 0 < 16384*h^2)).mp lo
  constructor
  · linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ c^4*a^2 by positivity)]
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  have dn := (mul_pos ap hp).le.trans v
  linarith only [e,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ap hp).le v 2)
    (show 0 ≤ c^4*D by positivity)]

end Pooling
