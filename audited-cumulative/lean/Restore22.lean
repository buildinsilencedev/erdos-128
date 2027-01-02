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

variable {E : Type} [Fintype E]
omit [Fintype E] in
theorem R1 (p : V → ℝ) (C : V → E → ℝ)
    (pn : ∀ i,0≤p i) (c : ∀ i e,0≤C i e)
    (law : ∀ e,∑ i,p i*C i e=0) :
    ∀ i,0<p i → ∀ e,C i e=0 := by
  intro i h e
  have t := single_le_sum (f:=fun j => p j*C j e)
    (fun j _ => mul_nonneg (pn j) (c j e)) (mem_univ i)
  rw [law] at t
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using t : p i*C i e≤p i*0) h) (c i e)

omit [Fintype V] in
theorem restore (B : V → ℝ) (C : V → E → ℝ) (b : ℝ)
    (base : ∀ i,b≤B i) (cn : ∀ i e,0≤C i e)
    (avoid : ∃ i,B i=b ∧ ∀ e,C i e=0) :
    ∀ r : E → ℝ,(∀ e,0≤r e) →
      (∃ i,B i+∑ e,r e*C i e=b) ∧ (∀ i,b≤B i+∑ e,r e*C i e) ∧
      (∀ i,B i+∑ e,r e*C i e=b ↔ B i=b ∧ ∀ e,0<r e → C i e=0) := by
  obtain ⟨i,h,v⟩ := avoid
  intro r n
  have g (j : V) (e : E) := mul_nonneg (n e) (cn j e)
  have u (j : V) := sum_nonneg (s:=univ) fun e _ => g j e
  refine ⟨⟨i,by simp [v,h]⟩,fun j => by linarith [base j,u j],fun j => ?_⟩
  constructor
  · intro eq
    refine ⟨by linarith [base j,u j],fun e ep => ?_⟩
    have s := single_le_sum (f:=fun k => r k*C j k) (fun k _ => g j k) (mem_univ e)
    by_contra z
    linarith [base j,mul_pos ep (lt_of_le_of_ne (cn j e) (Ne.symm z))]
  rintro ⟨z,a⟩
  have l (e : E) : r e*C j e=0 := by
    rcases (n e).eq_or_lt with t|t
    · rw [←t,zero_mul]
    rw [a e t,mul_zero]
  simp [l,z]

theorem binarySpare (d cheap a common : ℝ) (strict : cheap<d) (added : 0<a) :
    common+a*cheap<common+a*d := by linarith [mul_lt_mul_of_pos_left strict added]

theorem uniqueCross (a c f s t : ℝ) (fp : 0<f)
    (one : a+s*f=c) (two : a+t*f=c) : s=t :=
  mul_right_cancel₀ fp.ne' (by linarith : s*f=t*f)

theorem R2 (b B L : ℝ) (bp : 0<b) (strict : b<B) (lp : 0<L) :
    b/B*B=b ∧ b/B*L<L := by
  have h := bp.trans strict
  exact ⟨div_mul_cancel₀ _ h.ne',mul_lt_of_lt_one_left lp ((div_lt_one h).mpr strict)⟩

theorem sharpBudget (x y a b z t : ℝ) (cap : z≤x*y)
    (an : 0<a) (bn : 0<b) (tight : 2*t=x*a+y*b)
    (sq : t^2=z*a*b) : x*a=y*b ∧ z=x*y := by
  have h := congrArg (fun v : ℝ => v^2) tight
  have g := mul_le_mul_of_nonneg_right cap (mul_pos an bn).le
  have r : x*a=y*b := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg (x*a-y*b)]
  refine ⟨r,mul_right_cancel₀ (mul_pos an bn).ne' ?_⟩
  linarith [show (x*a-y*b)^2=0 by rw [r];ring]

end AuditXXII
