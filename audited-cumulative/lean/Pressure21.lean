import ConeLaw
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

variable {I : Type} [Fintype I] [Nonempty I]

theorem PATH1 (W : V → ℝ) (P : I → V → ℝ) (c : ℝ)
    (pos : ∀ j,0<W j) (tot : ∑ j,W j=1)
    (row : ∀ i,∑ j,W j*P i j=c)
    (stationary : ∀ f : V → ℝ,∑ j,f j=0 → ∃ i,0≤∑ j,f j*P i j) :
    ∃ p,ExactLaw.Law p ∧ ∀ j,∑ i,p i*P i j=c := by
  have alt (z : V → ℝ) (_ : ∀ j,0≤z j) : ∃ i, ∑ j,z j*(P i j-c)≤0 := by
    let m := ∑ j,z j
    have h : ∑ j,(m*W j-z j)=0 := by rw [sum_sub_distrib,←mul_sum,tot,mul_one,sub_self]
    obtain ⟨i,t⟩ := stationary _ h
    simp only [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,row] at t
    refine ⟨i,?_⟩
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    unfold m at t
    linarith
  obtain ⟨p,hp,s,h⟩ := Insertion.minimax (fun i j => P i j-c) alt
  simp only [mul_sub,sum_sub_distrib,←sum_mul,s,one_mul] at h
  refine ⟨p,⟨hp,s⟩,fun j => ?_⟩
  have zero : ∑ k,W k*(c-∑ i,p i*P i k)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,tot,one_mul,mul_sum]
    rw [sum_comm]
    have e (i : I) : ∑ k,W k*(p i*P i k)=p i*c := by
      rw [←row i,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp only [e,←sum_mul,s,one_mul,sub_self]
  have z := single_le_sum (f:=fun k => W k*(c-∑ i,p i*P i k))
    (fun k _ => mul_nonneg (pos k).le (by linarith [h k])) (mem_univ j)
  rw [zero] at z
  apply le_antisymm (by linarith [h j])
  by_contra! e
  exact (mul_pos (pos j) (sub_pos.mpr e)).not_ge z

theorem rowTotal (W x d : V → ℝ) (t q : ℝ)
    (quota : ∑ j,x j=1/2) (cost : ∑ j,x j*d j=2*q)
    (full : ∀ j,d j<t → x j=W j) (empty : ∀ j,t<d j → x j=0) :
    ∑ j,W j*max (t-d j) 0=t/2-2*q := by
  have eq (j : V) : W j*max (t-d j) 0=x j*(t-d j) := by
    rcases lt_trichotomy (d j) t with h|h|h
    · rw [full j h,max_eq_left (by linarith)]
    · simp [h]
    rw [empty j h,max_eq_right (by linarith),mul_zero,zero_mul]
  simp only [eq,mul_sub,sum_sub_distrib,←sum_mul,quota,cost]
  ring

end AuditXXI
