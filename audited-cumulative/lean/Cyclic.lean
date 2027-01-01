import Mathlib.Algebra.Group.Fin.Basic
import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

variable {n : ℕ}

def slice (j : Fin n) (u : ℝ) (i : Fin n) :=
  if i.val < j.val then (1:ℝ) else if i=j then u else 0

theorem sliceMass (j : Fin n) (u : ℝ) : ∑ i,slice j u i=(j.val : ℝ)+u := by
  have e (i : Fin n) : slice j u i=(if i.val < j.val then (1:ℝ) else 0)+
      (if i=j then u else 0) := by
    by_cases h : i=j
    · simp [h,slice]
    simp [slice,h]
  have c : (univ.filter fun i : Fin n => i.val < j.val).card=j.val := by
    refine Eq.trans ?_ (card_fin j.val)
    refine card_bij (fun i hi => ⟨i.val,(mem_filter.mp hi).2⟩) (by simp) ?_ ?_
    · intro a _ b _ h
      exact Fin.ext (congrArg (@Fin.val j.val) h)
    · intro b _
      exact ⟨⟨b.val,lt_trans b.isLt j.isLt⟩,mem_filter.mpr ⟨mem_univ _,b.isLt⟩,rfl⟩
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,←sum_filter]
  rw [sum_const,c]
  simp

theorem cyclic [NeZero n] (j : Fin n) (u : ℝ) (c : Fin n → ℝ) :
    ∃ t : Fin n, (∑ i,slice j u (i+t))=(j.val : ℝ)+u ∧
    (∑ i,c i*slice j u (i+t)) ≤ (∑ i,c i)*((j.val : ℝ)+u)/n := by
  have e (i : Fin n) : ∑ t,slice j u (i+t)=(j.val : ℝ)+u :=
    (Equiv.sum_comp (Equiv.addLeft i) (slice j u)).trans (sliceMass j u)
  have a : (0 : ℝ)<n := by exact_mod_cast NeZero.pos n
  have h : (∑ t,∑ i,c i*slice j u (i+t)) ≤
      ∑ _t : Fin n,(∑ i,c i)*((j.val : ℝ)+u)/n := by
    rw [sum_comm]
    simp only [←mul_sum,e,←sum_mul,sum_const,card_fin,nsmul_eq_mul,mul_div_cancel₀ _ a.ne']
    exact le_rfl
  obtain ⟨t,_,b⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨t,(Equiv.sum_comp (Equiv.addRight t) (slice j u)).trans (sliceMass j u),b⟩

theorem sliceBox (j i : Fin n) (u : ℝ) (b : 0 ≤ u ∧ u ≤ 1) :
    0 ≤ slice j u i ∧ slice j u i ≤ 1 := by
  unfold slice
  split_ifs <;> simp [b.1,b.2]

end PivotIX
