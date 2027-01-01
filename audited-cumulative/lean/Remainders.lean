import Bounds
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def loss (σ r s : ℝ) := charge σ s-charge σ r-
  slope σ r*((1-s^2)-(1-r^2))-σ/4*((1-s^2)-(1-r^2))^2

theorem identity (Q β q qJ V B G M F T R b θ σ : ℝ)
    (base : b=β-θ*q) (project : Q=B+G)
    (res : R=Q-β+θ*σ/4*(V+T)-(G-θ*(qJ-F))) :
    M-b=R+θ*(q-qJ-σ*V/4)+(M-B+θ*F-θ*σ*T/4) := by
  linarith only [base,project,res]

theorem lower {σ θ M b R : ℝ} (w r j s C : I → ℝ) (F : I → Prop)
    (n : ∀ i, 0 ≤ w i) (sp : 0 ≤ σ) (tp : 0 ≤ θ) (rev : 0 < R)
    (old : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (mid : ∀ i, 0 < j i ∧ j i ≤ 1)
    (new : ∀ i, 0 < s i ∧ s i ≤ 1)
    (best : ∀ i, F i → C i=θ*slope σ (s i) ∨ s i=1 ∧ C i ≤ θ)
    (eq : M-b=R+avg w (fun i => θ*loss σ (j i) (r i)+
      if F i then ((1-s i^2)-(1-j i^2))*C i-θ*(charge σ (s i)-charge σ (j i))-
        θ*σ/4*((1-j i^2)-(1-s i^2))^2 else 0)/2) :
    θ*σ/16*avg w (fun i => |(1-r i^2)-(1-j i^2)|^3+
      (if F i then |(1-j i^2)-(1-s i^2)|^3 else 0)) < M-b := by
  rw [eq]
  apply lt_of_le_of_lt _ (lt_add_of_pos_left _ rev)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  unfold avg
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,mul_assoc (w i)]
  apply mul_le_mul_of_nonneg_left _ (n i)
  have a := cubic sp (mid i).1 (mid i).2 (old i).1 (old i).2
  have h := cubic sp (new i).1 (new i).2 (mid i).1.le (mid i).2
  dsimp only at a h
  dsimp only
  unfold loss
  split
  · next f =>
    rcases best i f with e|⟨e,k⟩
    · rw [e]
      linarith only [mul_le_mul_of_nonneg_left a tp,mul_le_mul_of_nonneg_left h tp]
    have u : 0 ≤ 1-j i^2 := by nlinarith [(mid i).1,(mid i).2]
    rw [e] at h ⊢
    simp only [slope,div_one,sub_add_cancel] at h
    linarith only [mul_le_mul_of_nonneg_left a tp,mul_le_mul_of_nonneg_left h tp,
      mul_le_mul_of_nonneg_right k u]
  linarith only [mul_le_mul_of_nonneg_left a tp]

end Pooling
