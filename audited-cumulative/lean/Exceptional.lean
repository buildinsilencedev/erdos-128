import InsertionMini
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def touch (H : I → Prop) (p q : I) := H p ∨ H q

theorem area (w : I → ℝ) (H : I → Prop) (A : I → I → Prop) (n : ∀ i, 0 ≤ w i)
    (m : ∑ i,w i=1) (hit : ∀ i j, A i j → touch H i j) :
    (∑ i, ∑ j, if A i j then w i*w j else 0) ≤ 2*∑ i,if H i then w i else 0 := by
  let u := fun i => if H i then w i else 0
  have e (i j) : (if A i j then w i*w j else 0) ≤ u i*w j+w i*u j := by
    have v := hit i j
    unfold touch at v
    unfold u
    split_ifs <;> (first | linarith [mul_nonneg (n i) (n j)] | tauto)
  apply le_trans (b:=∑ i,∑ j,(u i*w j+w i*u j))
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => e i j
  simp only [sum_add_distrib,←mul_sum,←sum_mul,m,mul_one,one_mul]
  change (∑ i,u i)+(∑ i,u i) ≤ 2*∑ i,u i
  exact le_of_eq (by ring)

omit [Fintype I] [Fintype S] in
theorem compatibility (old : I → S) (F : I → I → Prop) (M : S → S → Prop)
    (H : I → Prop) (C : S → S → ℝ) (θ : ℝ)
    (legs : ∀ i j, ¬H i → ¬H j → F i j → M (old i) (old j))
    (tips : ∀ i j k, H i → ¬H j → ¬H k → F i j → F i k → ¬M (old j) (old k))
    (K : S → S → ℝ)
    (bound : ∀ i j, M i j → K i j=0 → C i j ≤ θ) :
    (∀ i j, F i j → K (old i) (old j)=0 → θ < C (old i) (old j) → touch H i j) ∧
    ∀ i, H i → ∀ a b, (∃ j, ¬H j ∧ F i j ∧ old j=a) →
      (∃ k, ¬H k ∧ F i k ∧ old k=b) → ¬M a b := by
  constructor
  · intro i j e k c
    unfold touch
    by_contra! z
    exact (not_lt.mpr (bound _ _ (legs i j z.1 z.2 e) k)) c
  rintro i h _ _ ⟨j,v,f,rfl⟩ ⟨k,u,g,rfl⟩
  exact tips i j k h v u f g

theorem hitFloor (w x y u v : I → ℝ) (n : ∀ i, 0 ≤ w i)
    (free : ∀ i, u i=0 ∨ v i=0) :
    (∑ i,w i*min (x i^2) (y i^2)) ≤
      (∑ i,w i*(x i-u i)^2)+(∑ i,w i*(y i-v i)^2) := by
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (n i)
  rcases free i with h|h
  · rw [h,sub_zero]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [h,sub_zero]; exact (min_le_right _ _).trans (le_add_of_nonneg_left (sq_nonneg _))

end Pooling
