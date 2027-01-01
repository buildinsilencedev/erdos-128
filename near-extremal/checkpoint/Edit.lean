import Repair
import Close
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def old (G : Graph V) (I : J → V → Prop) : Graph V where
  adj i j := G.adj i j ∧ ∀ k, I k i → ¬ I k j
  symm h := ⟨G.symm h.1,fun k a b => h.2 k b a⟩
  free h g f := G.free h.1 g.1 f.1

def link (G : Graph V) (I : J → V → Prop) : V ⊕ J → V ⊕ J → Prop
  | .inl i,.inl j => (old G I).adj i j
  | .inr j,.inl i => I j i
  | .inl i,.inr j => I j i
  | .inr _,.inr _ => False

def edited (G : Graph V) (I : J → V → Prop) : Graph (V ⊕ J) where
  adj := link G I
  symm := by
    rintro (i|i) (j|j) h
    · exact (old G I).symm h
    all_goals exact h
  free := by
    rintro (i|i) (j|j) (k|k) h g f
    · exact (old G I).free h g f
    · exact h.2 k g f
    · exact g.2 j h f
    · exact f
    · exact f.2 i h g
    · exact g
    · exact h
    · exact h

theorem conflict (G : Graph V) (I : J → V → Prop) (hu : 0 ≤ u) (le : u ≤ w) :
    Q G u - ∑ j, Q G (cut (I j) w) ≤ Q (old G I) u := by
  have hw := hu.trans le
  unfold Q E D M
  simp only [← sum_div,mul_sum]
  apply sub_le_iff_le_add.mpr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sum_comm (f:=fun (k : J) (i : V) =>
    ∑ j, cut (I k) w i * cut (G.adj i) (cut (I k) w) j),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_comm (f:=fun (k : J) (j : V) => cut (I k) w i * cut (G.adj i) (cut (I k) w) j),
    ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have z (k : J) : 0 ≤ cut (I k) w i * cut (G.adj i) (cut (I k) w) j :=
    mul_nonneg (cut0 _ hw i) (cut0 _ (cut0 _ hw) j)
  have b := sum_nonneg (s:=univ) (fun k _ => z k)
  by_cases h : (old G I).adj i j
  · simpa [cut,h,h.1] using b
  rw [show cut ((old G I).adj i) u j = 0 by simp [cut,h],mul_zero,zero_add]
  by_cases a : G.adj i j
  · change ¬ (G.adj i j ∧ ∀ k, I k i → ¬ I k j) at h
    simp only [a,true_and] at h
    push Not at h
    obtain ⟨k,p,q⟩ := h
    apply le_trans _ (single_le_sum (fun k _ => z k) (mem_univ k))
    simpa [cut,a,p,q] using mul_le_mul (le i) (le j) (hu j) (hw i)
  simp [cut,a]

theorem energy (G : Graph V) (I : J → V → Prop) (y : V ⊕ J → ℝ) :
    Q (edited G I) y = Q (old G I) (y ∘ Sum.inl) +
      ∑ j, y (.inr j) * M (cut (I j) (y ∘ Sum.inl)) := by
  unfold Q E D M
  rw [Fintype.sum_sum_type]
  have a (i j : V) : cut ((edited G I).adj (.inl i)) y (.inl j) =
      cut ((old G I).adj i) (y ∘ Sum.inl) j := rfl
  have b (i : V) (j : J) : cut ((edited G I).adj (.inl i)) y (.inr j) =
      if I j i then y (.inr j) else 0 := by
    by_cases h : I j i <;> simp [cut,show (edited G I).adj (.inl i) (.inr j) ↔ I j i from Iff.rfl,h]
  have c (i : J) (j : V) : cut ((edited G I).adj (.inr i)) y (.inl j) =
      cut (I i) (y ∘ Sum.inl) j := rfl
  have d (i j : J) : cut ((edited G I).adj (.inr i)) y (.inr j) = 0 := ite_eq_right (fun h => h)
  simp only [Fintype.sum_sum_type,a,b,c,d,sum_const_zero,add_zero,mul_add,sum_add_distrib]
  simp only [cut,Function.comp_apply]
  have f : (∑ i : V, y (.inl i) * ∑ j : J, if I j i then y (.inr j) else 0) =
      ∑ j : J, y (.inr j) * ∑ i : V, if I j i then y (.inl i) else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp [mul_ite,mul_comm]
  rw [f]
  ring

end Pressure
