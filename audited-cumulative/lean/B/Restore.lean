import B.Common
import B.Scalar
import Mathlib.Tactic.FieldSimp

namespace Astra
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/- M i j = w i * w j * A i j. Selection s is represented by fractions,
   so the corresponding mass vector is fun i => s i * w i. -/
def box (S : Finset V) (s : V → ℝ) :=
  ∀ i, 0 ≤ s i ∧ s i ≤ 1 ∧ (i ∉ S → s i = 0)
def wt (w s : V → ℝ) := ∑ i, s i * w i
def cost (M : V → V → ℝ) (s : V → ℝ) := (∑ i, ∑ j, s i * s j * M i j)/2
def deleted (M : V → V → ℝ) (X Y : Finset V) :=
  fun i j => if (i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X) then 0 else M i j
def noHalf (w : V → ℝ) (M : V → V → ℝ) :=
  ∀ s, box univ s → wt w s = 1/2 → 1/50 < cost M s

omit [Fintype V] [DecidableEq V] in
theorem rect_swap {M : V → V → ℝ} (hs : ∀ i j, M i j = M j i) (X Y : Finset V) :
    rect M X Y = rect M Y X := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j

theorem rect_mask (M : V → V → ℝ) (X Y : Finset V) :
    (∑ i, ∑ j, if i ∈ X ∧ j ∈ Y then M i j else 0) = rect M X Y := by
  have h (i : V) : (∑ j, if i ∈ X ∧ j ∈ Y then M i j else 0) =
      if i ∈ X then ∑ j ∈ Y, M i j else 0 := by
    by_cases hi : i ∈ X <;> simp [hi]
  simp [h,rect]

/-- Restore each deleted edge on the very same half. The indicator of
    the union is at most the sum, including in the overlap. -/
theorem restore {M : V → V → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (X Y : Finset V) {s : V → ℝ} (hb : box univ s) :
    cost M s ≤ cost (deleted M X Y) s + rect M X Y := by
  have hp (i j : V) : s i*s j*M i j ≤ s i*s j*deleted M X Y i j +
      (if i ∈ X ∧ j ∈ Y then M i j else 0) + (if i ∈ Y ∧ j ∈ X then M i j else 0) := by
    have h1 := mul_le_mul_of_nonneg_right
      (show s i*s j ≤ 1 by nlinarith only [(hb i).2.1,(hb j).1,(hb j).2.1])
      (hm i j)
    unfold deleted
    by_cases h : i ∈ X ∧ j ∈ Y <;> by_cases h' : i ∈ Y ∧ j ∈ X <;>
      simp [h,h'] <;> linarith [hm i j]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hp i j
  simp only [sum_add_distrib] at hh
  rw [rect_mask,rect_mask,rect_swap hs Y X] at hh
  unfold cost
  linarith only [hh]

omit [DecidableEq V] in
/-- Fill a residual quota using the exterior. -/
theorem fill {M : V → V → ℝ} {w : V → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, ∑ j, M i j ≤ 2*w i/5)
    {s t : V → ℝ} (hb : box univ (fun i => s i + t i))
    (ht : ∀ i, 0 ≤ t i) :
    cost M (fun i => s i + t i) ≤ cost M s + 2*wt w t/5 := by
  have hp (i j : V) : (s i+t i)*(s j+t j)*M i j ≤
      s i*s j*M i j + t i*M i j + t j*M j i := by
    have h1 : (s i+t i)*(s j+t j) ≤ s i*s j + t i + t j := by
      have h2 : s j ≤ 1 := by linarith only [(hb j).2.1,ht j]
      nlinarith only [mul_le_mul_of_nonneg_left h2 (ht i),
        mul_le_mul_of_nonneg_right (show s i+t i ≤ 1 from (hb i).2.1) (ht j)]
    rw [hs j i]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (hm i j)]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hp i j
  simp only [sum_add_distrib] at hh
  have ht' : (∑ i, ∑ j, t i*M i j) ≤ 2*wt w t/5 := by
    unfold wt
    rw [mul_sum,sum_div]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (hd i) (ht i)]
  have he : (∑ i, ∑ j, t j*M j i) = ∑ j, ∑ i, t j*M j i := sum_comm
  unfold cost
  linarith only [hh,ht',he]

omit [DecidableEq V] in
theorem portion {w : V → ℝ} {S : Finset V} {r : ℝ} (h : 0 ≤ r) (h' : r ≤ mass w S) :
    ∃ s, box S s ∧ wt w s = r := by
  classical
  by_cases h0 : r = 0
  · exact ⟨fun _ => 0, by simp [box], by simp [wt,h0]⟩
  have hm : 0 < mass w S := (lt_of_le_of_ne h (Ne.symm h0)).trans_le h'
  refine ⟨fun i => if i ∈ S then r/mass w S else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa [hi] using And.intro (div_nonneg h hm.le) ((div_le_one hm).mpr h')
    · simp [hi]
  · unfold wt
    simp [ite_mul,← mul_sum]
    exact div_mul_cancel₀ r hm.ne'

/-- Simultaneously combine two quota witnesses, a portion of the intersection
    and a portion of the exterior, with all costs charged to this selection. -/
theorem combine {w : V → ℝ} {M : V → V → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, ∑ j, M i j ≤ 2*w i/5)
    (hn : noHalf w M) {X Y : Finset V} {u v : V → ℝ}
    (hu : box (X \ Y) u) (hv : box (Y \ X) v) {p c : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ mass w (X ∩ Y))
    (hc : 0 ≤ c) (hc' : c ≤ mass w (X ∪ Y)ᶜ)
    (heq : wt w u + wt w v + p + c = 1/2) :
    1/50 < cost M u + cost M v + rect M X Y + 2*c/5 := by
  obtain ⟨d,hb,hp0⟩ := portion hp hp'
  obtain ⟨t,ht,hc0⟩ := portion hc hc'
  let s i := u i + v i + d i
  have hbox : box univ (fun i => s i + t i) := by
    intro i
    have hh := hu i
    have hh' := hv i
    have hi := hb i
    have he := ht i
    simp only [mem_sdiff,mem_inter,mem_union,mem_compl] at hh hh' hi he
    dsimp [s]
    by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> grind
  have ht0 (i : V) := (ht i).1
  have hb0 : box univ s := by
    intro i
    exact ⟨by dsimp [s]; linarith only [(hu i).1,(hv i).1,(hb i).1],
      by linarith only [(hbox i).2.1,ht0 i],by simp⟩
  have hw0 : wt w (fun i => s i + t i) = 1/2 := by
    simp only [wt,s,add_mul,sum_add_distrib] at heq hp0 hc0 ⊢
    linarith only [heq,hp0,hc0]
  have haux (i j : V) : s i*s j*deleted M X Y i j ≤
      u i*u j*M i j + v i*v j*M i j := by
    unfold deleted
    split
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (hu i).1 (hu j).1) (hm i j))
        (mul_nonneg (mul_nonneg (hv i).1 (hv j).1) (hm i j))
    · have h1 := (hu i).2.2
      have h2 := (hu j).2.2
      have h3 := (hv i).2.2
      have h4 := (hv j).2.2
      have h5 := (hb i).2.2
      have h6 := (hb j).2.2
      simp only [mem_sdiff,mem_inter] at h1 h2 h3 h4 h5 h6
      dsimp [s]
      apply le_of_eq
      grind
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => haux i j
  simp only [sum_add_distrib] at hsum
  have hdel : cost (deleted M X Y) s ≤ cost M u + cost M v := by
    unfold cost
    linarith only [hsum]
  have hh := fill hm hs hd (s := s) (t := t) hbox ht0
  linarith only [hn _ hbox hw0,hh,hdel,restore hm hs X Y hb0,hc0]

#check @restore
#print axioms restore
#check @combine
#print axioms combine
end
end Astra
