import InsertionMini
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace BlockGate
open Finset Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

def PrefixOK (x p : I → ℝ) (l h : ℝ) :=
  (∑ i,if p i < l then x i else 0) ≤ h ∧ h ≤ ∑ i,if p i ≤ l then x i else 0
def dual (x p : I → ℝ) (l h : ℝ) := l*h-∑ i,x i*max (l-p i) 0
def feasible (x y : I → ℝ) (h : ℝ) :=
  (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧ (∑ i,y i)=h

theorem quantile [Nonempty I] (x p : I → ℝ) (n : ∀ i, 0 ≤ x i) (h : ℝ)
    (hn : 0 ≤ h) (hu : h ≤ ∑ i,x i) : ∃ j, PrefixOK x p (p j) h := by
  let B := univ.filter fun j => h ≤ ∑ i,if p i ≤ p j then x i else 0
  obtain ⟨k,_,g⟩ := exists_max_image univ p univ_nonempty
  have bk : k ∈ B := mem_filter.mpr ⟨mem_univ _,by simpa [fun i => g i (mem_univ i)] using hu⟩
  obtain ⟨j,bj,m⟩ := exists_min_image B p ⟨k,bk⟩
  refine ⟨j,?_,(mem_filter.mp bj).2⟩
  let A := univ.filter fun i => p i < p j
  by_cases e : A.Nonempty
  · obtain ⟨i,hi,q⟩ := exists_max_image A p e
    by_contra! u
    have b : i ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _,u.le.trans ?_⟩
      apply sum_le_sum
      intro r _
      split
      · next a => rw [ite_eq_left (q r (mem_filter.mpr ⟨mem_univ _,a⟩))]
      split
      · exact n _
      exact le_rfl
    exact (not_lt.mpr (m i b)) (mem_filter.mp hi).2
  have z (i) : ¬p i < p j := fun a => e ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  simpa [z] using hn

theorem support {x y : I → ℝ} {h : ℝ} (f : feasible x y h) (p : I → ℝ) (l : ℝ) :
    dual x p l h ≤ ∑ i,y i*p i := by
  rw [dual,←f.2,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_right (f.1 i).2 (le_max_right (l-p i) 0),
    mul_le_mul_of_nonneg_left (le_max_left (l-p i) 0) (f.1 i).1]

theorem fill {x p : I → ℝ} {l h : ℝ} (n : ∀ i, 0 ≤ x i) (pr : PrefixOK x p l h) :
    ∃ y, feasible x y h ∧ (∑ i,y i*p i)=dual x p l h := by
  let b := fun i => if p i < l then x i else 0
  let t := fun i => if p i=l then x i else 0
  let B := ∑ i,b i
  let T := ∑ i,t i
  have low : B ≤ h := pr.1
  have high : h ≤ B+T := by
    unfold B T
    rw [←sum_add_distrib]
    apply pr.2.trans
    apply sum_le_sum
    intro i _
    unfold b t
    rcases lt_trichotomy (p i) l with a|a|a
    · simp [a,a.le,a.ne]
    · simp [a]
    simp [not_le.mpr a,not_lt.mpr a.le,a.ne']
  let r := (h-B)/T
  have tn : 0 ≤ T := by linarith
  have rn : 0 ≤ r := div_nonneg (sub_nonneg.mpr low) tn
  have ru : r ≤ 1 := by
    rcases tn.eq_or_lt with q|q
    · simp [r,←q]
    exact (div_le_one q).mpr (by linarith)
  let y := fun i => b i+r*t i
  have mass : ∑ i,y i=h := by
    simp only [y,sum_add_distrib,←mul_sum]
    change B+r*T=h
    rcases tn.eq_or_lt with q|q
    · rw [←q,mul_zero]; linarith
    unfold r; rw [div_mul_cancel₀ _ q.ne']; ring
  refine ⟨y,⟨?_,mass⟩,?_⟩
  · intro i
    rcases lt_trichotomy (p i) l with a|a|a
    · simp [y,b,t,a,a.ne,n i]
    · simpa [y,b,t,a] using And.intro (mul_nonneg rn (n i)) (mul_le_of_le_one_left (n i) ru)
    simp [y,b,t,not_lt.mpr a.le,a.ne',n i]
  rw [dual,←mass,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (p i) l with a|a|a
  · simp [y,b,t,a,a.ne,max_eq_left (sub_nonneg.mpr a.le)]; ring
  · simp [a,mul_comm]
  simp [y,b,t,not_lt.mpr a.le,a.ne',max_eq_right (sub_nonpos.mpr a.le)]

end BlockGate
