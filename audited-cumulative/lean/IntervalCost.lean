import Cyclic
import Payment
import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

open Exchange

theorem locate (n : ℕ) (z : ℝ) (h : 0 ≤ z) (u : z < n) :
    ∃ j : Fin n, (j.val : ℝ) ≤ z ∧ z < (j.val : ℝ)+1 := by
  induction n with
  | zero => simp at u; linarith
  | succ n ih =>
    by_cases t : z < n
    · obtain ⟨j,a,b⟩ := ih t
      exact ⟨⟨j.val,by omega⟩,a,b⟩
    exact ⟨⟨n,by omega⟩,le_of_not_gt t,by simpa using u⟩

theorem intervalEnergy {n : ℕ} [NeZero n] (D : Fin n → Fin n → ℝ)
    (nn : ∀ i j,0 ≤ D i j) (c : Fin n → ℝ) (z : ℝ) (h : 0 ≤ z) (u : z < n) :
    ∃ (j : Fin n) (r : ℝ) (t : Fin n), 0 ≤ r ∧ r < 1 ∧
      (∑ i,slice j r (i+t))=z ∧
      Q D (fun i => slice j r (i+t))+dot (fun i => slice j r (i+t)) c ≤
      z/n*((∑ i,∑ j,D i j)/2+∑ i,c i) := by
  obtain ⟨j,a,b⟩ := locate n z h u
  let r := z-(j.val : ℝ)
  have rp : 0 ≤ r := sub_nonneg.mpr a
  have ru : r < 1 := by unfold r; linarith
  have eq : (j.val : ℝ)+r=z := by unfold r; ring
  let d := fun i => (∑ j,D i j)/2
  obtain ⟨t,m,v⟩ := cyclic j r (fun i => d i+c i)
  rw [eq] at m v
  refine ⟨j,r,t,rp,ru,m,?_⟩
  let y := fun i => slice j r (i+t)
  have l := edgeCharge D nn y (fun i => sliceBox j _ r ⟨rp,ru.le⟩)
  have e : (∑ i,(d i+c i)*slice j r (i+t))=dot y d+dot y c := by
    simp only [dot,y,add_mul,sum_add_distrib,mul_comm]
  rw [e,sum_add_distrib] at v
  have g : (∑ i,d i)=(∑ i,∑ j,D i j)/2 := by unfold d; rw [sum_div]
  rw [g] at v
  change Q D y+dot y c ≤ _
  change Q D y ≤ dot y d at l
  exact (add_le_add_left l _).trans (v.trans (by apply le_of_eq; ring))

end PivotIX
