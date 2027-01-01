import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

theorem lowerSteps (n : ℕ) (t : ℕ → ℝ) (event : ℕ → Prop) (a : ℝ)
    (mono : ∀ i < n,t i ≤ t (i+1)) (valid : ∀ i < n,event i → t (i+1) ≤ a) :
    (∑ i ∈ range n,if event i then t (i+1)-t i else 0) ≤ max (a-t 0) 0 := by
  have h (k : ℕ) (u : k ≤ n) :
      (∑ i ∈ range k,if event i then t (i+1)-t i else 0) ≤
      min (t k-t 0) (max (a-t 0) 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have b := le_min_iff.mp (ih (by omega))
      have e := mono k u
      rw [sum_range_succ]
      split
      · rename_i g
        exact le_min (by linarith [b.1]) (le_trans (by linarith [b.1,valid k u g] :
          _ ≤ a-t 0) (le_max_left _ _))
      · exact le_min (by linarith [b.1]) (by simpa using b.2)
  exact (h n le_rfl).trans (min_le_right _ _)

theorem upperSteps (n : ℕ) (t : ℕ → ℝ) (event : ℕ → Prop) (a c : ℝ)
    (start : c ≤ t 0) (mono : ∀ i < n,t i ≤ t (i+1))
    (valid : ∀ i < n,event i → a ≤ t i) :
    (∑ i ∈ range n,if event i then t (i+1)-t i else 0) ≤
      max (t n-max c a) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := ih (fun i h => mono i (by omega)) (fun i h => valid i (by omega))
    have e := mono n (by omega)
    have ge : c ≤ t n := by
      have h (k : ℕ) (u : k ≤ n) : c ≤ t k := by
        induction k with
        | zero => exact start
        | succ k ih => exact (ih (by omega)).trans (mono k (by omega))
      exact h n le_rfl
    rw [sum_range_succ]
    split
    · rename_i g
      have l := max_le ge (valid n (by omega) g)
      rw [max_eq_left (sub_nonneg.mpr l)] at b
      exact le_trans (by linarith : _ ≤ t (n+1)-max c a) (le_max_left _ _)
    · rw [add_zero]
      exact b.trans (max_le_max (by linarith) le_rfl)

theorem clippedEvent (a e z l c : ℝ) (err : a-z ≤ e) (hit : z ≤ l) :
    a-e ≤ max c l := le_trans (by linarith : a-e ≤ l) (le_max_right _ _)

theorem twoActive (t d z : ℝ) (p : 1/12 ≤ t) (h : d ≤ 4*t)
    (u : 2*(t-1/12) ≤ z) : d*(t-1/12) ≤ 2*t*z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p),
    mul_le_mul_of_nonneg_left u (show 0 ≤ t by linarith)]

theorem oneActive (t d : ℝ) (p : 1/12 ≤ t) (h : d ≤ 1/2) :
    d*(t-1/12) ≤ 2*t^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p),sq_nonneg (t-1/6)]

end PivotIX
