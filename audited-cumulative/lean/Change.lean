import Cubic
import Variation
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

theorem combine {x y C θ σ r : ℝ}
    (contact : y ≠ 0 → C=θ*slope σ r) (atZero : y=0 → r=1) (gx gy : ℝ) :
    θ*(gy-gx)+(x-y)*C-(if y=0 then x*(C-θ) else 0)+θ*σ/4*(x-y)^2 =
      -θ*(gx-gy-slope σ r*(x-y)-σ/4*(x-y)^2) := by
  by_cases h : y=0
  · rw [ite_eq_left h,atZero h,h,slope,div_one]; ring
  rw [ite_eq_right h,contact h]; ring

theorem selector (p : S → ℝ) (x : S → I → ℝ) (l : S → ℝ) (R h b : I → ℝ)
    (bias : avg h b=0)
    (law : ∀ i, avg p (fun s => l s*x s i)=R i+b i) :
    avg p (fun s => l s*avg h (x s))=avg h R := by
  have e : avg p (fun s => l s*avg h (x s)) =
      ∑ i,h i*avg p (fun s => l s*x s i) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring
  rw [e]
  unfold avg at bias
  simp only [law,mul_add,sum_add_distrib,bias,add_zero]
  rfl

theorem strictLoss (w d : I → ℝ) (n : ∀ i, 0 ≤ w i) (p : ∀ i, 0 ≤ d i)
    (one : ∃ i, 0 < w i ∧ 0 < d i) {a b θ : ℝ} (t : 0 < θ) (l : a ≤ b) :
    a-b-θ*avg w d < 0 := by
  obtain ⟨i,wi,di⟩ := one
  have u : 0 < avg w d := sum_pos' (fun j _ => mul_nonneg (n j) (p j))
    ⟨i,mem_univ _,mul_pos wi di⟩
  linarith [mul_pos t u]

theorem clebsch {e sep other : ℝ} (step : e = 1/100000000)
    (a : 392/1000 ≤ sep) (b : other ≤ 3*(306/1000+8*e)) :
    other < sep*(3-7*e) := by
  subst e
  linarith


end Pooling
