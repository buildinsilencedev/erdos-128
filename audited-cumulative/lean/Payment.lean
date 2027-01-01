import Exchange
import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

open Exchange
variable {V : Type} [Fintype V]

theorem halfChange (D : V → V → ℝ) (sym : ∀ i j,D i j=D j i)
    (s y : V → ℝ) (n : ∀ i,0 ≤ s i+y i) (mass : ∑ i,(s i+y i)=1)
    (u : ℝ) (small : ∀ i,deg D y i-deg D s i ≤ u) :
    Q D y ≤ Q D s+u/2 := by
  have b := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (small i) (n i)
  simp only [←sum_mul,mass,one_mul] at b
  simp only [add_mul,mul_sub,sum_add_distrib,sum_sub_distrib] at b
  have a := Exchange.symm sym s y
  unfold Q B dot at *
  linarith

theorem edgeCharge (D : V → V → ℝ) (n : ∀ i j,0 ≤ D i j)
    (y : V → ℝ) (b : ∀ i,0 ≤ y i ∧ y i ≤ 1) :
    Q D y ≤ dot y (fun i => (∑ j,D i j)/2) := by
  unfold Q B dot deg
  simp only [←mul_div_assoc,←sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_of_le_one_right (n i j) (b j).2) (b i).1

theorem linearCost (D : V → V → ℝ) (f : ℝ) :
    dot (fun _ => f) (fun i => (∑ j,D i j)/2) = f*((∑ i,∑ j,D i j)/2) ∧
    Q D (fun _ => f)=f^2*((∑ i,∑ j,D i j)/2) := by
  unfold Q B dot deg
  constructor
  · rw [←mul_sum,←sum_div]
  · simp only [←mul_sum,←sum_mul]
    ring

theorem surcharge (e f : ℝ) (n : 0 ≤ e) : e*f ≤ e*f^2+e/4 := by
  linarith only [mul_nonneg n (sq_nonneg (f-1/2))]

theorem budget (c a d l : ℝ) (h : d ≤ c^2/(2*(l+1))) :
    c*a/8+d/4 ≤ c*a/8+c^2/(8*(l+1)) := by
  have u : c^2/(8*(l+1))=c^2/(2*(l+1))/4 := by
    rw [div_div]; congr 1; ring
  rw [u]
  linarith

end PivotIX
