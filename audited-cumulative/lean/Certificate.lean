import Obstruction
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

theorem allLaw (p G a b c d e : S → ℝ) (R : ℝ) (n : ∀ s, 0 ≤ p s)
    (m : ∑ s,p s=1)
    (point : ∀ s, 3*(a s+b s)-c s-d s-e s-1/1000 ≤ G s)
    (cost : avg p G ≤ R)
    (contact : R ≤ 1/4 → 99/1000 ≤ avg p a ∧ 99/1000 ≤ avg p b ∧
      avg p c ≤ 101/1000 ∧ avg p d ≤ 101/1000 ∧ avg p e ≤ 101/1000) :
    1/4 < R := by
  by_contra! h
  obtain ⟨u,v,x,y,z⟩ := contact h
  have q (s) : 3*(p s*a s+p s*b s)-p s*c s-p s*d s-p s*e s-p s*(1/1000) ≤ p s*G s := by
    linarith only [mul_le_mul_of_nonneg_left (point s) (n s)]
  have r := sum_le_sum (s:=univ) (fun i _ => q i)
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib,←sum_mul,m] at r
  unfold avg at *
  linarith

theorem weightedRoot (w x : I → ℝ) (n : ∀ i, 0 ≤ w i) (m : ∑ i,w i=1)
    {u : ℝ} (up : 0 ≤ u) (b : avg w (fun i => (x i)^2) ≤ u^2) : avg w x ≤ u := by
  let a := avg w x
  have e (i) : 2*a*(w i*x i) ≤ w i*x i^2+a^2*w i := by
    linarith only [mul_nonneg (n i) (sq_nonneg (x i-a))]
  have t := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,m] at t
  change 2*a*a ≤ avg w (fun i => x i^2)+a^2*1 at t
  change a ≤ u
  nlinarith


end Pooling
