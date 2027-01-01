import MaskFive
import Quadratic
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def μ (p f : V → ℝ) := ∑ i,p i*f i
theorem addμ (p f g : V → ℝ) :
    μ p (fun i => f i+g i)=μ p f+μ p g := by simp [μ,mul_add,sum_add_distrib]
theorem subμ (p f g : V → ℝ) :
    μ p (fun i => f i-g i)=μ p f-μ p g := by simp [μ,mul_sub,sum_sub_distrib]
theorem swapμ (p : V → ℝ) (f : V → V → ℝ) :
    μ p (fun i => μ p (f i))=μ p (fun j => μ p (fun i => f i j)) := by
  unfold μ
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
def sample (p : V → ℝ) (A : V → V → Bool) (F : Mask) :=
  μ p fun x0 => μ p fun x1 => μ p fun x2 => μ p fun x3 => μ p fun x4 => (F (A x0 x1) (A x0 x2) (A x0 x3) (A x0 x4) (A x1 x2) (A x1 x3) (A x1 x4) (A x2 x3) (A x2 x4) (A x3 x4) : ℝ)
variable (p : V → ℝ) (A : V → V → Bool)
theorem sampleAdd (F G : Mask) :
    sample p A (addM F G)=sample p A F+sample p A G := by
  simp only [sample,addM,Int.cast_add,addμ]
theorem sample0 (h : ∀ i j,A i j=A j i) (F : Mask) :
    sample p A (flip0 F)=sample p A F := by
  unfold sample flip0
  conv_rhs => rw [swapμ]
  simp only [h]
theorem sample1 (h : ∀ i j,A i j=A j i) (F : Mask) :
    sample p A (flip1 F)=sample p A F := by
  unfold sample flip1
  apply congrArg (μ p)
  funext x
  conv_rhs => rw [swapμ]
  simp only [h]
theorem sample2 (h : ∀ i j,A i j=A j i) (F : Mask) :
    sample p A (flip2 F)=sample p A F := by
  unfold sample flip2
  apply congrArg (μ p)
  funext x
  apply congrArg (μ p)
  funext x
  conv_rhs => rw [swapμ]
  simp only [h]
theorem sample3 (h : ∀ i j,A i j=A j i) (F : Mask) :
    sample p A (flip3 F)=sample p A F := by
  unfold sample flip3
  apply congrArg (μ p)
  funext x
  apply congrArg (μ p)
  funext x
  apply congrArg (μ p)
  funext x
  conv_rhs => rw [swapμ]
  simp only [h]

theorem nonnegμ (h : ∀ i,0 ≤ p i) (f : V → ℝ) (u : ∀ i,0 ≤ f i) :
    0 ≤ μ p f := sum_nonneg fun i _ => mul_nonneg (h i) (u i)

theorem weighted (h : ∀ i,0 ≤ p i) (s : ∀ i j,A i j=A j i)
    (free : ∀ i j k,(A i j && A i k && A j k) = false) : 0 ≤ sample p A residual := by
  have m : 0 ≤ sample p A sym5 := by
    unfold sample
    apply nonnegμ p h
    intro x0
    apply nonnegμ p h
    intro x1
    apply nonnegμ p h
    intro x2
    apply nonnegμ p h
    intro x3
    apply nonnegμ p h
    intro x4
    have t := maskCheck (A x0 x1) (A x0 x2) (A x0 x3) (A x0 x4) (A x1 x2) (A x1 x3) (A x1 x4) (A x2 x3) (A x2 x4) (A x3 x4)
    simp only [safe,triangle,free,Bool.false_or,decide_eq_true_eq] at t
    exact_mod_cast t
  simp only [sym5,symOp5,symOp4,symOp3,symOp2,sampleAdd,sample0 p A s,sample1 p A s,
    sample2 p A s,sample3 p A s] at m
  linarith

end CenterXI
