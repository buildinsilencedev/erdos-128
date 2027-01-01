import Symmetry
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def bill (A : V → V → ℝ) (s : V → ℝ) := ∑ i, ∑ j, A i j*(s i*s j)

theorem expected (A : V → V → ℝ) (x : S → V → ℝ) (p : S → ℝ) :
    av p (fun r => bill A (x r)) =
      ∑ i, ∑ j, A i j * av p (fun r => x r i*x r j) := by
  simp only [bill,swap,avMul]

theorem roundingCost {x : S → V → ℝ} {c : ℝ} (hp : Prob p)
    (hs : Exchange.Half w s) (hx : ∀ r, Exchange.Half w (x r))
    (bound : ∀ i, w i ≤ c)
    (neg : ∀ i j, i ≠ j → av p (fun r => x r i*x r j) ≤ s i*s j)
    (A : V → V → ℝ) (box : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (diag : ∀ i, A i i=0) :
    0 ≤ bill A s/2-av p (fun r => bill A (x r))/2 ∧
    bill A s/2-av p (fun r => bill A (x r))/2 ≤ c/4 := by
  let B := fun _ _ : V => (1:ℝ)
  have all (z : V → ℝ) (h : Exchange.Half w z) : bill B z = (1/2)^2 := by
    simp only [bill,B,one_mul,←mul_sum,←sum_mul,h.2,sq]
  have m : av p (fun r => bill B (x r)) = bill B s := by
    simp only [all s hs,all _ (hx _),ac hp]
  let y := fun i j => av p (fun r => x r i*x r j)
  have d : (∑ i, y i i) ≤ c/2 := by
    have f := avg_le hp (f:=fun r => ∑ i, x r i*x r i) (g:=fun _ => c/2) (fun r => by
      apply le_trans (b:=∑ i, c*x r i)
      · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (((hx r).1 i).2.trans (bound i)) ((hx r).1 i).1
      rw [←mul_sum,(hx r).2]; exact le_of_eq (by ring))
    rw [swap,ac hp] at f
    exact f
  rw [expected] at m ⊢
  simp only [B,bill,one_mul] at m
  have l : (∑ i, ∑ j, A i j*y i j) ≤ bill A s := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases e : i=j
    · simp [e,diag]
    exact mul_le_mul_of_nonneg_left (neg i j e) (box i j).1
  have h : bill A s-(∑ i, ∑ j, A i j*y i j) ≤
      (∑ i, ∑ j, s i*s j)-(∑ i, ∑ j, y i j)+(∑ i, y i i) := by
    rw [bill,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have e : y i i = ∑ j, if j=i then y i j else 0 := by simp
    rw [e,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    split
    · next eq => subst j; rw [diag]; nlinarith [sq_nonneg (s i)]
    next ne =>
      rw [add_zero,←mul_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (neg i j (Ne.symm ne))) (box i j).2
  change (∑ i, ∑ j, y i j) = _ at m
  rw [m] at h
  change 0 ≤ bill A s/2-(∑ i, ∑ j, A i j*y i j)/2 ∧ bill A s/2-(∑ i, ∑ j, A i j*y i j)/2 ≤ c/4
  constructor <;> linarith

end Joint
