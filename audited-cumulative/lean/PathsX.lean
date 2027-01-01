import LapX
import PathCount
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]
variable {A : V → V → ℝ} {p : V → ℝ}
variable (s : ∀ i j,A i j=A j i) (bA : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)

include s bA tf n m in
theorem slackX :
    0 ≤ 2*edge (wt A p) (fun i j => B A (p*A i) (p*A j))-
      (∑ i,p i*T A p i*action A p (T A p) i)+c*(∑ i,p i*T A p i*T A p i) := by
  let F := fun i j => decide (A i j=1)
  have q (i j) : bit (F i j)=A i j := by rcases bA i j with h|h <;> simp [F,bit,h]
  have t (i j k) : (F i j && F i k && F j k)=false := by
    by_cases e : A i j=1
    · by_cases d : A i k=1
      · simp [F,e,d]; exact tf i j k e d
      simp [F,d]
    simp [F,e]
  have e := path47 p F n m (fun i j => by simp [F,s i j]) t
  have e2 : walk2 p F=∑ i,p i*T A p i*T A p i := by
    unfold walk2 μ
    simp only [q,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold T
    rw [mul_sum univ _ (p i),sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum,s j i]
    exact sum_congr rfl fun k _ => by ring
  have e3 : walk3 p F=∑ i,p i*T A p i*action A p (T A p) i := by
    unfold walk3 μ
    simp only [q,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold action T
    rw [mul_sum univ _ (p i),sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [s j i]
    simp only [Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have e4 : cycle4 p F=2*edge (wt A p) (fun i j => B A (p*A i) (p*A j)) := by
    unfold cycle4 μ edge
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    simp only [q,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symmetry s]
    simp only [wt,B,T,Pi.mul_apply,mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rwa [e2,e3,e4] at e

end AuditXII
