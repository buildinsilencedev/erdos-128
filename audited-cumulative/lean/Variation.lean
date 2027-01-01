import Obstruction
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def price (L U d : ℝ) := if 0 ≤ d then L else U

theorem endpoints {L U d : ℝ} (o : L ≤ U) :
    L ≤ price L U d ∧ price L U d ≤ U ∧
    ∀ l, L ≤ l → l ≤ U → price L U d*d ≤ l*d := by
  unfold price
  split
  · next h => exact ⟨le_rfl,o,fun _ a _ => mul_le_mul_of_nonneg_right a h⟩
  next h => exact ⟨o,le_rfl,fun _ _ a => mul_le_mul_of_nonpos_right a (le_of_not_ge h)⟩

def tangent (x h v : I → ℝ) :=
  (∑ i,v i)=0 ∧ (∀ i, x i=0 → 0 ≤ v i) ∧ (∀ i, x i=1 → v i ≤ h i)

theorem linearMin (x h d : I → ℝ) (L U : ℝ) (o : L ≤ U)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (occ : ∀ i, 0 < x i → d i ≤ L) (vac : ∀ i, x i < 1 → U ≤ d i)
    (lo : ∃ i, 0 < x i ∧ d i=L) (hi : ∃ i, x i < 1 ∧ d i=U) :
    let a := avg h x
    let b := (∑ i,h i*x i*d i)-price L U a*a
    (∀ v, tangent x h v → b ≤ avg v d) ∧
    ∃ k v, tangent x h v ∧ (∀ i, i ≠ k → v i=h i*x i) ∧ avg v d=b := by
  let a := avg h x
  let l := price L U a
  have e := endpoints (d:=a) o
  have el : L ≤ l := e.1
  have eu : l ≤ U := e.2.1
  constructor
  · intro v t
    have b (i) : h i*x i*(d i-l) ≤ v i*(d i-l) := by
      rcases lt_trichotomy (d i) l with g|g|g
      · have u : x i=1 := le_antisymm (box i).2 (le_of_not_gt fun b => by linarith [vac i b])
        rw [u,mul_one]
        exact mul_le_mul_of_nonpos_right (t.2.2 i u) (by linarith)
      · simp [g]
      have u : x i=0 := le_antisymm (le_of_not_gt fun b => by linarith [occ i b]) (box i).1
      rw [u,mul_zero,zero_mul]
      exact mul_nonneg (t.2.1 i u) (by linarith)
    have w := sum_le_sum (s:=univ) (fun i _ => b i)
    simp only [mul_sub,sum_sub_distrib,←sum_mul,t.1,zero_mul,sub_zero] at w
    change (∑ i,h i*x i*d i)-l*a ≤ _
    rw [mul_comm l]
    exact w
  obtain ⟨k,eq,n,p⟩ : ∃ k, d k=l ∧ (x k=0 → a ≤ 0) ∧ (x k=1 → 0 ≤ a) := by
    unfold l price
    split
    · next u =>
      obtain ⟨k,b,c⟩ := lo
      exact ⟨k,c,fun e => by linarith,fun _ => u⟩
    next u =>
      obtain ⟨k,b,c⟩ := hi
      exact ⟨k,c,fun _ => by linarith,fun e => by linarith⟩
  let v := fun i => h i*x i-(if i=k then a else 0)
  refine ⟨k,v,⟨?_,?_,?_⟩,fun i u => by simp [v,u],?_⟩
  · simp [v,sum_sub_distrib,a,avg]
  · intro i z
    by_cases g : i=k
    · subst i; simpa [v,z] using n z
    simp [v,g,z]
  · intro i z
    by_cases g : i=k
    · subst i; simpa [v,z] using p z
    simp [v,g,z]
  change avg v d=(∑ i,h i*x i*d i)-l*a
  simp [avg,v,sub_mul,sum_sub_distrib,ite_mul,eq,mul_comm a]

end Pooling
