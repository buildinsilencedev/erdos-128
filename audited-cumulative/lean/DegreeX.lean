import LocalEdge
import Correction
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]
variable {A : V → V → ℝ} {p : V → ℝ}
variable (s : ∀ i j,A i j=A j i) (bA : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)

include bA n m in
theorem unitD (i : V) : 0 ≤ T A p i ∧ T A p i ≤ 1 := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (by rcases bA i j with h|h <;> simp [h]) (n j)
  rw [←m]
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (n j) (by rcases bA i j with h|h <;> simp [h])

include bA tf n m in
theorem rowsX (r : c < B A p p) :
    B A p p ≤ 1/2 ∧ ∃ L M a K, rowOK (B A p p) L M a K ∧
    0<L ∧ L ≤ 1/2 ∧ B A p p/2 ≤ L^2 ∧ ∀ i,T A p i ≤ M := by
  have ne : (univ : Finset V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at m
    norm_num at m
  obtain ⟨i,_,u⟩ := exists_max_image univ (T A p) ne
  have bound (j) : T A p j ≤ A i j*(1-T A p i)+(1-A i j)*T A p i := by
    rcases bA i j with e|e
    · simpa [e] using u j (mem_univ _)
    simp only [e,sub_self,zero_mul,add_zero,one_mul]
    apply le_sub_iff_add_le.mpr
    unfold T
    rw [←sum_add_distrib,←m]
    refine sum_le_sum fun k _ => ?_
    rcases bA j k with a|a <;> rcases bA i k with d|d <;>
      first | exact (tf i j k e d a).elim | simp [a,d,n k]
  have f := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (bound j) (n j)
  have eq : (∑ j,p j*A i j)=T A p i := sum_congr rfl fun j _ => mul_comm _ _
  simp only [mul_add,←mul_assoc,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,←sum_mul,m,eq] at f
  change B A p p ≤ _ at f
  have h : B A p p ≤ 1/2 := by nlinarith [sq_nonneg (T A p i-1/2)]
  refine ⟨h,?_⟩
  by_cases l : B A p p ≤ 8/25
  · obtain ⟨a,K,y⟩ := coefficients _ _ _ (.inl ⟨r.le,l,rfl,rfl⟩)
    exact ⟨_,_,a,K,y,by norm_num,by norm_num,by linarith,fun j => (unitD bA n m j).2⟩
  by_cases t : B A p p ≤ 21/50
  · obtain ⟨a,K,y⟩ := coefficients _ _ _ (.inr (.inl ⟨le_of_not_ge l,t,rfl,rfl⟩))
    refine ⟨_,_,a,K,y,by norm_num,by norm_num,by linarith,fun j => (u j (mem_univ _)).trans ?_⟩
    by_contra! w
    nlinarith
  obtain ⟨a,K,y⟩ := coefficients _ _ _ (.inr (.inr ⟨le_of_not_ge t,h,rfl,rfl⟩))
  refine ⟨_,_,a,K,y,by norm_num,by norm_num,by linarith,fun j => (u j (mem_univ _)).trans ?_⟩
  by_contra! w
  nlinarith

end AuditXII
