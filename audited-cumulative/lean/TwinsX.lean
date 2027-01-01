import ResidualX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

def twins (A : V → V → ℝ) (W J : V → ℝ) :=
  ∃ (σ : Equiv.Perm V) (ε : V → ℝ), (∀ i,ε i=1 ∨ ε i= -1) ∧
    (∀ i,ε (σ i)= -ε i) ∧ (∀ i,W (σ i)=W i) ∧ (∀ i,J (σ i)=J i) ∧
    ∀ i j,A i (σ j)=A i j

theorem anti (tw : twins A W J) (s : ∀ i j,A i j=A j i) (p : ∀ i,0<W i)
    (x : V → ℝ) (l : ℝ) (F : ℝ → ℝ → Prop) :
    ∃ h,box W h ∧ slope W J h=(∑ i,if F (J i) (T A x i) then J i*W i else 0) ∧
      value A W x J l h=(∑ i,if F (J i) (T A x i) then W i*(J i*(l-T A x i)+δ/4) else 0) := by
  obtain ⟨σ,ε,pm,neg,w,j,a⟩ := tw
  let h := fun i => if F (J i) (T A x i) then ε i*W i else 0
  have t (i) : T A x (σ i)=T A x i := sum_congr rfl fun k _ => by rw [s,a,s k i]
  have e (i) : h (σ i)= -h i := by unfold h; rw [j,t,neg,w];split <;> ring
  have cancel (f : V → ℝ) (g : ∀ i,f (σ i)= -f i) : ∑ i,f i=0 := by
    have b := Equiv.sum_comp σ f
    simp only [g,sum_neg_distrib] at b
    linarith
  have q : B A h h=0 := by
    apply sum_eq_zero
    intro i _
    have z : T A h i=0 := cancel (fun k => A i k*h k) fun k => by rw [a,e]; ring
    rw [z,mul_zero]
  refine ⟨h,⟨cancel h e,fun i => ?_⟩,?_,?_⟩
  · unfold h
    split
    · rcases pm i with u|u <;> simp [u,abs_of_pos (p i)]
    simpa using (p i).le
  · refine sum_congr rfl fun i _ => ?_
    have := p i
    unfold h
    split <;> rcases pm i with u|u <;> simp [u] <;> field_simp
  unfold value H norm
  rw [q,zero_add,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := p i
  unfold h diag
  split <;> rcases pm i with u|u <;> simp [u] <;> field_simp

theorem atPrice (tw : twins A W J) (s : ∀ i j,A i j=A j i)
    (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : ∀ i,0<W i) (m : ∑ i,W i=1) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (sign : ∀ i,J i=1 ∨ J i= -1)
    (cost : 4/25 ≤ B A x x) (l : ℝ) (lb : 0≤l) (ub : l≤1) :
    ∃ h,box W h ∧ value A W x J l h ≤ -(2/10^15) := by
  rcases le_or_gt (∑ i,W i*excess (J i*(l-T A x i))) (1/10^9) with e|e
  · obtain ⟨h,z,b,g⟩ := smallX s bi tf p m v sat sign cost lb ub e
    exact ⟨h,⟨z,b⟩,g⟩
  obtain ⟨h,z,_,g⟩ := anti tw s p x l (fun j t => j*(l-t)+δ/4<0)
  have f (i) : (if J i*(l-T A x i)+δ/4<0 then W i*(J i*(l-T A x i)+δ/4) else 0)=
      -(W i*excess (J i*(l-T A x i))) := by
    unfold excess
    split
    · rw [max_eq_right (by linarith)];ring
    rw [max_eq_left (by linarith)];ring
  simp only [f,sum_neg_distrib] at g
  exact ⟨h,z,by linarith⟩

end AuditXII
