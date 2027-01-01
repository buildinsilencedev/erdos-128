import LiftX
import DiscrepancyX
import CompleteX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J h : V → ℝ}

theorem full70 (s : ∀ i j,A i j=A j i) (p : ∀ i,0<W i) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (pm : ∀ i,J i=1 ∨ J i= -1)
    (b : box W h) (hn : h≠0) :
    let f := fun i => J i*h i/W i
    ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (y : I → V → ℝ),
      (∀ i,0≤a i) ∧ 0<(∑ i,a i) ∧ (∑ i,a i)≤2 ∧ (∀ i j,0≤y i j ∧ y i j≤W j) ∧
      (∑ i,a i*debt (y i))=slope W J h ∧
      ∀ l,(∑ i,a i*raw A l (B A x x) (y i))=
        H A (diag A W x J l) h+discrepancy A W J f := by
  let f := fun i => J i*h i/W i
  have z (i) : |f i|≤1 := by
    unfold f
    rw [abs_div,abs_mul,abs_of_pos (p i),show |J i|=1 by rcases pm i with g|g <;>norm_num [g]]
    exact (div_le_iff₀ (p i)).mpr (by linarith [b.2 i])
  obtain ⟨I,inst,a,L,n,u,bit,e,g⟩ := layers f z
  let y := fun k => mix (1/2) (-1) x (J*(W*L k))
  refine ⟨I,inst,a,y,n,?_,u,?_,?_,?_⟩
  · by_contra! q
    apply hn
    funext i
    have d : (∑ k,a k*L k i)≤∑ k,a k := sum_le_sum fun k _ =>
      mul_le_of_le_one_right (n k) (by rcases bit k i with r|r <;> simp [r])
    rw [e] at d
    have h0 : f i=0 := by nlinarith [d.trans q]
    unfold f at h0
    have t := (div_eq_zero_iff.mp h0).resolve_right (p i).ne'
    exact (mul_eq_zero.mp t).resolve_left (by rcases pm i with r|r <;>norm_num [r])
  · intro i j
    simp only [y,mix,Pi.mul_apply,sat j]
    rcases pm j with r|r <;>rcases bit i j with k|k <;>rw [r,k] <;>constructor <;>linarith [p j]
  · have eq (k) : debt (y k)=∑ i,zMass W J (L k) i := by
      unfold y
      rw [(rawX s x J (W*L k) 0 v.1).1]
      exact sum_congr rfl fun _ _ => by simp [zMass,mul_assoc]
    simp only [eq]
    exact (level70 A W J J f a L e g).1.trans (field70 A W x J h 0 p pm).1
  intro l
  let P := fun i => J i*(l-T A x i)
  have eq (k) : raw A l (B A x x) (y k)=(∑ i,P i*W i*L k i)+B A (zMass W J (L k)) (zMass W J (L k)) := by
    unfold y
    rw [(rawX s x J (W*L k) l v.1).2,show J*(W*L k)=zMass W J (L k) by funext i;simp [zMass,mul_assoc]]
    simp [P,mul_assoc]
  simp only [eq]
  rw [(level70 A W J P f a L e g).2]
  exact congrArg (fun t => t+discrepancy A W J f) (field70 A W x J h l p pm).2

theorem nontrivial67 (A : V → V → ℝ) (W x J h : V → ℝ)
    (u : ∀ l,value A W x J l h≤ -(1/(2*10^15))) : h≠0 := by
  intro e
  have k := u 0
  rw [e] at k
  norm_num [value,H,B,norm] at k

end AuditXII
