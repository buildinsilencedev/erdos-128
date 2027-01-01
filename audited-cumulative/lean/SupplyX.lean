import Mathlib.Data.Fintype.BigOperators
import AssembleX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]
variable {A : V → V → ℝ} {p : V → ℝ}
variable (s : ∀ i j,A i j=A j i) (bA : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)

set_option maxHeartbeats 1500000

include s bA tf n m in
theorem boxCorr (u : B A p p ≤ 1/2) {L : ℝ} (lp : 0<L) (lu : L≤1/2) (i : V) :
    |corr A p L i| ≤ 2 := by
  let d := T A p
  let v := center p d
  have nn (j k) : 0 ≤ A j k := by rcases bA j k with e|e <;> simp [e]
  have rn : 0 ≤ B A p p := sum_nonneg fun j _ => mul_nonneg (n j) (unitD bA n m j).1
  have vb (j) : |v j| ≤ 1 := by
    change |T A p j-B A p p| ≤ 1
    have a := unitD bA n m j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h (j) : |action A p v j| ≤ 1/2 := by
    have a := rowBound s bA tf p n j
    have f : action A p v j=action A p (T A p) j-B A p p*T A p j := by
      unfold action T
      rw [mul_sum,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      change A j k*(p k*(T A p k-B A p p))=A j k*(p k*T A p k)-B A p p*(A j k*p k)
      ring
    rw [f]
    have h0 : 0 ≤ action A p (T A p) j := sum_nonneg fun k _ =>
      mul_nonneg (nn j k) (mul_nonneg (n k) (unitD bA n m k).1)
    have hj := unitD bA n m j
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have z : |∑ j,p j*action A p v j| ≤ 1/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have g := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (n j)
    simpa [abs_mul,abs_of_nonneg (n _),←sum_mul,m] using g
  have a := mul_le_mul lu (vb i) (abs_nonneg _) (by norm_num)
  rw [←abs_of_pos lp,←abs_mul] at a
  change |L*v i-(action A p v i-∑ j,p j*action A p v j)|≤2
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp (h i)).2,(abs_le.mp z).1],
    by linarith [(abs_le.mp a).2,(abs_le.mp (h i)).1,(abs_le.mp z).2]⟩

theorem normP (pos : ∀ i,0<p i) (v : V → ℝ) : norm p (p*v)=innerP p v v := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  have := pos i
  field_simp

include s bA tf m in
theorem haveSupply (pos : ∀ i,0<p i) (r : c < B A p p) :
    B A p p ≤ 1/2 ∧ supply A p := by
  have n' := fun i => (pos i).le
  obtain ⟨u,L,K,lp,lu,kp,ku,pp,h⟩ := full48 s bA tf n' m r
  let a : Option (V × V) → ℝ := fun o => o.elim K fun ij => wt A p ij.1 ij.2/2
  let y : Option (V × V) → V → ℝ := fun o => o.elim (corr A p L) fun ij => diff A p ij.1 ij.2
  have agg (F : (V → ℝ) → ℝ) : (∑ i,a i*F (y i)) =
      K*F (corr A p L)+edge (wt A p) (fun i j => F (diff A p i j)) := by
    simp only [Fintype.sum_option,Fintype.sum_prod_type,a,y,Option.elim,edge,div_mul_eq_mul_div,
      ←sum_div]
  refine ⟨u,Option (V × V),inferInstance,a,fun i => p*y i,?_,?_,?_,?_,?_⟩
  · rintro (_|⟨i,j⟩)
    · exact kp.le
    exact div_nonneg (mul_nonneg (n' i) (mul_nonneg
      (by rcases bA i j with f|f <;> simp [f]) (n' j))) (by norm_num)
  · have e := agg (fun _ => 1)
    simp only [mul_one,edge,rowW] at e
    rw [e]
    unfold B at u
    linarith
  · intro o
    have z : (∑ j,p j*y o j)=0 ∧ ∀ j,|y o j|≤2 := by
      cases o with
      | none => exact ⟨correctionCenter _ _ _ m (centered p (T A p) m) L,boxCorr s bA tf n' m u lp lu⟩
      | some ij =>
        obtain ⟨i,j⟩ := ij
        refine ⟨edgeCenter A p m i j,fun k => ?_⟩
        change |diff A p i j k|≤2
        unfold diff
        have di := unitD bA n' m i
        have dj := unitD bA n' m j
        rcases bA i k with f|f <;> rcases bA j k with g|g <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨z.1,fun j => ?_⟩
    change |(p*y o) j| ≤ _
    rw [Pi.mul_apply,abs_mul,abs_of_pos (pos j),mul_comm]
    exact mul_le_mul_of_nonneg_right (z.2 j) (n' j)
  · simp only [normP pos]
    rw [agg (fun v => innerP p v v),(sumsX s bA tf m).1]
    refine (normsX s bA n' m u).trans (le_add_of_nonneg_left (mul_nonneg kp.le ?_))
    exact sum_nonneg fun i _ => by rw [mul_assoc]; exact mul_nonneg (n' i) (mul_self_nonneg _)
  simp only [normP pos]
  change 0 ≤ ∑ i,a i*num A p (y i)
  rw [agg (num A p),add_comm]
  refine le_trans ?_ h
  exact add_nonneg (add_nonneg pp (mul_nonneg (by norm_num [c]) (sum_nonneg fun i _ =>
    mul_nonneg (n' i) (mul_nonneg (unitD bA n' m i).1 (sq_nonneg _))))) (mul_nonneg
      (by norm_num) (sum_nonneg fun i _ => mul_nonneg (n' i) (sq_nonneg _)))

include s bA tf m in
theorem full49 (pos : ∀ i,0<p i) (r : c < B A p p) :
    ∃ y : V → ℝ,(∑ j,y j)=0 ∧ 0 < norm p y ∧ (B A p p-c)*norm p y ≤ -B A y y :=
  list49 r (haveSupply s bA tf m pos r).2

include s bA tf m in
theorem full54 {x : V → ℝ} {l : ℝ} (pos : ∀ i,0<p i) (v : legal p x)
    (q : price A p x l) (cost : 4/25 ≤ B A x x) : goal A p (gap A p x l) :=
  stationary s bA pos m v q cost fun _ pn pm h =>
    haveSupply s bA tf pm pn (lt_trans (by norm_num [c,b]) h)

end AuditXII
