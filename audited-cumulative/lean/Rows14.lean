import Exterior14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem incidence99 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {X C : V → ℝ} (nx : ∀ i,0≤X i) (nc : ∀ i,0≤C i)
    (f F : ℝ) (z : V) :
    T A X z*f+T A C z*F≤B A X C+
      (∑ i,X i*|T A C i-f|)+(∑ i,C i*|T A X i-F|) := by
  have h (i j) (e : A i j=1) : A z i+A z j≤1 := by
    rcases bi z i with a|a <;>rcases bi z j with b|b <;>
      first | exact (tf z i j a b e).elim | norm_num [a,b]
  have a := charge s nx nc bi 1 h
  have b (Y Z : V → ℝ) (n : ∀ i,0≤Y i) (p : ℝ) :
      T A Y z*p≤B A (weight Y (A z)) Z+(∑ i,Y i*|T A Z i-p|) := by
    unfold B weight
    rw [←sum_add_distrib,show T A Y z=∑ i,A z i*Y i by rfl,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rcases bi z i with e|e
    · simpa [e] using mul_nonneg (n i) (abs_nonneg (T A Z i-p))
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (T A Z i-p)) (n i)]
  linarith only [a,b X C nx f,b C X nc F]

theorem product99 (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {X Y : V → ℝ} (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i) (z : V) :
    T A X z*T A Y z≤mass X*mass Y-B A X Y := by
  unfold T mass B
  rw [sum_mul,sum_mul]
  simp only [T,mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases bi z i with e|e <;>rcases bi z j with f|f <;>rcases bi i j with g|g <;>
    first | exact (tf z i j e f g).elim | simp [e,f,g,mul_nonneg (nx i) (ny j)]

theorem average101 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    {C X R : V → ℝ} (nc : ∀ i,0≤C i) (nr : ∀ i,0≤R i) (mr : mass R≤1)
    (u F E : ℝ) (d : V → ℝ) (g : V → V → ℝ)
    (credit : ∀ i z,A i z=1 → g i z≤max (u-T A X i) 0)
    (test : ∀ i,(∑ z,R z*max (d z-g i z) 0)≤E) :
    (∑ z,R z*T A C z*max (d z) 0)≤mass C*E+mass C*max (u-F) 0+
      ∑ i,C i*|T A X i-F| := by
  have a (i) : (∑ z,R z*A i z*max (d z) 0)≤E+max (u-F) 0+|T A X i-F| := by
    let r := max (u-T A X i) 0
    have b : (∑ z,R z*A i z*max (d z) 0)≤(∑ z,R z*max (d z-g i z) 0)+mass R*r := by
      unfold mass
      rw [sum_mul,←sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [mul_assoc,←mul_add]
      apply mul_le_mul_of_nonneg_left _ (nr z)
      have h := le_max_right (d z-g i z) 0
      have n : 0≤r := le_max_right _ _
      rcases bi i z with e|e
      · rw [e,zero_mul];linarith
      rw [e,one_mul]
      exact max_le (by linarith [show g i z≤r from credit i z e,le_max_left (d z-g i z) 0])
        (add_nonneg h n)
    have k : r≤max (u-F) 0+|T A X i-F| := max_le
      (by linarith [le_max_left (u-F) 0,neg_le_abs (T A X i-F)])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith only [test i,b,k,mul_le_of_le_one_left (show 0≤r from le_max_right _ _) mr]
  simp only [T,mass,mul_sum,sum_mul,←sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (a i) (nc i)
  simp only [T,mul_add,mul_sum] at h
  apply le_trans _ h
  exact le_of_eq (sum_congr rfl fun z _ => by rw [s z i];ring)

theorem missingCore97 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    {X C Y : V → ℝ} (nx : ∀ i,0≤X i) (nc : ∀ i,0≤C i) (ny : ∀ i,0≤Y i) :
    (∑ i,X i*T A C i*(mass Y-T A Y i))≤
    (∑ z,Y z*Q A ((C+X)-A z*(C+X)))+mass X*B A C Y := by
  have ab (i j) : 0≤A i j := by rcases bi i j with e|e <;>simp [e]
  have h (z) : B A (X-A z*X) C≤Q A ((C+X)-A z*(C+X))+mass X*T A C z := by
    let D := X-A z*X
    let E := C-A z*C
    have d (i) : 0≤D i ∧ D i≤X i := by rcases bi z i with e|e <;>simp [D,e,nx i]
    have e (i) : 0≤E i := by rcases bi z i with f|f <;>simp [E,f,nc i]
    have t : (C+X)-A z*(C+X)=D+E := by funext i;simp [D,E];ring
    have l : B A D (A z*C)≤mass X*T A C z := by
      unfold mass
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      have n (j) : 0≤(A z*C) j := mul_nonneg (ab z j) (nc j)
      exact mul_le_mul (d i).2 (degreeCap bi n i) (Tn ab n i) (nx i)
    rw [t,qadd s]
    have k := badd A D E (A z*C)
    rw [show E+A z*C=C by exact sub_add_cancel _ _] at k
    change B A D C≤_
    linarith only [l,k,qn ab (fun i => (d i).1),qn ab e]
  rw [symmetry s C Y]
  have e : (∑ i,X i*T A C i*(mass Y-T A Y i))=∑ z,Y z*B A (X-A z*X) C := by
    simp only [B,mass,Pi.sub_apply,Pi.mul_apply,mul_sum,mul_sub,show ∀ i,T A Y i=∑ z,A i z*Y z from fun i => rfl,←sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
    rw [s i z]
    ring
  rw [e]
  rw [show B A Y C=∑ z,Y z*T A C z by rfl]
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (h z) (ny z)]

end AuditXIV
