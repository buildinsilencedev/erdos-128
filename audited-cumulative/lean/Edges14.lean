import Face13
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def weight (x d : V → ℝ) := fun i => x i*d i

theorem edgeDeg (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {Z : V → ℝ} (nz : ∀ i,0≤Z i) {i j : V} (e : A i j=1) :
    T A Z i+T A Z j≤mass Z := by
  unfold T
  rw [←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rcases bi i k with h|h <;>rcases bi j k with g|g <;>
    first | exact (tf i j k e h g).elim | simp [h,g,nz k]

theorem charge (s : ∀ i j,A i j=A j i)
    {X Y d f : V → ℝ} (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (b : ℝ) (h : ∀ i j,A i j=1 → d i+f j≤b) :
    B A (weight X d) Y+B A (weight Y f) X≤b*B A X Y := by
  rw [symmetry s (weight Y f)]
  simp only [B,T,weight,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases bi i j with e|e
  · simp [e]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (h i j e) (mul_nonneg (nx i) (ny j))]

theorem weightedMantel (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {X : V → ℝ} (nx : ∀ i,0≤X i) : Q A X≤mass X^2/4 := by
  have e := charge (d:=T A X) (f:=T A X) s nx nx bi (mass X) (fun _ _ => edgeDeg bi tf nx)
  have d : B A X X*mass X≤B A (weight X (T A X)) X+mass X^2/4*mass X := by
    unfold B weight
    rw [sum_mul,show mass X^2/4*mass X=∑ i,mass X^2/4*X i by rw [←mul_sum];rfl,
      ←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (nx i) (sq_nonneg (T A X i-mass X/2))]
  by_cases p : 0<mass X
  · apply le_of_mul_le_mul_right _ p
    unfold Q
    linarith
  have z : X=0 := by
    have h : mass X=0 := le_antisymm (le_of_not_gt p) (sum_nonneg fun i _ => nx i)
    exact funext fun i => (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => nx i)).mp h i (mem_univ _)
  simp [z,Q,B,mass]

theorem missing97 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {Z Y : V → ℝ} (nz : ∀ i,0≤Z i) (ny : ∀ i,0≤Y i) :
    mass Z*Q A Y≤mass Y*(∑ i,Z i*(mass Y-T A Y i)) := by
  have h := charge (d:=T A Z) (f:=T A Z) s ny ny bi (mass Z) (fun _ _ => edgeDeg bi tf nz)
  have f : (∑ i,Z i*(mass Y-T A Y i))=∑ i,Y i*(mass Z-T A Z i) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change mass Z*mass Y-B A Z Y=mass Y*mass Z-B A Y Z
    rw [symmetry s];ring
  have b : mass Z*B A Y Y-B A (weight Y (T A Z)) Y≤mass Y*(∑ i,Y i*(mass Z-T A Z i)) := by
    simp only [B,weight,mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have bound (X : V → ℝ) (n : ∀ j,0≤X j) : T A X i≤mass X := by
      refine sum_le_sum fun j _ => ?_
      rcases bi i j with e|e <;>simp [e,n j]
    linarith only [mul_nonneg (mul_nonneg (ny i) (sub_nonneg.mpr (bound Z nz)))
      (sub_nonneg.mpr (bound Y ny))]
  rw [f]
  unfold Q
  linarith only [h,b]

end AuditXIV
