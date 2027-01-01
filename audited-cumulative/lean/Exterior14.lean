import Edges14
import Joint13
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem bilBound (ab : ∀ i j,0≤A i j)
    {D E X Y : V → ℝ} (d : ∀ i,0≤D i ∧ D i≤X i) (e : ∀ i,0≤E i ∧ E i≤Y i) :
    B A D E≤B A X Y := by
  refine sum_le_sum fun i _ => mul_le_mul (d i).2 ?_ (Tn ab (fun j => (e j).1) i)
    ((d i).1.trans (d i).2)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e j).2 (ab i j)

theorem degreeCap (bi : ∀ i j,A i j=0 ∨ A i j=1)
    {Z : V → ℝ} (n : ∀ i,0≤Z i) (i : V) : T A Z i≤mass Z := by
  refine sum_le_sum fun j _ => ?_
  rcases bi i j with h|h <;>simp [h,n j]

theorem exterior100 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (X U y R : V → ℝ) (β p θ ε : ℝ)
    (v : ok W y) (best : ∀ z,ok W z → β≤Q A z) (opt : Q A y-β≤ε)
    (nu : ∀ i,0≤U i ∧ U i≤X i) (uy : ∀ i,U i≤y i)
    (nr : ∀ i,0≤R i ∧ R i≤W i-y i)
    (tp : 0<θ) (tu : θ≤1) (avail : θ*mass R≤mass U) (up : 0<mass U)
    (deviation : (∑ i,X i*max (p-T A y i) 0)≤2*ε) (ex : Q A X≤ε) :
    (∑ i,R i*max (p-T A y i) 0)≤4*ε/θ+θ*mass R^2/2 := by
  let Z := fun i => if T A y i≤p then R i else 0
  have a (i) : 0≤Z i ∧ Z i≤R i := by unfold Z;split <;>simp [(nr i).1]
  have m : mass Z≤mass R := sum_le_sum fun i _ => (a i).2
  have n : 0≤mass Z := sum_nonneg fun i _ => (a i).1
  let D := fun i => θ*mass Z/mass U*U i
  have d (i) : 0≤D i ∧ D i≤U i := by
    refine ⟨mul_nonneg (by positivity) (nu i).1,mul_le_of_le_one_left (nu i).1 ?_⟩
    exact (div_le_iff₀ up).mpr (by linarith [mul_le_mul_of_nonneg_left m tp.le])
  have md : mass D=θ*mass Z := by
    unfold D mass
    rw [←mul_sum]
    exact div_mul_cancel₀ _ up.ne'
  have legal : ok W (step (y-D) Z θ) := by
    refine ⟨fun i => ?_,?_⟩
    · simp only [step,Pi.sub_apply]
      constructor <;>linarith [d i,uy i,nr i,a i,mul_nonneg tp.le (a i).1,
        mul_le_of_le_one_left (a i).1 tu]
    rw [stepMass,show mass (y-D)=mass y-mass D by simp [mass,sum_sub_distrib],md,v.2]
    ring
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have b (i) : 0≤D i ∧ D i≤X i := ⟨(d i).1,(d i).2.trans (nu i).2⟩
  have ed : Q A D≤ε := (div_le_div_of_nonneg_right (bilBound ab b b) (by norm_num : (0:ℝ)≤2)).trans ex
  have cr : p*mass D-B A D y≤2*ε := by
    apply le_trans _ deviation
    simp only [mass,B,mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm p,←mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (d i).1).trans
      (mul_le_mul_of_nonneg_right (b i).2 (le_max_right _ _))
  have ez : Q A Z≤mass R^2/2 := by
    have f : B A Z Z≤mass Z*mass Z := calc
      _ ≤ ∑ i,Z i*mass Z := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (degreeCap bi (fun j => (a j).1) i) (a i).1
      _ = _ := by rw [←sum_mul];rfl
    unfold Q
    nlinarith
  have h := best _ legal
  rw [stepQ s,diffQ s,symmetry s y D,
    show B A Z (y-D)=B A Z y-B A Z D by simp [B,T,mul_sub,sum_sub_distrib]] at h
  have t : (∑ i,R i*max (p-T A y i) 0)=p*mass Z-B A Z y := by
    simp only [mass,B,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [Z]
    split
    · rw [max_eq_left (by linarith : 0≤p-T A y i)];ring
    rw [max_eq_right (by linarith : p-T A y i≤0)];ring
  rw [t,←sub_le_iff_le_add,le_div_iff₀ tp]
  rw [md] at cr
  linarith only [cr,h,opt,ed,mul_le_mul_of_nonneg_left ez (sq_nonneg θ),
    mul_nonneg tp.le (bn ab (fun i => (a i).1) (fun i => (d i).1))]

end AuditXIV
