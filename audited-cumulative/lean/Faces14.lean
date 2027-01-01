import Rows14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem variance95 (X w y : V → ℝ) (m f a : ℝ)
    (mean : (∑ i,X i*w i)=mass X*f)
    (add : (∑ i,X i*(w i+y i))=mass X*a) :
    (∑ i,X i*w i*(w i+y i-a))=
    (∑ i,X i*(w i-f)^2)+f*(mass X*m-∑ i,X i*y i)-
    ∑ i,X i*w i*(m-y i) := by
  have z (i) : X i*w i*(w i+y i-a) = X i*(w i-f)^2+f*(X i*m-X i*y i)-
      X i*w i*(m-y i)+(f-a+m)*(X i*w i-X i*f)+f*(X i*(w i+y i)-X i*a) := by ring
  simp only [z,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
  unfold mass at mean add ⊢
  rw [mean,add]
  ring

theorem split95 (X w y : V → ℝ) (m f a : ℝ) (nx : ∀ i,0≤X i)
    (le : ∀ i,y i≤m) (mean : (∑ i,X i*w i)=mass X*f)
    (add : (∑ i,X i*(w i+y i))=mass X*a) :
    (∑ i,X i*|w i-f|)≤(∑ i,X i*|w i+y i-a|)+2*(mass X*m-∑ i,X i*y i) := by
  have n : 0≤mass X*m-∑ i,X i*y i := by
    unfold mass
    rw [sum_mul]
    exact sub_nonneg.mpr (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (nx i))
  have h : mass X*(m+f-a)=mass X*m-∑ i,X i*y i := by
    simp only [mul_add,sum_add_distrib] at add
    linarith
  have b (i) : X i*|w i-f|≤X i*|w i+y i-a|+X i*(m-y i)+X i*|m+f-a| := by
    rw [←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (nx i)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (w i+y i-a),le_abs_self (m+f-a),le i],
      by linarith [le_abs_self (w i+y i-a),neg_le_abs (m+f-a)]⟩
  have t := sum_le_sum (s:=univ) fun i _ => b i
  have g : mass X*|m+f-a|=mass X*m-∑ i,X i*y i := by
    rw [←abs_of_nonneg (show 0≤mass X from sum_nonneg fun i _ => nx i),←abs_mul,
      abs_of_nonneg (show 0≤mass X from sum_nonneg fun i _ => nx i),h,abs_of_nonneg n]
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul] at t
  unfold mass at g ⊢
  linarith only [t,g]

theorem faces96 (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    {X U D : V → ℝ} (C : V → ℝ) (a : ℝ)
    (u : ∀ i,0≤U i ∧ U i≤X i) (d : ∀ i,0≤D i ∧ D i≤X i)
    (quota : mass U=mass D) :
    Q A (C+U)-Q A (C+D)≤(∑ i,X i*|T A C i-a|)+Q A X := by
  have h : B A U C-B A D C-(mass U-mass D)*a≤∑ i,X i*|T A C i-a| := by
    simp only [B,mass,←sum_sub_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    have b : |U i-D i|≤X i := by apply abs_le.mpr;constructor <;>linarith [u i,d i]
    have t := mul_le_mul_of_nonneg_right b (abs_nonneg (T A C i-a))
    rw [←abs_mul] at t
    linarith only [(le_abs_self _).trans t]
  rw [quota] at h
  rw [qadd s,qadd s,symmetry s C U,symmetry s C D]
  have e : Q A U≤Q A X := div_le_div_of_nonneg_right (bilBound ab u u) (by norm_num)
  linarith only [h,e,qn ab (fun i => (d i).1)]

end AuditXIV
