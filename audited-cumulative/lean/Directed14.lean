import Exterior14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem directed110 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    {S : V → ℝ} (v : ok W S) (best : ∀ y,ok W y → Q A S≤Q A y)
    (I D J r : V → ℝ) (sub : ∀ i,I i≤S i) (d : ∀ i,0≤D i ∧ D i≤I i)
    (ind : Q A I=0) (j : ∀ i,0≤J i ∧ J i≤W i-S i) (m : mass D=mass J)
    (mr : mass r=0) (b : ∀ i,|r i|≤min ((S-D+J) i) (W i-(S-D+J) i)) :
    ok W (S-D+J) ∧
    B A D S+(|B A r (S-D+J)|-Q A r)≤B A (S-I) J+B A (I-D) J+Q A J ∧
    B A (I-D) J≤mass J*(mass I-mass J) := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have z : Q A D=0 := le_antisymm
    ((div_le_div_of_nonneg_right (bilBound ab d d) (by norm_num : (0:ℝ)≤2)).trans_eq ind)
    (qn ab (fun i => (d i).1))
  have y : ok W (S-D+J) := by
    refine ⟨fun i => ?_,?_⟩
    · simp only [Pi.add_apply,Pi.sub_apply]
      constructor <;>linarith [d i,j i,sub i]
    have a := v.2
    simp only [mass,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib] at a m ⊢
    linarith
  have h := move86 s _ _ _ 1 best y mr (by norm_num) (by simpa using b)
  rw [qadd s,diffQ s,z,symmetry s S D] at h
  have e : B A (S-D) J=B A (S-I) J+B A (I-D) J := by
    simp only [B,Pi.sub_apply,sub_mul,sum_sub_distrib];ring
  refine ⟨y,by linarith only [e,h],?_⟩
  calc
    _ ≤ ∑ i,(I-D) i*mass J := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (degreeCap bi (fun k => (j k).1) i) (sub_nonneg.mpr (d i).2)
    _ = _ := by rw [←sum_mul,←m];simp only [mass,Pi.sub_apply,sum_sub_distrib];ring

theorem reopen107 (s : ∀ i j,A i j=A j i) (H I π r : V → ℝ) (p : ℝ)
    (ind : Q A I=0) :
    let y := step (H-I) π p
    min (Q A (step y r 1)) (Q A (step y r (-1)))=
      Q A H-B A I H+p*B A π (H-I)+p^2*Q A π-(|B A r y|-Q A r) := by
  intro y
  rw [stepQ s y r 1,stepQ s y r (-1)]
  have e : Q A y=Q A H-B A I H+p*B A π (H-I)+p^2*Q A π := by
    unfold y
    rw [stepQ s,diffQ s,ind,symmetry s H I];ring
  rcases le_total 0 (B A r y) with h|h
  · rw [abs_of_nonneg h,min_eq_right (by linarith)];linarith
  rw [abs_of_nonpos h,min_eq_left (by linarith)];linarith

theorem partial111 (s : ∀ i j,A i j=A j i)
    {S : V → ℝ} (v : ok W S) (best : ∀ y,ok W y → Q A S≤Q A y)
    (I π r : V → ℝ) (k : ℝ) (kp : 0<k) (ki : k≤mass I)
    (sub : ∀ i,0≤I i ∧ I i≤S i) (ind : Q A I=0)
    (m : mass π=1) (cap : ∀ i,0≤π i ∧ k*π i≤W i-S i)
    (mr : mass r=0) :
    let y := step (step S I (-(k/mass I))) π k
    (∀ i,|r i|≤min (y i) (W i-y i)) →
    ok W y ∧ B A I S/mass I+(|B A r y|-Q A r)/k+
      k/mass I*B A π I≤B A π S+k*Q A π := by
  intro y b
  have ip := kp.trans_le ki
  have yv : ok W y := by
    refine ⟨fun i => ?_,?_⟩
    · unfold y step
      constructor <;>linarith [sub i,cap i,mul_nonneg kp.le (cap i).1,
        mul_nonneg (div_nonneg kp.le ip.le) (sub i).1,
        mul_le_of_le_one_left (sub i).1 ((div_le_iff₀ ip).mpr (by linarith : k≤1*mass I))]
    unfold y
    rw [stepMass,stepMass,v.2,m,neg_mul,div_mul_cancel₀ _ ip.ne'];ring
  have h := move86 s _ _ _ 1 best yv mr (by norm_num) (by simpa using b)
  have e : Q A y=Q A S-k/mass I*B A I S+k*(B A π S-k/mass I*B A π I)+k^2*Q A π := by
    unfold y
    rw [stepQ s,stepQ s,stepB,ind];ring
  refine ⟨yv,?_⟩
  apply le_of_mul_le_mul_right _ kp
  rw [add_mul,add_mul,div_mul_cancel₀ _ kp.ne']
  linarith only [h,e,show B A I S/mass I*k=k/mass I*B A I S by ring]

theorem ball110 (g n q y : ℝ) (np : 0<n) (yp : 0<y) (cheap : q<g)
    (h : ∀ k : ℝ,0<k → k≤n → k≤y → k*g≤k*(n-k)+k*q) :
    y≤n-g+q := by
  have e : min n y≤n-g+q := by
    have p := lt_min np yp
    apply le_of_mul_le_mul_left _ p
    linarith only [h _ p (min_le_left _ _) (min_le_right _ _)]
  rcases le_total n y with a|a
  · rw [min_eq_left a] at e;linarith
  rwa [min_eq_right a] at e

theorem ballMantel (g n q y : ℝ) (np : 0<n) (yp : 0<y) (cheap : q<g-n/4)
    (h : ∀ k : ℝ,0<k → k≤n → k≤y → k*g≤k*(n-k)+k*q+k^2/4) :
    y≤4*(n-g+q)/3 := by
  have e : min n y≤4*(n-g+q)/3 := by
    have p := lt_min np yp
    apply le_of_mul_le_mul_left _ p
    linarith only [h _ p (min_le_left _ _) (min_le_right _ _)]
  rcases le_total n y with a|a
  · rw [min_eq_left a] at e;linarith
  rwa [min_eq_right a] at e

end AuditXIV
