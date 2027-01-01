import TwinsX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

theorem ends (tw : twins A W J) (s : ∀ i j,A i j=A j i)
    (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : ∀ i,0<W i) (m : ∑ i,W i=1) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (sign : ∀ i,J i=1 ∨ J i= -1)
    (cost : 4/25 ≤ B A x x) :
    (∃ h,box W h ∧ 0≤slope W J h ∧ value A W x J 0 h ≤ -(2/10^15)) ∧
    (∃ h,box W h ∧ slope W J h≤0 ∧ value A W x J 1 h ≤ -(2/10^15)) := by
  have ub : B A W W ≤ 1/2 := by
    rcases le_or_gt (B A W W) c with e|e
    · exact e.trans (by norm_num [c])
    exact (rowsX bi tf (fun i => (p i).le) m e).1
  let y := fun i => 2*W i-x i
  have n (i) : 0≤y i := sub_nonneg.mpr (v.2 i).2
  have nn : 0≤B A y y := sum_nonneg fun i _ => mul_nonneg (n i) (sum_nonneg fun j _ =>
    mul_nonneg (by rcases bi i j with e|e <;>simp [e]) (n j))
  have eq := plus s y x
  have bx : B A (y+x) (y+x)=4*B A W W := by
    have e (i) : (y+x) i=2*W i := by simp [y]
    unfold B T
    simp only [e,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have yx : B A y x ≤ 23/25 := by linarith
  constructor
  · obtain ⟨h,z,a,g⟩ := anti tw s p x 0 (fun j _ => j=1)
    refine ⟨h,z,?_,?_⟩
    · rw [a]
      exact sum_nonneg fun i _ => by split <;> simp_all only [one_mul,le_refl,le_of_lt (p i)]
    have e (i) : (if J i=1 then W i*(J i*(0-T A x i)+δ/4) else 0)=
        -(1/2)*(x i*T A x i)+δ/8*x i := by
      rw [sat i];rcases sign i with u|u <;> rw [u] <;> norm_num; ring
    simp only [e,sum_add_distrib,←mul_sum,v.1] at g
    unfold B at cost
    unfold δ at g
    linarith
  obtain ⟨h,z,a,g⟩ := anti tw s p x 1 (fun j _ => j= -1)
  refine ⟨h,z,?_,?_⟩
  · rw [a]
    exact sum_nonpos fun i _ => by split <;> simp_all only [neg_one_mul,le_refl,neg_nonpos,le_of_lt (p i)]
  have e (i) : (if J i= -1 then W i*(J i*(1-T A x i)+δ/4) else 0)=
      (1/2)*(y i*T A x i)+(δ/8-1/2)*y i := by
    unfold y
    rw [sat i];rcases sign i with u|u <;> rw [u] <;> norm_num <;> ring
  have ym : ∑ i,y i=1 := by simp [y,sum_sub_distrib,←mul_sum,m,v.1];norm_num
  simp only [e,sum_add_distrib,←mul_sum,ym] at g
  unfold B at yx
  unfold δ at g
  linarith

theorem bisect (F : ℝ → (V → ℝ) → ℝ) (D : (V → ℝ) → ℝ)
    (step : ∀ l : ℝ,0≤l → l≤1 → ∃ h,box W h ∧ F l h≤ -(2/10^15))
    (left : ∃ h,box W h ∧ 0≤D h ∧ F 0 h≤ -(2/10^15))
    (right : ∃ h,box W h ∧ D h≤0 ∧ F 1 h≤ -(2/10^15)) (n : ℕ) :
    ∃ l r : ℝ,0≤l ∧ l≤r ∧ r≤1 ∧ r-l=1/2^n ∧
      (∃ h,box W h ∧ 0≤D h ∧ F l h≤ -(2/10^15)) ∧ (∃ h,box W h ∧ D h≤0 ∧ F r h≤ -(2/10^15)) := by
  induction n with
  | zero => exact ⟨0,1,by norm_num,by norm_num,by norm_num,by norm_num,left,right⟩
  | succ n ih =>
    obtain ⟨l,r,a,b,c,e,u,v⟩ := ih
    obtain ⟨h,z,k⟩ := step ((l+r)/2) (by linarith) (by linarith)
    have f : 1/(2:ℝ)^(n+1)=(r-l)/2 := by rw [e,pow_succ,div_div]
    rcases le_total 0 (D h) with g|g
    · exact ⟨_,r,by linarith,by linarith,c,by linarith,⟨h,z,g,k⟩,v⟩
    exact ⟨l,_,a,by linarith,by linarith,by linarith,u,⟨h,z,g,k⟩⟩

end AuditXII
