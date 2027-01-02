import Wall16
import Reserve16
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem directedAverage (J K f d : V → ℝ) (D : ℝ) (nj : ∀ i,0≤J i) (nk : ∀ i,0≤K i)
    (width : ∀ i j,0<K i → 0<J j → f i-f j+d i≤D) :
    mass J*((∑ i,K i*f i)+(∑ i,K i*d i))-mass K*(∑ j,J j*f j)≤mass J*mass K*D := by
  have h (i : V) : mass J*(K i*f i+K i*d i)-K i*(∑ j,J j*f j)≤mass J*K i*D := by
    unfold mass
    rw [sum_mul,mul_sum,←sum_sub_distrib,sum_mul,sum_mul]
    apply sum_le_sum
    intro j _
    rcases (nk i).eq_or_lt with e|e
    · simp [←e]
    rcases (nj j).eq_or_lt with u|u
    · simp [←u]
    linarith only [mul_le_mul_of_nonneg_left (width i j e u) (mul_pos e u).le]
  have v := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,←sum_mul,←sum_mul,←mul_sum] at v
  exact v

theorem widthT5 (s : ∀ i j,A i j=A j i) (a0 : ∀ i j,0≤A i j)
    (C P J K R D : V → ℝ) (u v c : ℝ) (nj : ∀ i,0≤J i) (nk : ∀ i,0≤K i)
    (bm : 0<mass (J+K))
    (add : Q A (C+P+R)≤Q A (C+P)+v*mass J)
    (remv : Q A (C+P+(J+K)-D)≤Q A (C+P+(J+K))-u*mass K)
    (width : ∀ i j,0<K i → 0<J j → T A (C+P) i-T A (C+P) j+T A (J+K) i≤c) :
    mass K/mass (J+K)*Q A (C+P+R)+mass J/mass (J+K)*Q A (C+P+(J+K)-D)+
      mass J*mass K/mass (J+K)*(u-v-c)≤Q A (C+P+J) := by
  have m := directedAverage J K (T A (C+P)) (T A (J+K)) c nj nk width
  change mass J*(B A K (C+P)+B A K (J+K))-mass K*B A J (C+P)≤_ at m
  rw [badd A K J K,symmetry s K J,show B A K K=2*Q A K by unfold Q;ring] at m
  rw [qadd s (C+P) (J+K),qadd s J K,badd,symmetry s (C+P) J,symmetry s (C+P) K] at remv
  rw [qadd s (C+P) J,symmetry s (C+P) J]
  have x : 0≤mass J := sum_nonneg fun i _ => nj i
  have y : 0≤mass K := sum_nonneg fun i _ => nk i
  field_simp
  rw [massAdd16]
  linarith only [m,mul_le_mul_of_nonneg_left add y,mul_le_mul_of_nonneg_left remv x,
    mul_nonneg x (qn a0 nk),mul_nonneg y (qn a0 nj)]

theorem widthQuota (b x u v : ℝ) (bx : x≤b) (up : 0≤u) (vp : 0≤v) :
    b-x≤b+u-x ∧ x≤b+u+v-(b+u-x) ∧ 0≤b-x := by
  constructor
  · linarith
  constructor <;> linarith

theorem signedT2 (u v t d a b c e : ℝ)
    (left : 0≤a) (right : 0≤b)
    (sum : a+b=c-d*(t-max (t-u) 0-max (t-v) 0)) (diff : a-b=e) :
    d*min (min t u) (min v (u+v-t))+|e|≤c := by
  have f : min (min t u) (min v (u+v-t))=t-max (t-u) 0-max (t-v) 0 := by
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [f,←diff]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (by linarith)];linarith
  rw [abs_of_nonpos (by linarith)];linarith

theorem reopenedT6 (a b p q : ℝ) :
    a+b-p-q-|a-b-p+q|=2*min (a-p) (b-q) := by
  rcases le_total (a-p) (b-q) with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith)];ring
  rw [min_eq_right h,abs_of_nonneg (by linarith)];ring

end AuditXVII
