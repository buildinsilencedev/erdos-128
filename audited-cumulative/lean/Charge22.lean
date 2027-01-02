import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXII
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

theorem B2 (d d₀ s p a : ℝ) (pos : 0<p) (dn : 0≤d)
    (su : s≤p) (floor : a^100*p=d₀) (hit : d₀≤d^100*s) : a≤d := by
  by_contra! z
  have g := pow_lt_pow_left₀ z dn (by decide : (100:ℕ)≠0)
  linarith [mul_lt_mul_of_pos_right g pos,mul_le_mul_of_nonneg_left su (pow_nonneg dn 100)]

theorem B3 (d s x y : ℝ) (_dn : 0<d) (sp : 0<s) :
    100*d^99*s*x-d^100*y=100*d^99*s*(x-d/(100*s)*y) := by
  field_simp

theorem B5 (E M H J C : ℝ) (joint : J+C≤H) (jn : 0≤J)
    (cross : E≤4*M+C/2) : E+J/4≤4*M+H/2 := by linarith

theorem B6 (x S J q d k : ℝ) (dp : 0≤d) (xn : 0≤x) (xu : x≤1)
    (jn : 0≤J) (paid : q≤S+J) (cut : q<d → k*x≤S) :
    min d k*x≤S+J := by
  rcases lt_or_ge q d with h|h
  · linarith [cut h,mul_le_mul_of_nonneg_right (min_le_right d k) xn]
  have a := dp
  linarith [mul_le_mul_of_nonneg_right (min_le_left d k) xn,
      mul_le_mul_of_nonneg_left xu a]


theorem B7 (b l δ M H A C : ℝ) (dp : 0<δ) (bp : b=1/50+δ)
    (lower : 1/50-10001/1000000*δ≤l) (bound : C≤13/10-8*l)
    (hn : 0≤H) (mh : M≤H) (pivot : 2*b-4*M≤A) (pay : δ*A≤C*H) :
    2*δ/57≤H := by
  have t : (4/100+2*δ)*δ≤(114/100+4080008/1000000*δ)*H := by
    have f : C≤114/100+80008/1000000*δ := by linarith
    rw [bp] at pivot
    linarith [mul_le_mul_of_nonneg_right f hn,
      mul_le_mul_of_nonneg_left pivot dp.le,mul_le_mul_of_nonneg_left mh dp.le]
  by_contra! z
  linarith [mul_lt_mul_of_pos_left z (show 0<114/100+4080008/1000000*δ by positivity),sq_nonneg δ]

theorem B1 (δ s r σ M H : ℝ) (dp : 0<δ) (du : δ≤3/100) (sp : 0<s) (su : s≤1/50)
    (rn : 0≤r) (ru : r<δ/1000000) (sig : 0<σ) (ratio : 1<σ → s<δ/100)
    (charge : M=1/50+δ-σ*(1/50-s)) (mn : 0≤M)
    (correction : H=M+σ*r)
    (cases : 1<σ → 2*(δ+s+r)/45≤H ∨ 2*δ/57≤H) :
    (δ+s+r)/29<M ∧ 0≤H-M ∧ H-M<3*δ/1000000 := by
  have upper : σ<3 := by
    by_contra! h
    have t := ratio (by linarith)
    linarith [mul_le_mul_of_nonneg_right h (show 0≤1/50-s by linarith)]
  have c : H-M<3*δ/1000000 := by linarith [mul_le_mul_of_nonneg_right upper.le rn]
  refine ⟨?_,by linarith [mul_nonneg sig.le rn],c⟩
  rcases le_or_gt σ 1 with a|a
  · linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr su)]
  rcases cases a with e|e <;> linarith [ratio a]

theorem wholeCut (p x S J : V → ℝ) (d k δ C H : ℝ)
    (pn : ∀ i,0≤p i) (xn : ∀ i,0≤x i) (dd : δ≤d) (dk : δ≤k)
    (point : ∀ i,min d k*x i≤S i+J i)
    (joint : ∑ i,p i*(S i+J i)≤C*H) :
    δ*(∑ i,p i*x i)≤C*H := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) joint
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_min dd dk) (xn i)).trans (point i)) (pn i)

theorem singleDisagreement (x y : ℝ) (a : 0≤x ∧ x≤1) (b : 0≤y ∧ y≤1)
    (corner : x=0 ∨ x=1 ∨ y=0 ∨ y=1) : |1-x-y|=1-x-y+2*x*y := by
  rcases corner with rfl|rfl|rfl|rfl
  · rw [abs_of_nonneg (by linarith)];ring
  · rw [abs_of_nonpos (by linarith)];ring
  · rw [abs_of_nonneg (by linarith)];ring
  rw [abs_of_nonpos (by linarith)];ring

theorem ratio100 (δ s : ℝ) (sp : 0<s) (h : 1<δ/(100*s)) : s<δ/100 := by
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

theorem B8 (δ s σ ω : ℝ) (dn : 0<δ) (sn : 0<s)
    (first : 100*s*σ=δ)
    (second : 100*s*δ*ω+4950*s*σ^2-100*δ*σ=0) :
    ω=101*σ^2/(2*δ) := by
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ sn.ne'
  linarith [congrArg (fun x => x*σ) first]

theorem selected (δ s r σ M H A C : ℝ) (dp : 0<δ) (du : δ≤3/100)
    (sp : 0<s) (su : s≤1/50) (rn : 0≤r) (ru : r<δ/1000000)
    (sig : 0<σ) (ratio : 1<σ → s<δ/100)
    (charge : M=1/50+δ-σ*(1/50-s)) (mn : 0≤M) (correction : H=M+σ*r)
    (branches : 1<σ → 2*(δ+s+r)/45≤H ∨
      (C≤13/10-8*(1/50-s-r) ∧ 2*(1/50+δ)-4*M≤A ∧ δ*A≤C*H)) :
    (δ+s+r)/29<M ∧ 0≤H-M ∧ H-M<3*δ/1000000 := by
  apply B1 δ s r σ M H dp du sp su rn ru sig ratio charge mn correction
  intro gt
  rcases branches gt with a|⟨u,v,w⟩
  · exact Or.inl a
  have g : M≤H := by linarith [mul_nonneg sig.le rn]
  exact Or.inr (B7 _ _ δ _ _ _ _ dp rfl (by linarith [ratio gt]) u (mn.trans g) g v w)

theorem localProduct (d d' s s' : ℝ) (dn : 0<d) (sn : 0<s)
    (higher : d≤d') (better : s<s') : d^100*s<d'^100*s' := by
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left better (pow_pos dn 100))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dn.le higher _) (sn.trans better).le)

end AuditXXII
