import Mathlib.Data.Fintype.Prod
import Wall16
import Reserve16
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {I : Type} [Fintype I]

def contact17 (x : I → ℝ) (ij : I × I) : Prop :=
  x ij.1=0 ∧ ij.1=ij.2 ∨ x ij.1<0 ∧ 0<x ij.2

def chord17 (x y : I → ℝ) (ij : I × I) : ℝ :=
  if x ij.1=0 then y ij.1 else
    (x ij.2*y ij.1-x ij.1*y ij.2)/(x ij.2-x ij.1)

theorem lowerEnvelope (x y : I → ℝ) (low : ∃ i,x i<0) (high : ∃ i,0<x i) :
    ∃ ij : I × I,contact17 x ij ∧ ∃ c : ℝ,∀ i,chord17 x y ij+c*x i≤y i := by
  classical
  obtain ⟨i,hi⟩ := low
  obtain ⟨j,hj⟩ := high
  let S := univ.filter (contact17 x)
  have ne : S.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hi,hj⟩⟩⟩
  obtain ⟨ij,mem,opt⟩ := exists_min_image S (chord17 x y) ne
  let v := chord17 x y ij
  let T := univ.filter (fun k => x k<0)
  have nt : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image T (fun z => (v-y z)/(-x z)) nt
  have kn : x k<0 := (mem_filter.mp hk).2
  refine ⟨ij,(mem_filter.mp mem).2,(v-y k)/(-x k),?_⟩
  intro z
  change v+(v-y k)/(-x k)*x z≤y z
  rcases lt_trichotomy (x z) 0 with h|h|h
  · have a := (div_le_iff₀ (neg_pos.mpr h)).mp (hmax z (mem_filter.mpr ⟨mem_univ _,h⟩))
    linarith
  · have a : v≤chord17 x y (z,z) :=
      opt _ (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨h,rfl⟩⟩)
    simpa [chord17,h] using a
  have a : v≤chord17 x y (k,z) :=
    opt _ (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨kn,h⟩⟩)
  simp only [chord17,kn.ne,↓reduceIte] at a
  have b := (le_div_iff₀ (show 0<x z-x k by linarith)).mp a
  have m := neg_pos.mpr kn
  apply le_of_mul_le_mul_right _ m
  rw [add_mul,mul_right_comm ((v-y k)/(-x k)) (x z),div_mul_cancel₀ _ m.ne']
  linarith

theorem lawBound (x y p : I → ℝ) (v c : ℝ) (support : ∀ i,v+c*x i≤y i)
    (np : ∀ i,0≤p i) (prob : ∑ i,p i=1) (quota : ∑ i,p i*x i=0) :
    v≤∑ i,p i*y i := by
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (support i) (np i)
  simp only [mul_add,sum_add_distrib,←sum_mul,prob,one_mul,
    show ∀ i,p i*(c*x i)=c*(p i*x i) from fun i => by ring,←mul_sum,quota,mul_zero,add_zero] at h
  exact h

omit [Fintype I] in
theorem attainLaw (x y : I → ℝ) (ij : I × I) (ok : contact17 x ij) :
    ∃ p : ℝ,0≤p ∧ p≤1 ∧ (1-p)*x ij.1+p*x ij.2=0 ∧
      (1-p)*y ij.1+p*y ij.2=chord17 x y ij := by
  rcases ok with ⟨h,_⟩|⟨h,k⟩
  · exact ⟨0,by norm_num,by norm_num,by simp [h],by simp [chord17,h]⟩
  have d : 0<x ij.2-x ij.1 := by linarith
  refine ⟨-x ij.1/(x ij.2-x ij.1),div_nonneg (neg_pos.mpr h).le d.le,
    (div_le_iff₀ d).mpr (by linarith),?_,?_⟩
  · field_simp;ring
  simp only [chord17,h.ne,↓reduceIte]
  field_simp
  ring

end AuditXVII
