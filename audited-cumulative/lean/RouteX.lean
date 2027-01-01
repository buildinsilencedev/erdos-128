import ThresholdX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

variable {I : Type} [Fintype I]
set_option maxHeartbeats 1400000

theorem partitionX (d f : I → ℝ) :
    (∑ k : {i // d i=0},f k.val)+((∑ i : {i // 0<d i},f i.val)+
      (∑ j : {i // d i<0},f j.val))=∑ i,f i := by
  rw [←sum_subtype (univ.filter (fun i => d i=0)) (by simp) f,
    ←sum_subtype (univ.filter (fun i => 0<d i)) (by simp) f,
    ←sum_subtype (univ.filter (fun i => d i<0)) (by simp) f]
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (d i) 0 with h|h|h
  · simp [h,h.ne,not_lt_of_ge h.le]
  · simp [h]
  simp [h,h.ne',not_lt_of_ge h.le]

theorem dispatch (a : I → ℝ) (d : I → ℝ) (n : ∀ i,0≤a i) (z : ∑ i,a i*d i=0) :
    ∃ F : {i // 0<d i} → {j // d j<0} → ℝ,
      (∀ i j,0≤F i j) ∧ (∀ i,∑ j,F i j=a i.val*d i.val) ∧
      ∀ j,∑ i,F i j=a j.val*(-d j.val) := by
  apply complete (P:={i // 0<d i}) (N:={i // d i<0}) (fun i => a i.val*d i.val) (fun j => a j.val*(-d j.val))
    (fun i => mul_nonneg (n _) i.property.le) (fun j => mul_nonneg (n _) (neg_nonneg.mpr j.property.le))
  have e := partitionX d (fun i => a i*d i)
  have k : (∑ i : {i // d i=0},a i.val*d i.val)=0 :=
    sum_eq_zero fun i _ => by rw [i.property,mul_zero]
  simp only [mul_neg,sum_neg_distrib]
  linarith only [k,e,z]

theorem route75 {A : V → V → ℝ} {W : V → ℝ}
    (s : ∀ i j,A i j=A j i) (m l H D : ℝ)
    (a : I → ℝ) (y : I → V → ℝ) (n : ∀ i,0≤a i) (mass : 0<∑ i,a i)
    (box : ∀ i j,0≤y i j ∧ y i j≤W j)
    (level : (∑ i,a i*raw A l m (y i))=H+D)
    (F : {i // 0<debt (y i)} → {j // debt (y j)<0} → ℝ)
    (fn : ∀ i j,0≤F i j) (row : ∀ i,∑ j,F i j=a i.val*debt (y i.val))
    (col : ∀ j,∑ i,F i j=a j.val*(-debt (y j.val)))
    (h : {i // debt (y i)=0} → V → ℝ)
    (u : {i // 0<debt (y i)} → {j // debt (y j)<0} → V → ℝ)
    (hh : ∀ k,half W (h k)) (hu : ∀ i j,half W (u i j)) :
    let d := fun i => debt (y i)
    let R := (∑ k : {i // debt (y i)=0},a k.val*(2*credit A (y k.val) (h k)))+
      ∑ i,∑ j,F i j*(B A (y j.val-y i.val) (y j.val-y i.val)/(d i.val+ -d j.val)+
        (1/d i.val+1/(-d j.val))*(2*credit A (mid (y i.val) (y j.val) (d i.val) (-d j.val)) (u i j)))
    ∃ w,half W w ∧ 4*B A w w≤m+4/(∑ i,a i)*(H+D-R) := by
  let d := fun i => debt (y i)
  have k := partitionX d a
  have t := full75 s m l H D (fun i => a i.val) (fun i => d i.val)
    (fun j => a j.val) (fun j => -d j.val) (fun k => a k.val) F
    (fun i => y i.val) (fun j => y j.val) (fun k => y k.val) h u
    (fun i => i.property) (fun j => neg_pos.mpr j.property) (fun k => n _) fn row col
    (fun i => rfl) (fun j => (neg_neg _).symm) (fun i => box _) (fun j => box _)
    (fun k => ⟨sub_eq_zero.mp k.property |>.symm,box _⟩) hh hu (by rw [k];exact mass)
    ((partitionX d (fun i => a i*raw A l m (y i))).trans level)
  dsimp only at t
  rw [k] at t
  exact t

end AuditXII
