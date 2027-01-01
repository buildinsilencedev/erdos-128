import BracketX
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

def mix (a b : ℝ) (u v : V → ℝ) (i : V) := a*u i+b*v i

theorem mixB (s : ∀ i j,A i j=A j i) (u v : V → ℝ) (a b : ℝ) :
    B A (mix a b u v) (mix a b u v)=a^2*B A u u+b^2*B A v v+2*a*b*B A u v := by
  have e (i) : T A (mix a b u v) i=a*T A u i+b*T A v i := by
    simp only [T,mix,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h (i) : mix a b u v i*T A (mix a b u v) i=
      a^2*(u i*T A u i)+b^2*(v i*T A v i)+a*b*(u i*T A v i)+a*b*(v i*T A u i) := by
    rw [e];unfold mix;ring
  have q := symmetry s u v
  unfold B at *
  simp only [h,sum_add_distrib,←mul_sum,q]
  ring

theorem mixSq (D u v : V → ℝ) (a b : ℝ) :
    (∑ i,D i*(mix a b u v i)^2)=a^2*(∑ i,D i*u i^2)+b^2*(∑ i,D i*v i^2)+2*a*b*(∑ i,D i*u i*v i) := by
  simp only [mul_sum,←sum_add_distrib,mix]
  exact sum_congr rfl fun i _ => by ring

theorem mixValue (s : ∀ i j,A i j=A j i) (W x J u v : V → ℝ) (l : ℝ) :
    ∃ C : ℝ,∀ a b,value A W x J l (mix a b u v)=
      a^2*value A W x J l u+b^2*value A W x J l v+2*a*b*C := by
  refine ⟨B A u v+(∑ i,diag A W x J l i*u i*v i)+δ/4*(∑ i,(W i)⁻¹*u i*v i),fun a b => ?_⟩
  have e (h : V → ℝ) : norm W h=∑ i,(W i)⁻¹*h i^2 := sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
  unfold value H
  rw [mixB s,mixSq,e,e,e,mixSq]
  ring

theorem shift (A : V → V → ℝ) (W x J h : V → ℝ) (l r : ℝ) :
    value A W x J l h=value A W x J r h+(l-r)*slope W J h := by
  unfold value H slope
  have e (i) : diag A W x J l i*h i^2=diag A W x J r i*h i^2+(l-r)*(J i*h i^2/W i) := by unfold diag;ring
  simp only [e,sum_add_distrib,←mul_sum]
  ring

theorem rootMix {u v : V → ℝ} (s : ∀ i j,A i j=A j i) (l : ℝ)
    (hu : box W u) (hv : box W v) (du : 0≤slope W J u) (dv : slope W J v≤0)
    (pu : value A W x J l u≤ -(1/10^15)) (pv : value A W x J l v≤ -(1/10^15)) :
    ∃ h,box W h ∧ slope W J h=0 ∧ ∀ r,value A W x J r h≤ -(1/(2*10^15)) := by
  obtain ⟨C,q⟩ := mixValue s W x J u v l
  obtain ⟨e,pm,neg⟩ : ∃ e : ℝ,(e=1 ∨ e= -1) ∧ e*C≤0 := by
    rcases le_total C 0 with h|h
    · exact ⟨1,.inl rfl,by linarith⟩
    exact ⟨-1,.inr rfl,by linarith⟩
  let f := fun t : ℝ => mix (1-t) (e*t) u v
  have c : Continuous (fun t => slope W J (f t)) := by
    unfold slope f mix
    exact continuous_finsetSum _ fun i _ => (continuous_const.mul
      ((((continuous_const.sub continuous_id').mul continuous_const).add
        ((continuous_const.mul continuous_id').mul continuous_const)).pow 2)).div_const _
  have a : slope W J (f 1)≤0 := by rcases pm with g|g <;> simpa [slope,f,mix,g] using dv
  have b : 0≤slope W J (f 0) := by simpa [f,mix,slope] using du
  obtain ⟨t,⟨t0,t1⟩,z⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) c.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨a,b⟩)
  change slope W J (f t)=0 at z
  refine ⟨f t,⟨?_,fun i => ?_⟩,z,fun r => ?_⟩
  · simp [f,mix,sum_add_distrib,←mul_sum,hu.1,hv.1]
  · apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0,
      show |e|=1 by rcases pm with g|g <;> norm_num [g]]
    linarith [mul_le_mul_of_nonneg_left (hu.2 i) (sub_nonneg.mpr t1),mul_le_mul_of_nonneg_left (hv.2 i) t0]
  rw [shift _ _ _ _ _ r l,z,mul_zero,add_zero]
  unfold f
  rw [q,mul_pow,show e^2=1 by rcases pm with g|g <;> norm_num [g]]
  linarith only [mul_le_mul_of_nonneg_left pu (sq_nonneg (1-t)),mul_le_mul_of_nonneg_left pv (sq_nonneg t),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr t1) t0) neg,sq_nonneg (2*t-1)]

end AuditXII
