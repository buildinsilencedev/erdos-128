import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Quadratic
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000

theorem tangent (t : ℝ) (p : 1<t) :
    33 ≤ (1+t)^2+132*(t/(t^2-1))^2 := by
  let a : ℝ := 69/20
  let b := a/(a^2-1)
  let d := (a^2+1)/(a^2-1)^2
  have u : 0<t^2-1 := by nlinarith
  have e : t/(t^2-1)-(b-d*(t-a))=
      (t-a)^2*((a^2+1)*t+2*a)/((a^2-1)^2*(t^2-1)) := by
    unfold b d a
    field_simp
    ring
  have n : 0 ≤ t/(t^2-1)-(b-d*(t-a)) := by
    rw [e]
    have : 0<t := by linarith
    unfold a
    positivity
  have h := mul_nonneg (show 0≤b by norm_num [b,a]) n
  have k := sq_nonneg (t/(t^2-1)-b)
  have j := sq_nonneg (t+1-132*b*d)
  unfold b d a at *
  linarith only [h,k,j]

theorem inner82 (y r z : ℝ) (p : 0<y) (q : 0<r) (u : 0<z) (v : z<1) :
    33*(1-y-r) ≤ (1/y+1/z)*(1/(1-z)+y/r) := by
  let A := 1+1/y
  let B := 1+y/r
  have ap : 1<A := by unfold A;exact lt_add_of_pos_right _ (by positivity)
  have bp : 1<B := by unfold B;exact lt_add_of_pos_right _ (by positivity)
  have ab : 1<A*B := by nlinarith
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (1:ℝ) ≤ A*B from ab.le)
    (f:=fun t : ℝ => t^2) (continuous_id'.pow 2).continuousOn
    (show A*B ∈ Set.Icc ((1:ℝ)^2) ((A*B)^2) from ⟨by linarith,by nlinarith⟩)
  change t^2=A*B at e
  have tp : 1<t := lt_of_le_of_ne ht.1 (by intro g;rw [←g] at e;linarith)
  have tu : 0<t^2-1 := by linarith
  have f : (y+r)*((y+r)*(t^2-1)^2-4*t^2)=((1+y+r)*y/r-r/y)^2 := by
    rw [e]
    unfold A B
    field_simp
    ring
  have k : 4*(t/(t^2-1))^2 ≤ y+r := by
    rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have j := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans f.ge) (by positivity : 0<y+r)
    linarith
  have w : 0<1-z := by linarith
  have g : (1/y+1/z)*(1/(1-z)+y/r)-(1+t)^2=
      (A*z-t*(1-z))^2/(A*z*(1-z)) := by
    have pa : 0<A := by linarith
    have zz : t^2/A=B := by rw [e];field_simp
    have eq : (A*z-t*(1-z))^2/(A*z*(1-z))=A*z/(1-z)-2*t+(t^2/A)*(1-z)/z := by
      field_simp;ring
    rw [eq,zz,show (1+t)^2=1+2*t+A*B by linarith]
    unfold A B
    field_simp
    ring
  have pa : 0<A := by linarith
  have j := (show 0≤(1/y+1/z)*(1/(1-z)+y/r)-(1+t)^2 by rw [g];positivity)
  linarith only [k,j,tangent t tp]

theorem cube82 (x y z : ℝ) (_hx : 0≤x) (hy : 0<y) (h : x+y<1) (p : 0<z) (q : z<1) :
    33*x*y*z*(1-x-y)*(1-z) ≤ (y+z)*(1-x-y*z) := by
  have r : 0<1-x-y := by linarith
  have u : 0<1-z := by linarith
  have b := inner82 y (1-x-y) z hy r p q
  field_simp at b
  linarith

end AuditXIII
