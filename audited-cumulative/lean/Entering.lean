import InsertionPattern
import ConeLaw
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

open Insertion
theorem split (w h : V → ℝ) (P : Finset V × V) (e : ℝ) (ep : 0 < e)
    (old : Exchange.Half w (form w (1/2) P))
    (step : Exchange.Half (w+e • h) (form (w+e • h) (1/2) P)) :
    let s := form w (1/2) P
    let v := form h 0 P
    (∑ i,v i)=0 ∧ (∀ i, s i=0 → 0 ≤ v i) ∧
    (∀ i, s i=w i → v i ≤ h i) ∧ (∀ i, w i=0 → 0 ≤ v i ∧ v i ≤ h i) := by
  rw [affine] at step
  let s := form w (1/2) P
  let v := form h 0 P
  have lo (i) (k : s i=0) : 0 ≤ v i := by
    have z : 0 ≤ s i+e*v i := (step.1 i).1
    rw [k,zero_add] at z
    exact nonneg_of_mul_nonneg_right z ep
  have hi (i) (k : s i=w i) : v i ≤ h i := by
    have z : s i+e*v i ≤ w i+e*h i := (step.1 i).2
    rw [k] at z
    exact (mul_le_mul_iff_right₀ ep).mp (by linarith)
  refine ⟨?_,lo,hi,?_⟩
  · have z := step.2
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,old.2] at z
    exact (mul_eq_zero.mp (show e*(∑ i,v i)=0 by unfold v; linarith)).resolve_left ep.ne'
  intro i k
  have t : s i=0 := le_antisymm ((old.1 i).2.trans k.le) (old.1 i).1
  exact ⟨lo i t,hi i (t.trans k.symm)⟩

theorem mixed (K L x y u v e : ℝ) :
    (K+e*L)*(x+e*u)*(y+e*v) =
      K*x*y+e*(L*x*y+K*u*y+K*x*v)+e^2*(K*u*v+L*(u*y+x*v)+e*L*u*v) := by ring

theorem fixedSelector {w s d x l : ℝ}
    (pos : 0 < w) (frac : w*x=s)
    (o : d < l → s=w) (r : l < d → s=0) :
    x*(l-d)=max (l-d) 0 := by
  rcases lt_trichotomy d l with h|h|h
  · have e : x=1 := mul_left_cancel₀ pos.ne' (by rw [frac,o h,mul_one])
    rw [e,one_mul,max_eq_left (by linarith)]
  · simp [h]
  have e := (mul_eq_zero.mp (frac.trans (r h))).resolve_left pos.ne'
  rw [e,zero_mul,max_eq_right (by linarith)]

end ExactLaw
