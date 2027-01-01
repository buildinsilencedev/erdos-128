import Obstruction
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def aggregate (L x : I → S → ℝ) (i : I) := ∑ a,L i a*x i a

theorem refineBox (L x : I → S → ℝ) (n : ∀ i a, 0 ≤ L i a)
    (b : ∀ i a, 0 ≤ x i a ∧ x i a ≤ 1) :
    (∀ i, 0 ≤ aggregate L x i ∧ aggregate L x i ≤ ∑ a,L i a) ∧
    (∑ i,aggregate L x i) = ∑ a,aggregate (fun a i => L i a) (fun a i => x i a) a := by
  exact ⟨fun i => ⟨sum_nonneg fun j _ => mul_nonneg (n i j) (b i j).1,
    sum_le_sum fun j _ => mul_le_of_le_one_right (n i j) (b i j).2⟩,sum_comm⟩

theorem refineEnergy (L x : I → S → ℝ) (K : I → I → ℝ) :
    (∑ i,∑ j,K i j*aggregate L x i*aggregate L x j)/2 =
    (∑ i,∑ j,∑ a,∑ b,L i a*L j b*K i j*x i a*x j b)/2 := by
  simp only [aggregate,mul_sum,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem orthogonal (w x : I → ℝ) (m z : ℝ) (mass : ∑ i,w i=1)
    (avgX : avg w x=m) :
    avg w (fun i => (x i-z)^2)=(avg w (fun i => x i^2)-m^2)+(m-z)^2 := by
  have e (i) : w i*(x i-z)^2=w i*x i^2-2*z*(w i*x i)+z^2*w i := by ring
  unfold avg at *
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,avgX,mass]
  ring

theorem restore (v : I → ℝ) (n : ∀ i, 0 ≤ v i) {δ m : ℝ}
    (dn : 0 ≤ δ) (mp : 0 < m) (u : δ ≤ m) (b : m ≤ ∑ i,v i) :
    ∃ x : I → ℝ, (∑ i,x i)=δ ∧ ∀ i, 0 ≤ x i ∧ x i ≤ v i ∧ x i ≤ δ/m*v i := by
  have p := mp.trans_le b
  refine ⟨fun i => δ/(∑ j,v j)*v i,by rw [←mul_sum,div_mul_cancel₀ _ p.ne'],fun i =>
    ⟨mul_nonneg (by positivity) (n i),mul_le_of_le_one_left (n i)
      ((div_le_one p).mpr (u.trans b)),mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left dn mp b) (n i)⟩⟩

theorem chargeSum {h ρ ε l a Δ : ℝ}
    (quota cross hh gg : ℝ) (sum : Δ ≤ quota+cross+hh+gg)
    (q : quota ≤ h*(ρ+a)+3*h^2/2) (x : cross ≤ h*(ε+l)+h^2)
    (y : hh ≤ h^2) (z : gg ≤ 0) :
    Δ ≤ h*(ε+l+ρ+a+4*h) := by linarith [sq_nonneg h]

end Pooling
