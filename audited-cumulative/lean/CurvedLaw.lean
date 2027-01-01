import InsertionMini
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

def g (σ r : ℝ) := 1-r^2+σ*(1-r)^2
def slopeG (σ r : ℝ) := 1-σ+σ/r
variable {σ θ r s c : ℝ}

theorem curvature (sp : 0 ≤ σ) (rp : 0 < r) (ru : r ≤ 1) (sn : 0 ≤ s) (su : s ≤ 1) :
    g σ r+slopeG σ r*((1-s^2)-(1-r^2))+σ/4*((1-s^2)-(1-r^2))^2 ≤ g σ s := by
  have id : g σ s-g σ r-slopeG σ r*((1-s^2)-(1-r^2))=σ*(r-s)^2/r := by
    unfold g slopeG
    field_simp
    ring
  have h : ((1-s^2)-(1-r^2))^2 ≤ 4*(r-s)^2 := by
    have q : (r+s)^2 ≤ 4 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (r-s))]
  have e := le_div_iff₀ rp |>.mpr (mul_le_of_le_one_right
    (mul_nonneg sp (sq_nonneg (r-s))) ru)
  linarith only [id,e,mul_le_mul_of_nonneg_left h sp]

theorem unitDrop (sp : 0 < σ) (su : σ ≤ 1) (tp : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^2 < θ*(g σ 0-g σ r) := by
  let r := min (1/2) (θ*σ)
  have p : 0 < r := by unfold r; positivity
  have l : r ≤ θ*σ := min_le_right _ _
  refine ⟨r,p,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  unfold g
  linarith only [mul_nonneg (mul_nonneg tp.le (sub_nonneg.mpr su)) (sq_nonneg r),
    mul_le_mul_of_nonneg_right l p.le,sq_pos_of_pos p]

theorem inverse (sp : 0 < σ) (tp : 0 < θ) (rp : 0 < r) (ru : r < 1)
    (e : c=θ*slopeG σ r) :
    θ < c ∧ 1-r^2=1-(θ*σ/(c-θ+θ*σ))^2 ∧
    (1-r^2)*c-θ*g σ r=(c-θ)^2/(c-θ+θ*σ) := by
  have eq : c-θ+θ*σ=θ*σ/r := by rw [e,slopeG]; field_simp; ring
  have pos : θ*σ < θ*σ/r := (lt_div_iff₀ rp).mpr
    (mul_lt_of_lt_one_right (by positivity) ru)
  refine ⟨by linarith,?_,?_⟩
  · rw [eq,div_div_eq_mul_div]; field_simp
  rw [eq,e,slopeG,g]
  field_simp
  ring

theorem response (sp : 0 ≤ σ) (tp : 0 ≤ θ) (rp : 0 < r) (ru : r ≤ 1)
    (sn : 0 ≤ s) (su : s ≤ 1) (opt : c=θ*slopeG σ r ∨ r=1 ∧ c ≤ θ) :
    (1-s^2)*c-θ*g σ s + θ*σ/4*((1-s^2)-(1-r^2))^2 ≤ (1-r^2)*c-θ*g σ r := by
  have h := mul_le_mul_of_nonneg_left (curvature sp rp ru sn su) tp
  rcases opt with e|⟨e,k⟩
  · rw [e]; linarith only [h]
  subst r
  simp only [slopeG,div_one,sub_add_cancel] at h
  linarith only [h,mul_le_mul_of_nonneg_right k (show 0 ≤ 1-s^2 by nlinarith)]

theorem pooling {gap q qJ V gain del miss : ℝ} (tp : 0 ≤ θ)
    (jensen : σ/4*V ≤ q-qJ)
    (residual : θ*σ/4*miss ≤ gain)
    (saddle : gap+θ*(q-qJ)+gain-del ≤ 0) :
    gap+θ*σ/4*(V+miss) ≤ del := by
  linarith only [mul_le_mul_of_nonneg_left jensen tp,residual,saddle]

end ExactLaw
