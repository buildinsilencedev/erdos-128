import InsertionMini
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

def charge (σ r : ℝ) := 1-r^2+σ*(1-r)^2
def slope (σ r : ℝ) := 1-σ+σ/r

theorem cubic {σ r s : ℝ} (sp : 0 ≤ σ) (rp : 0 < r) (ru : r ≤ 1)
    (sn : 0 ≤ s) (su : s ≤ 1) :
    let x := (1-s^2)-(1-r^2)
    σ/4*x^2+σ/8*|x|^3 ≤ charge σ s-charge σ r-slope σ r*x := by
  let x := (1-s^2)-(1-r^2)
  have id : charge σ s-charge σ r-slope σ r*x=σ*(r-s)^2/r := by
    unfold charge slope x
    field_simp
    ring
  have a : |x| ≤ 2*(2-(r+s)) := by
    unfold x
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (1-r),sq_nonneg (1-s)]
  have u : (r+s)^2*(2+|x|) ≤ 8 := by
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (r+s)),
      mul_nonneg (sq_nonneg (2-(r+s))) (show 0 ≤ 2*(1+r+s) by positivity)]
  have b := mul_le_mul_of_nonneg_left u (mul_nonneg sp (sq_nonneg (r-s)))
  have e : |x|^3=(r-s)^2*(r+s)^2*|x| := by
    rw [pow_succ,sq_abs]
    unfold x
    ring
  have f : x^2=(r-s)^2*(r+s)^2 := by unfold x; ring
  have d := (le_div_iff₀ rp).mpr (mul_le_of_le_one_right
    (mul_nonneg sp (sq_nonneg (r-s))) ru)
  change σ/4*x^2+σ/8*|x|^3 ≤ charge σ s-charge σ r-slope σ r*x
  rw [id,e,f]
  linarith only [b,d]

theorem zeroEdge {σ θ z c r : ℝ} (sp : 0 ≤ σ) (tp : 0 ≤ θ)
    (rn : 0 ≤ r) (ru : r ≤ 1) (eq : z=1-r^2) :
    z*c-θ*charge σ r ≤ z*max (c-θ) 0-θ*σ/4*z^2 := by
  have k := cubic sp zero_lt_one le_rfl rn ru
  simp only [slope,charge,one_pow,sub_self,sub_zero,div_one,sub_add_cancel] at k
  subst z
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left k tp,
    mul_nonneg (mul_nonneg tp (div_nonneg sp (by norm_num : (0:ℝ) ≤ 8)))
      (pow_nonneg (abs_nonneg (1-r^2)) 3),
    mul_le_mul_of_nonneg_left (le_max_left (c-θ) 0) (show 0 ≤ 1-r^2 by nlinarith)]

theorem bridge (x y : ℝ) : |x+y|^3 ≤ 4*(|x|^3+|y|^3) := by
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) 3)
  linarith only [mul_nonneg (sq_nonneg (|x|-|y|)) (add_nonneg (abs_nonneg x) (abs_nonneg y))]

theorem upper {σ θ r s C : ℝ} (sp : 0 ≤ σ) (tp : 0 ≤ θ)
    (rp : 0 < r) (ru : r ≤ 1) (sn : 0 ≤ s) (su : s ≤ 1)
    (contact : r < 1 → C=θ*slope σ r) :
    ((1-s^2)-(1-r^2))*C-θ*(charge σ s-charge σ r) ≤
      (if r=1 then (1-s^2)*max (C-θ) 0 else 0)-θ*σ/4*((1-s^2)-(1-r^2))^2 := by
  rcases ru.eq_or_lt with h|h
  · subst r
    simpa [charge] using zeroEdge (c:=C) sp tp sn su rfl
  rw [ite_eq_right h.ne,contact h]
  have t := cubic sp rp ru sn su
  dsimp only at t
  linarith only [mul_le_mul_of_nonneg_left t tp,
    mul_nonneg (mul_nonneg tp (div_nonneg sp (by norm_num : (0:ℝ) ≤ 8)))
      (pow_nonneg (abs_nonneg ((1-s^2)-(1-r^2))) 3)]

end Pooling
