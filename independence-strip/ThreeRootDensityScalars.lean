import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos128Research.ThreeRootDensityScalars

noncomputable section

def phi (x : ℝ) : ℝ := x*(1-2*x)^3/2 - (12/125)*(1-x)^3

def slope (x : ℝ) : ℝ :=
  -16*x^3+(2286/125)*x^2-(822/125)*x+197/250

theorem tangent (x y : ℝ) (hx : x ≤ 2/7) (hy : y ≤ 2/7) :
    phi y ≤ phi x+slope x*(y-x) := by
  let a := 2/7-x
  let b := 2/7-y
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  have hc : 0 ≤ 27/1225 + 4*(a+b)^2+8*a^2+(2668/875)*a+(1334/875)*b := by
    positivity
  have hid : phi x+slope x*(y-x)-phi y =
      (y-x)^2*(27/1225+4*(a+b)^2+8*a^2+(2668/875)*a+(1334/875)*b) := by
    dsimp [a, b, phi, slope]
    ring
  linarith only [hid, mul_nonneg (sq_nonneg (y-x)) hc]

theorem global_anchor (x : ℝ) :
    phi x ≤ phi (47/250)+slope (47/250)*(x-47/250) := by
  have hid : phi (47/250)+slope (47/250)*(x-47/250)-phi x =
      (x-47/250)^2*(4*(x-287/500)^2+6383/62500) := by
    unfold phi slope
    ring
  have h : 0 ≤ (x-(47/250 : ℝ))^2*(4*(x-287/500)^2+6383/62500) := by positivity
  linarith only [hid,h]

theorem superhalf_price (s q : ℝ) (hq : 1/50+2*s/25+s^2/8 < q) :
    1/50-8/15625 < q-(12/125)*s := by
  nlinarith only [hq, sq_nonneg (s-8/125)]

theorem subhalf_price (s q rho : ℝ) (hs : 0 ≤ s) (hr : rho ≤ 47/250)
    (hq : 1/50-(rho-2/25)*s+(2/25)*s^2 < q) :
    1/50-8/15625 < q+(12/125)*s := by
  have h := mul_nonneg hs (sub_nonneg.mpr hr)
  nlinarith only [hq, h, sq_nonneg (s-3/40)]

theorem complement_infill (s q rho c : ℝ) (hs : 0 ≤ s)
    (hc : 1/50+2*s/25+s^2/8 < c)
    (hf : 1/50 < (1-(s/(1/2+s)))*q+(s/(1/2+s))*rho/2
      -(s/(1/2+s))*(1-s/(1/2+s))*c) :
    1/50-(rho-2/25)*s+2*s^2/25 < q := by
  let t := s/(1/2+s)
  have hb : 0 < 1/2+s := by linarith
  have ht0 : 0 ≤ t := div_nonneg hs hb.le
  have hti : 1-t = (1/2)/(1/2+s) := by
    dsimp [t]
    field_simp
    ring
  have htp : 0 < 1-t := by rw [hti]; positivity
  have hb2 : 0 ≤ s^2 := sq_nonneg s
  have hl : 1/50+2*s/25+2*s^2/25 ≤ c := by linarith only [hc, hb2]
  have htc : s*(1/25+2*s/25) ≤ t*c := by
    calc
      _ = t*(1/50+2*s/25+2*s^2/25) := by
        dsimp [t]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl ht0
  have ht' : t=(1-t)*(2*s) := by
    rw [hti]
    dsimp [t]
    ring
  have hB' : (1/50 : ℝ) = (1-t)*(1/50+s/25) := by
    rw [hti]
    field_simp
    ring
  change 1/50 < (1-t)*q+t*rho/2-t*(1-t)*c at hf
  have hm : (1-t)*(1/50+s/25) < (1-t)*(q+s*rho-t*c) := by
    calc
      _ = 1/50 := hB'.symm
      _ < (1-t)*q+t*rho/2-t*(1-t)*c := hf
      _ = _ := by
        conv_lhs => congr; congr; rfl; rw [ht']
        ring
  have hh := (mul_lt_mul_iff_right₀ htp).mp (by
    simpa only [mul_comm (1-t)] using hm)
  linarith only [hh, htc]

theorem edge_midpoint (x y : ℝ) (h : x+y ≤ 1) :
    (1-x-y)^3 ≤ ((1-2*x)^3+(1-2*y)^3)/2 := by
  have hpos : 0 ≤ 3*(x-y)^2*(1-x-y) := by
    exact mul_nonneg (by positivity) (by linarith)
  have hid : ((1-2*x)^3+(1-2*y)^3)/2-(1-x-y)^3 =
      3*(x-y)^2*(1-x-y) := by ring
  linarith only [hid,hpos]

theorem endpoints :
    0 < slope (47/250) ∧
    (1/50-8/15625)-(6/125+phi (47/250)) = 11217/244140625 ∧
    (1/50-8/15625)-(6/125+phi (19/100)) = -16853/125000000 ∧
    (47/250 : ℝ)*(21/200) < 1/50 := by
  norm_num [phi, slope]

end
end Erdos128Research.ThreeRootDensityScalars
