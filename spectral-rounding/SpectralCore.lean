import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos128Audit

/-- Pointwise Dirichlet-to-signless comparison. -/
theorem abs_abs_dirichlet (x y : ℝ) : (|x| - |y|)^2 ≤ (x + y)^2 := by
  have h := neg_abs_le (x*y)
  rw [abs_mul] at h
  have hx := sq_abs x
  have hy := sq_abs y
  nlinarith only [h, hx, hy]

/-- The spectral decomposition estimate for a normalized sign profile.
Here w is its squared projection loss against a unit bottom eigenvector,
m is its stationary mean and q is its stationary same-side edge mass.
The signless form on the component orthogonal to both the constants and
the bottom eigenvector is bounded above by (2-γ) times its squared norm. -/
theorem sign_overlap_bound {γ t w m q : ℝ}
    (hγ₁ : γ ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hw : w ≤ t)
    (hform : 2*q ≤ γ*t*(1-w) + 2*m^2 + (2-γ)*(w-m^2)) :
    2*q ≤ 2*t + γ*(m^2-t^2) := by
  have hcoef : 0 ≤ 2-γ-γ*t := by
    have hprod : γ*t ≤ 1/4 := (mul_le_mul_of_nonneg_right hγ₁ ht₀).trans (by simpa using ht₁)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hw hcoef
  nlinarith only [hform, hmul]

/-- The mean of a stationary sign is bounded by its total same-side flow.
That fact absorbs the square of the mean in the spectral estimate. -/
theorem same_side_le {γ t m q : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hq₁ : q ≤ 1) (hm : |m| ≤ q)
    (hspectral : 2*q ≤ 2*t + γ*(m^2-t^2)) :
    q ≤ t := by
  have hq₀ := (abs_nonneg m).trans hm
  have hms : m^2 ≤ q^2 := by
    have h := mul_le_mul hm hm (abs_nonneg _) hq₀
    rw [← sq_abs m]
    simpa only [pow_two] using h
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub_right hms (t^2)) hγ₀
  have haux : γ*(q+t) ≤ 5/4 := by
    have h := mul_le_mul_of_nonneg_right hγ₁ (add_nonneg hq₀ ht₀)
    linarith
  have hcoef : 0 < 2-γ*(q+t) := by linarith
  have hprod : (q-t)*(2-γ*(q+t)) ≤ 0 := by
    nlinarith only [hs, hspectral]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hprod hcoef)

/-- The larger original-measure sign class is scaled down to a fractional
half. Its stationary within-class flow is (q+m)/2. -/
theorem rescaled_half_bound {ρ t v b m q : ℝ}
    (hρ : 0 ≤ ρ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hv : 0 ≤ v) (hb : 0 ≤ b) (hq : q ≤ t) (hmq : m ≤ q)
    (htv : m ≤ b+2*v) :
    ρ*(q+m)/(4*(1+b)^2) ≤ ρ*t/(2*(1+(max 0 (t-2*v))^2)) := by
  let d := max 0 (t-2*v)
  change ρ*(q+m)/(4*(1+b)^2) ≤ ρ*t/(2*(1+d^2))
  have hd₀ : 0 ≤ d := le_max_left _ _
  have hdt : d ≤ t := max_le ht₀ (by linarith)
  have hbpos : 0 < 1+b := by linarith
  have hden₁ : 0 < 4*(1+b)^2 := by positivity
  have hden₂ : 0 < 2*(1+d^2) := by positivity
  suffices h : (q+m)*(1+d^2) ≤ 2*t*(1+b)^2 by
    apply (div_le_div_iff₀ hden₁ hden₂).2
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ)
    linarith only [hh]
  have hdpos : 0 ≤ 1+d^2 := by positivity
  by_cases hdb : d ≤ b
  · have hsq : d^2 ≤ b^2 := by
      nlinarith only [mul_le_mul hdb hdb hd₀ hb]
    have hx := mul_le_mul_of_nonneg_right (show q+m ≤ 2*t by linarith) hdpos
    have hy := mul_le_mul_of_nonneg_left (show 1+d^2 ≤ (1+b)^2 by nlinarith) (by positivity : 0 ≤ 2*t)
    linarith only [hx,hy]
  · have hbd : b < d := lt_of_not_ge hdb
    have hd : d = t-2*v := max_eq_right (by
      by_contra! h
      have : d = 0 := max_eq_left h.le
      linarith)
    have hx := mul_le_mul_of_nonneg_right
      (show q+m ≤ 2*t-(d-b) by linarith) hdpos
    have htb : b ≤ t := hbd.le.trans hdt
    have hdd : d^2 ≤ d := by nlinarith only [mul_nonneg hd₀ (show 0 ≤ 1-d by linarith)]
    have hds : 2*t*d^2 ≤ 4*t*d := by
      have h := mul_le_mul_of_nonneg_left hdd (by positivity : 0 ≤ 2*t)
      have hh : 0 ≤ t*d := mul_nonneg ht₀ hd₀
      linarith only [h,hh]
    have hlinear : 4*t*d ≤ (d-b)+4*t*b := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-4*t by linarith) (sub_nonneg.mpr hbd.le)]
    have hy : (2*t-(d-b))*(1+d^2) ≤ 2*t*(1+b)^2 := by
      nlinarith only [hds, hlinear, mul_nonneg (sub_nonneg.mpr hbd.le) (sq_nonneg d),
        mul_nonneg ht₀ (sq_nonneg b)]
    exact hx.trans hy

end Erdos128Audit
