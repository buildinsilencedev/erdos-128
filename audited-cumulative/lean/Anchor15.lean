import Extension15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem endpointCubic (t : ℝ) (n : 0≤t) : 0<3*t^3+2*t^2-6*t+4 := by
  rcases le_total t (2/3) with h|h
  · nlinarith [show 0≤t^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),sq_nonneg (4*t-3)]

theorem imbalance (d t : ℝ) (p : 0<d) (n : 0≤t) (h : d≤1-t/2) :
    0<d^2/4+3*t/4-7*t*d/8-3*t^2*d/8 := by
  let a := 2*(1-d)
  have u : t≤a := by unfold a;linarith
  have b : 0<d^2/4+3*a/4-7*a*d/8-3*a^2*d/8 := by
    have g := endpointCubic a (n.trans u)
    unfold a at *
    linarith only [g]
  rcases le_total 0 (3/4-7*d/8-3*t*d/8) with l|l
  · linarith only [mul_nonneg n l,pow_pos p 2]
  linarith only [b,mul_le_mul_of_nonpos_right u l,
    mul_le_mul_of_nonneg_right u (mul_nonneg (n.trans u) p.le)]

theorem endpointG3 (d t : ℝ) (dn : 0≤d) (du : d≤1) (tn : 0≤t) (_tu : t≤1/2)
    (h : 2≤(3*d-2-3*t/2)*(1+d)+(2+t/2-2*d)*(2+d-d^2/4+3*t*d/2))
    (large : 2+3*t/2<3*d) : d=1 ∧ t=0 := by
  have e : 0≤d*(d-1)*(d+2)/2-t*(5*d-2)^2/8 := by
    linarith only [h,mul_nonneg (mul_nonneg dn tn) (show 0≤2/3-t by linarith)]
  have z : d=1 := by
    by_contra g
    linarith only [e,mul_nonneg tn (sq_nonneg (5*d-2)),
      mul_pos (mul_pos (show 0<d by linarith) (sub_pos.mpr (lt_of_le_of_ne du g)))
        (show 0<d+2 by linarith)]
  subst d
  exact ⟨rfl,by linarith⟩

theorem pairBound (d t : ℝ) (dn : 0≤d) (du : d≤1) (tn : 0≤t) (tu : t≤1/2)
    (nz : d≠0 ∨ t≠0) :
    2+d-d^2/4+3*t*d/2<4/(2-d-t/2) := by
  have r : 0<2-d-t/2 := by linarith
  have cert : d*(2-d)^2≤32/27 := by
    linarith only [mul_nonneg (sq_nonneg (3*d-2)) (show 0≤8-3*d by linarith)]
  have a : 2+d-d^2/4≤4/(2-d) := by
    rw [le_div_iff₀ (show 0<2-d by linarith)]
    linarith only [mul_nonneg (sq_nonneg d) (show 0≤6-d by linarith)]
  rcases tn.eq_or_lt with g|g
  · subst t
    have p := lt_of_le_of_ne dn (Ne.symm (nz.resolve_right (by simp)))
    rw [lt_div_iff₀ r]
    linarith only [mul_pos (pow_pos p 2) (show 0<6-d by linarith)]
  have b : 3*d/2*(2-d)*(2-d-t/2)<2 := by
    linarith only [cert,mul_nonneg (mul_nonneg dn (show 0≤2-d by linarith)) tn]
  have e : 3*t*d/2<4/(2-d-t/2)-4/(2-d) := by
    have l : 0<2-d := by linarith
    generalize h : 2-d = x at l b ⊢
    have z : 0<x-t/2 := by linarith
    generalize k : x-t/2=y at b z ⊢
    field_simp
    rw [←k]
    rw [←k] at b
    linarith only [mul_lt_mul_of_pos_left b g]
  linarith

theorem badEdge112 (b x y r : ℝ) (e : x+y≤b)
    (bad : r < |x-b/2| ∨ r < |y-b/2|) :
    r<max (b/2-x) 0+max (b/2-y) 0 := by
  have h := le_max_left (b/2-x) 0
  have k := le_max_left (b/2-y) 0
  have f := le_max_right (b/2-x) 0
  have g := le_max_right (b/2-y) 0
  rcases bad with a|a <;>rcases lt_abs.mp a with l|l <;>linarith

theorem sameSide112 (x y b r : ℝ) (small : r<b/5) (near : x+y≤4*r) :
    r<b-x-y := by linarith

end AuditXV
