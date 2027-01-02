import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
noncomputable section
namespace AuditXXV
open Finset Classical
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V]

theorem independence (x : ℝ) (l : 17/40≤x) (h : 1/60<x*(1/2-x)/2) : False := by
  linarith [sq_nonneg (x-17/40)]

theorem ratio (x y : ℝ) (p : 0<x) (u : x<17/40) (n : 0≤y) (b : y≤x) :
    (1-x-y)/(1+x-y)≤1-31*x/24 := by
  apply (div_le_iff₀ (by linarith : 0<1+x-y)).mpr
  linarith [mul_le_mul_of_nonneg_left n p.le,mul_lt_mul_of_pos_left u p]

theorem O8 (x y δ : ℝ) (d : 0<δ) (p : 10*δ<x) (u : x<17/40) (n : 0≤y)
    (low : y≤x → 1/50-δ/4≤((1-x-y)/(1+x-y))^2/50)
    (mid : x<y → y≤1/2 → 1/50-δ/4≤(1-x-y+25*(y-x)/8)^2/50)
    (high : 1/2<y → 1/60<(1/2-x)^2/4+x*(y-1/2)/2) : 4*x/3<y := by
  by_contra! e
  have xp : 0<x := by linarith
  have cheap : (1-31*x/24)^2/50<1/50-δ/4 := by
    linarith [mul_nonneg (show 0≤1-31*x/24 by linarith) xp.le]
  rcases le_or_gt y x with h|h
  · have nn : 0≤(1-x-y)/(1+x-y) := div_nonneg (by linarith) (by linarith)
    linarith [low h,mul_self_le_mul_self nn (ratio x y xp u n h)]
  rcases le_or_gt y (1/2) with a|a
  · have nn : 0≤1-x-y+25*(y-x)/8 := by linarith
    linarith [mid h a,mul_self_le_mul_self nn (show 1-x-y+25*(y-x)/8≤1-31*x/24 by linarith)]
  linarith [high a,mul_le_mul_of_nonneg_left e xp.le,
    mul_nonneg (show 0≤17/40-x by linarith) (show 0≤x+17/40-6/11 by linarith)]

theorem robust (x y X Y : ℝ) (h : 4*x/3<y) (a : X≤8*x/7) (b : 6*y/7≤Y) :
    X<Y := by linarith

theorem narrow (q π : V → ℝ) (δ γ b : ℝ) (d : 0<δ) (c : 0<γ) (p : 0<b)
    (floor : ∀ i,δ≤q i) (mass : ∑ i,π i=1) (lower : ∀ i,δ*γ/b≤π i)
    (budget : (∑ i,π i*q i)-δ≤γ*δ^4/(25*b)) (i : V) :
    q i-δ≤δ^3/25 := by
  have a : 0<δ*γ/b := by positivity
  have k : ∑ j,π j*(q j-δ)≤γ*δ^4/(25*b) := by
    simpa only [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul] using budget
  have l := (mul_le_mul_of_nonneg_right (lower i) (sub_nonneg.mpr (floor i))).trans
    ((single_le_sum (f:=fun j => π j*(q j-δ))
      (fun j _ => mul_nonneg (a.le.trans (lower j)) (sub_nonneg.mpr (floor j))) (mem_univ i)).trans k)
  apply le_of_mul_le_mul_left _ a
  exact l.trans_eq (by ring)

theorem discount (δ R : ℝ) (p : 0<δ) (b : δ<1/75)
    (h : 2*δ*min δ R<δ^3/25) : R<δ^2/50 := by
  by_contra! k
  have a : δ^2/50≤min δ R := le_min (by linarith [mul_lt_mul_of_pos_left b p]) k
  linarith [mul_le_mul_of_nonneg_left a p.le]

theorem productWindow (q R δ : ℝ) (p : 0<δ) (d : δ<1/75)
    (h : q-δ≤δ^3/25) (k : R≤δ^2/50) : q+R<δ*(1+δ/48) := by
  linarith [mul_lt_mul_of_pos_right d (sq_pos_of_pos p),sq_pos_of_pos p]

theorem pentagon (a b c d e : ℝ) :
    (a*b)*(c*d)*(e*a)=a^2*((b*c)*(d*e)) := by ring

theorem ratioCube (δ : ℝ) (p : 0<δ) (d : δ<1/75) :
    (1+δ/48)^3<1+δ/15 ∧ 1-δ/16<1/(1+δ/48)^3 := by
  constructor
  · linarith [mul_lt_mul_of_pos_right d p,mul_lt_mul_of_pos_right d (sq_pos_of_pos p)]
  apply (lt_div_iff₀ (by positivity : 0<(1+δ/48)^3)).mpr
  linarith [sq_pos_of_pos p,pow_pos p 3,pow_pos p 4]

theorem tv (W U : V → ℝ) (δ : ℝ) (mass : ∑ i,U i=1)
    (h : ∀ i,|U i-W i|≤δ/15*U i) : (∑ i,|U i-W i|)/2≤δ/30 := by
  have e := sum_le_sum (s:=univ) fun i _ => h i
  rw [←mul_sum,mass] at e
  linarith

theorem grid (n k : ℕ) (lo : (49:ℝ)/50<(k:ℝ)/2-(n:ℝ)^2/50)
    (hi : (k:ℝ)/2-(n:ℝ)^2/50≤1) :
    25*k=n^2+50 ∧ 5∣n := by
  have l : n^2+49<25*k := by exact_mod_cast (show (n:ℝ)^2+49<25*(k:ℝ) by linarith)
  have h : 25*k≤n^2+50 := by exact_mod_cast (show 25*(k:ℝ)≤(n:ℝ)^2+50 by linarith)
  have e : 25*k=n^2+50 := by omega
  have g : n^2%5=0 := by omega
  rw [pow_two,Nat.mul_mod] at g
  have : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  rcases this with z|z|z|z|z <;> simp [z] at g
  exact ⟨e,Nat.dvd_of_mod_eq_zero z⟩

theorem deletion (n B Y : ℝ) (p : 0<n) (e : n^2*B=n^2/50+1)
    (h : Y≤1/50) (restore : B≤Y+1/n^2) : Y=1/50 := by
  have t := mul_le_mul_of_nonneg_left restore (sq_nonneg n)
  rw [e,mul_add,mul_div_cancel₀ _ (by positivity : n^2≠0)] at t
  exact le_antisymm h (le_of_mul_le_mul_left (by linarith : n^2*(1/50)≤n^2*Y) (by positivity))

end AuditXXV
