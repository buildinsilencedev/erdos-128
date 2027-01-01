import Host
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}


def mask (t x y : ℝ) := 1-min 1 (max x 0/t^2)*(1-min 1 y)

theorem strip {x y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    min 1 y ≤ mask t x y ∧ mask t x y ≤ 1 ∧
    mask t x y*x ≤ -max (-x) 0+max x 0*y+t^2 := by
  have u := sub_nonneg.mpr (min_le_left 1 y)
  have e := mul_le_mul_of_nonneg_right (min_le_left 1 (max x 0/t^2)) u
  have n := mul_nonneg (le_min zero_le_one (div_nonneg (le_max_right x 0) (sq_nonneg t))) u
  have m : mask t x y ≤ 1 := sub_le_self _ n
  refine ⟨by unfold mask; linarith,m,?_⟩
  rcases le_total x 0 with h|h
  · simp [mask,max_eq_right h,max_eq_left (neg_nonneg.mpr h),sq_nonneg]
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  rcases le_total x (t^2) with z|z
  · linarith [mul_nonneg h hy,mul_le_mul_of_nonneg_right m h]
  have k : 1 ≤ max x 0/t^2 := (one_le_div (by positivity)).mpr (z.trans (le_max_left _ _))
  unfold mask
  rw [min_eq_left k]
  linarith only [mul_le_mul_of_nonneg_left (min_le_right 1 y) h,sq_nonneg t]

theorem twoMask {x y : ℝ} (ht : 0 < t) (ts : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1-t)* (mask t (2*x-η) y*(2*x-η)) + t*(mask t (x-η) y*(x-η)) ≤
    -((1-t)*max (η-2*x) 0+t*max (η-x) 0)+max (2*x-η) 0*y+t^2 := by
  have a := (strip (x:=2*x-η) ht hy).2.2
  have b := (strip (x:=x-η) ht hy).2.2
  rw [neg_sub] at a b
  have c := mul_le_mul_of_nonneg_right (max_le_max_left 0 (show x-η ≤ 2*x-η by linarith)) hy
  rw [max_comm 0,max_comm 0] at c
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ts),
    mul_le_mul_of_nonneg_left b ht.le,mul_le_mul_of_nonneg_left c ht.le]

theorem contradiction {F D U J P : ℝ} (ht : 0 < t) (ts : t ≤ 1)
    (response : F+(1-t)/t*D < 7*t+(1-t)/t*U)
    (estimate : U ≤ -J+P+t^2/2)
    (violations : 8*t+(1-t)/t*P < F+(1-t)/t*(D+J)) : False := by
  have e := mul_le_mul_of_nonneg_left estimate (div_nonneg (sub_nonneg.mpr ts) ht.le)
  have k : (1-t)/t*t^2 = (1-t)*t := by field_simp
  linarith only [e,k,response,violations,sq_nonneg t,ht]

theorem walsh {r q jointMass : ℝ} (h : |r| ≤ 1)
    (spectrum : 64+3*32*(1-r^2) ≤ 8*q) (cross : jointMass ≤ (1-|r|)/2) :
    jointMass ≤ 128/3*(q/32^2-1/128) := by
  have n := mul_nonneg (abs_nonneg r) (sub_nonneg.mpr h)
  rw [mul_sub,mul_one,←sq,sq_abs] at n
  linarith

theorem clebsch {ε m : ℝ} (e : ε < 3/13)
    (target : 61/25 ≤ (1+2*ε/3)*(1-m)+3*m) :
    (61/25-(1+2*ε/3))/(3-(1+2*ε/3)) ≤ m := by
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

end Joint
