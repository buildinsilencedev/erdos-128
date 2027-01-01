import Prefix
import Corners
noncomputable section
namespace BlockGate
open Finset Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

open Exchange
def cost (D : V → V → ℝ) (c s : V → ℝ) := Q D s+dot s c

theorem moveCost {D : V → V → ℝ} (sym : ∀ i j, D i j=D j i) (diag : ∀ i,D i i=0)
    (c s : V → ℝ) (i j : V) (u : ℝ) :
    cost D c (move s i j u)-cost D c s =
      u*((deg D s i+c i)-(deg D s j+c j))-u^2*D i j := by
  have eq : dot (move s i j u) c = dot s c+u*(c i-c j) := by
    simp [dot,move,add_mul,sum_add_distrib,mul_assoc,←mul_sum,sub_mul,sum_sub_distrib,ite_mul]
  unfold cost
  rw [eq]
  linarith only [transfer sym diag s i j u]

theorem reduce {D : V → V → ℝ} (sym : ∀ i j, D i j=D j i) (diag : ∀ i,D i i=0)
    (n : ∀ i j,0 ≤ D i j) (c w : V → ℝ) (s : V → ℝ) (b : Box w s) :
    ∃ y, Box w y ∧ (∑ i,y i)=(∑ i,s i) ∧ (free w y).card ≤ 1 ∧ cost D c y ≤ cost D c s := by
  by_cases e : (free w s).card ≤ 1
  · exact ⟨s,b,rfl,e,le_rfl⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge e)
  obtain ⟨i,hi,j,hj,ne,l⟩ : ∃ i ∈ free w s, ∃ j ∈ free w s, i ≠ j ∧
      deg D s i+c i ≤ deg D s j+c j := by
    rcases le_total (deg D s i+c i) (deg D s j+c j) with a|a
    · exact ⟨i,hi,j,hj,ne,a⟩
    exact ⟨j,hj,i,hi,ne.symm,a⟩
  obtain ⟨p,f,k⟩ := endpoint b hi hj ne
  obtain ⟨y,u,m,g,h⟩ := reduce sym diag n c w _ f.1
  refine ⟨y,u,m.trans f.2.1,g,h.trans (sub_nonpos.mp ?_)⟩
  rw [moveCost sym diag]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr l)).trans
    (mul_nonneg (sq_nonneg _) (n i j)))
termination_by (free w s).card
decreasing_by assumption

theorem interpolate {x y p q : I → ℝ} {h d l r t : ℝ}
    (b : feasible x y (h-t*d)) (u v : ℝ) (tn : 0 ≤ t) (tu : t ≤ 1) :
    (1-t)*(u+dual x p l h)+t*(v+dual x q r (h-d))-t*(1-t)*d*(l-r) ≤
    (1-t)*(u+∑ i,y i*p i)+t*(v+∑ i,y i*q i) := by
  have a := support b p l
  have c := support b q r
  unfold dual at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr tu),
    mul_le_mul_of_nonneg_left c tn]

theorem loss {t d l r D : ℝ} (tn : 0 ≤ t) (tu : t ≤ 1)
    (dn : 0 ≤ d) (drop : l-r ≤ D) (nn : 0 ≤ D) :
    t*(1-t)*d*(l-r) ≤ d*D/4 := by
  have a := mul_nonneg (mul_nonneg tn (sub_nonneg.mpr tu)) dn
  linarith only [mul_le_mul_of_nonneg_left drop a,
    mul_nonneg (sq_nonneg (t-1/2)) (mul_nonneg dn nn)]

theorem segment {x y p q : I → ℝ} {h l r t B D : ℝ}
    (b : feasible x y (h-t)) (u v : ℝ) (tn : 0 ≤ t) (tu : t ≤ 1)
    (drop : l-r ≤ D) (nn : 0 ≤ D)
    (left : B+D/4 < u+dual x p l h) (right : B+D/4 < v+dual x q r (h-1)) :
    B < (1-t)*(u+∑ i,y i*p i)+t*(v+∑ i,y i*q i) := by
  have e := interpolate (d:=1) (l:=l) (r:=r) (x:=x) (y:=y) (h:=h) (p:=p) (q:=q)
    (by simpa using b) u v tn tu
  have f := loss tn tu (d:=1) zero_le_one drop nn
  rcases tn.eq_or_lt with g|g
  · subst t; linarith
  linarith only [e,f,mul_lt_mul_of_pos_left right g,
    mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr tu)]

end BlockGate
