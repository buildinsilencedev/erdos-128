import Segment
import Payment
import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

open BlockGate Exchange
variable {I : Type} [Fintype I]

theorem classRound (D : I → I → ℝ) (sym : ∀ i j,D i j=D j i)
    (diag : ∀ i,D i i=0) (nn : ∀ i j,0 ≤ D i j)
    (c w s : I → ℝ) (b : Box w s) (z : I) (e : ℝ) (n : 0 ≤ e) :
    ∃ y, Box w y ∧ (∑ i,y i)=(∑ i,s i) ∧ (free w y).card ≤ 1 ∧
      cost D c y+e*(y z/w z) ≤ cost D c s+e*(s z/w z)^2+e/4 := by
  let a := fun i => c i+(if i=z then e/w z else 0)
  have eq (v : I → ℝ) : cost D a v=cost D c v+e*(v z/w z) := by
    simp [cost,dot,a,mul_add,sum_add_distrib,mul_ite]
    ring
  obtain ⟨y,h,t,f,p⟩ := reduce sym diag nn a w s b
  rw [eq,eq] at p
  exact ⟨y,h,t,f,by linarith only [p,surcharge e (s z/w z) n]⟩

theorem twoEndpoints {x y p q : I → ℝ} {h l r t L : ℝ}
    (b : feasible x y (h-t)) (u v : ℝ) (tn : 0 ≤ t) (tu : t ≤ 1)
    (drop : l-r ≤ L) (nn : 0 ≤ L) :
    min (u+dual x p l h) (v+dual x q r (h-1)) ≤
    (1-t)*(u+∑ i,y i*p i)+t*(v+∑ i,y i*q i)+L/4 := by
  by_contra! a
  obtain ⟨e,f⟩ := lt_min_iff.mp a
  exact (lt_irrefl _) (segment b u v tn tu drop nn e f)

theorem integralQuota (k b m : ℕ) (t : ℝ) (p : 0<t) (u : t<1)
    (lo : 0 ≤ (b : ℝ)-k-t) (hi : (b : ℝ)-k-t ≤ m) :
    k+1 ≤ b ∧ b ≤ m+k := by
  have a : (k : ℝ)<b := by linarith
  have c : (b : ℝ)<m+(k : ℝ)+1 := by linarith
  have x : k < b := by exact_mod_cast a
  have y : b < m+k+1 := by exact_mod_cast c
  omega

end PivotIX
