import Project
import Exchange
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

open Exchange

def tilt (w s t : V → ℝ) := fun i => w i*(s i+t i)
def score (A : V → V → ℝ) (w s : V → ℝ) := 1-8*Q A (w*s)
def jump (A : V → V → ℝ) (r : ℝ) (i j : V) := -A i j/r

theorem normalized (w s t : V → ℝ) (hw : Law w) (hs : half w s) (ht : half w t) :
    Law (tilt w s t) ∧ ∀ i,tilt w s t i ≤ 2*w i := by
  refine ⟨⟨fun i => mul_nonneg (hw.1 i) (add_nonneg (hs.1 i).1 (ht.1 i).1),?_⟩,?_⟩
  · simp only [tilt,mul_add,sum_add_distrib,hs.2,ht.2]; norm_num
  intro i
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [(hs.1 i).2,(ht.1 i).2]) (hw.1 i)

theorem scorePos (A : V → V → ℝ) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (w t : V → ℝ) (hw : Law w) (ht : half w t) : 0 ≤ score A w t := by
  have n (i) : 0 ≤ (w*t) i := mul_nonneg (hw.1 i) (ht.1 i).1
  have e (i) : deg A (w*t) i ≤ 1/2 := by
    rw [←ht.2]
    exact sum_le_sum fun j _ => mul_le_of_le_one_left (n j) (by rcases bin i j with u|u <;> simp [u])
  have z := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (e i) (n i)
  rw [←sum_mul,show ∑ i,(w*t) i=1/2 from ht.2] at z
  unfold score Q B dot
  linarith

theorem linear (A : V → V → ℝ) (sym : ∀ i j,A i j=A j i) (w s t : V → ℝ) :
    (∑ i,tilt w s t i*(deg A (w*t) i-deg A (w*s) i))*4 =
      score A w s-score A w t := by
  have h := Exchange.symm sym (w*s) (w*t)
  unfold score Q B dot
  unfold B dot at h
  simp only [tilt,mul_add,mul_sub,add_mul,sum_add_distrib,sum_sub_distrib,Pi.mul_apply] at h ⊢
  linarith

theorem pivot (A : V → V → ℝ) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (w s f t u : V → ℝ) (hw : Law w) (ht : half w t) (hu : half w u)
    (b : ℝ) (e : ∀ i,t i=clip (f i+b)) (r : ℝ) (p : 0<r) (i : V) :
    4*r*val w s (f+jump A r i) u ≤ 4*r*val w s f t-
      4*(deg A (w*t) i-deg A (w*s) i)+1/(2*r) := by
  have a := change w s f t u (jump A r i) hw ht hu b e (-(1/2)/r)
  have v (j) : (jump A r i j- -(1/2)/r)^2=(1/2/r)^2 := by
    unfold jump
    rcases bin i j with l|l <;> rw [l] <;> ring
  have l (j) : w j*(jump A r i j*(t j-s j))=
      -(A i j*(w*t) j-A i j*(w*s) j)/r := by simp only [jump,Pi.mul_apply]; ring
  simp only [v,l,←sum_mul,hw.2,←sum_div,sum_neg_distrib,sum_sub_distrib] at a
  unfold deg
  have m := mul_le_mul_of_nonneg_left a p.le
  field_simp at m ⊢
  linarith

end MomentX
