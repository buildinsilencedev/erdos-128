import Correction
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def edge (w F : V → V → ℝ) := (∑ i,∑ j,w i j*F i j)/2
def lap (w : V → V → ℝ) (f : V → ℝ) (i : V) := ∑ j,w i j*(f i-f j)

theorem dirichlet (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i) (f h : V → ℝ) :
    edge w (fun i j => (f i-f j)*(h i-h j))=∑ i,lap w f i*h i := by
  have e : (∑ i,∑ j,w i j*(f i-f j)*h j)= -(∑ i,lap w f i*h i) := by
    unfold lap
    simp only [sum_mul,←sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]; ring
  have a (i j) : w i j*((f i-f j)*(h i-h j))=w i j*(f i-f j)*h i-w i j*(f i-f j)*h j := by ring
  unfold edge
  simp only [a,sum_sub_distrib]
  rw [e]
  simp only [lap,sum_mul]
  ring

theorem ordered (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i) (f : V → ℝ) :
    edge w (fun i j => f i+f j)=∑ i,(∑ j,w i j)*f i := by
  have e : (∑ i,∑ j,w i j*f j)=∑ i,∑ j,w i j*f i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  unfold edge
  simp only [mul_add,sum_add_distrib,sum_mul]
  rw [e]
  ring

theorem edgeNorm (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i)
    (d : V → ℝ) :
    edge w (fun i j => d i+d j-(d i-d j)^2)=
      (∑ i,(∑ j,w i j)*d i)-(∑ i,lap w d i*d i) := by
  rw [←ordered w sym,←dirichlet w sym]
  simp only [edge,pow_two,mul_sub,sum_sub_distrib]
  ring

theorem edgeEnergy (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i)
    (d t : V → ℝ) (cross : V → V → ℝ) (r : ℝ) :
    edge w (fun i j => 2*cross i j+2*(d i-d j)*(t i-t j)-r*(d i-d j)^2)=
      2*edge w cross+2*(∑ i,lap w d i*t i)-r*(∑ i,lap w d i*d i) := by
  rw [←dirichlet w sym,←dirichlet w sym]
  have e (i j) : w i j*(2*cross i j+2*(d i-d j)*(t i-t j)-r*(d i-d j)^2)=
      2*(w i j*cross i j)+2*(w i j*((d i-d j)*(t i-t j)))-r*(w i j*((d i-d j)*(d i-d j))) := by ring
  simp only [edge,e,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring

theorem correctionIdentity (L g vw ww bw : ℝ) :
    (L+g)^2*vw-2*(L+g)*ww+bw+g*ww =
    (L+g)*((L+g)*vw-ww)-(L*ww-bw) := by ring

theorem centeredList {I : Type} [Fintype I] (A : V → V → ℝ) (π : V → ℝ)
    (a : I → ℝ) (y : I → V → ℝ) (p : ∀ i,0 ≤ a i) 
    (h : ∀ i, (∑ j,y i j)=0 ∧ ∀ j,|y i j| ≤ 2*π j)
    (r : c < B A π π)
    (n : (B A π π)^3 ≤ (∑ i,a i*norm π (y i)))
    (z : 0 ≤ ∑ i,a i*(-B A (y i) (y i)-(B A π π-c)*norm π (y i))) :
    ∃ i, (∑ j,y i j)=0 ∧ 0 < norm π (y i) ∧
      (B A π π-c)*norm π (y i) ≤ -B A (y i) (y i) := by
  have e : 0 < (B A π π)^3 := pow_pos (lt_trans (by norm_num [c]) r) _
  have l : ∃ i,0 < a i*norm π (y i) := by
    by_contra! no
    exact (not_lt.mpr (sum_nonpos fun i _ => no i)) (e.trans_le n)
  by_contra! bad
  obtain ⟨i,u⟩ := l
  have ip := pos_of_mul_pos_right u (p i)
  have ap := pos_of_mul_pos_left u ip.le
  have b (j) (t : 0 < norm π (y j)) := bad j (h j).1 t
  have q (j) : a j*(-B A (y j) (y j)-(B A π π-c)*norm π (y j)) ≤ 0 := by
    by_cases tj : 0 < norm π (y j)
    · exact mul_nonpos_of_nonneg_of_nonpos (p j) (sub_nonpos.mpr (b j tj).le)
    have eq : y j=0 := by
      funext v
      have nn (k) := (abs_nonneg _).trans ((h j).2 k)
      have np (k) : 0 ≤ π k := by linarith [nn k]
      by_cases g : 0 < π v
      · have s := single_le_sum (s:=univ) (f:=fun k => y j k^2/π k)
          (fun k _ => div_nonneg (sq_nonneg _) (np k)) (mem_univ v)
        by_contra ne
        exact tj ((div_pos (sq_pos_of_ne_zero ne) g).trans_le s)
      change y j v=0
      exact abs_nonpos_iff.mp (by linarith [(h j).2 v])
    simp [eq,norm,B]
  exact (not_lt.mpr z) (sum_neg' (fun j _ => q j)
    ⟨i,mem_univ _,mul_neg_of_pos_of_neg ap (sub_neg.mpr (b i ip))⟩)

end CenterXI
