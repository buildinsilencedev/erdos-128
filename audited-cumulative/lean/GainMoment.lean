import Sandwich
import Signs
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

theorem trial52 {A : V → V → ℝ} (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (diag : ∀ i,A i i=0)
    (W : V → ℝ) (hw : MomentX.Law W) (x : V → ℝ) (v : legal W x)
    (R : ℕ) (r : 2 ≤ R) :
    (max 0 (1-B A x x-1/(R : ℝ)))^(R^3)/2^(R^2-1) ≤ MomentX.Z A W hw R := by
  obtain ⟨β,_,u,h⟩ := MomentX.unconditional A sym bin diag W hw
  have a := u (fun i => x i/2) ⟨fun i => ⟨by linarith [(v.2 i).1],by linarith [(v.2 i).2]⟩,
    by rw [←sum_div,v.1]⟩
  have e : Exchange.Q A (fun i => x i/2)=B A x x/8 := by
    unfold Exchange.Q Exchange.B Exchange.dot Exchange.deg B T
    simp only [←mul_div_assoc,←sum_div,div_mul_eq_mul_div]
    ring
  rw [e] at a
  apply le_trans _ (h R r).1
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (by linarith)) _) (by positivity)

theorem gain52 {A : V → V → ℝ} (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (diag : ∀ i,A i i=0)
    (W : V → ℝ) (hw : MomentX.Law W) (G : ℝ)
    {I : Type} [Fintype I] (h : I → V → ℝ) (a : I → ℝ)
    (n : ∀ i,0 ≤ a i) (m : ∑ i,a i=1)
    (zero : ∀ i,∑ j,h i j=0) (cap : ∀ i j,|h i j| ≤ W j)
    (g : ∑ i,a i*B A (h i) (h i) ≤ -G)
    (R : ℕ) (r : 2 ≤ R) :
    (max 0 (1-B A W W+G-1/(R : ℝ)))^(R^3)/2^(R^2-1) ≤ MomentX.Z A W hw R := by
  have b : ∃ i,B A (h i) (h i) ≤ -G := by
    by_contra! z
    obtain ⟨i,p⟩ : ∃ i,0<a i := by
      by_contra! f
      have := sum_nonpos (s:=univ) fun i _ => f i
      linarith
    have e := sum_lt_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (z j).le (n j))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (z i) p⟩
    rw [←sum_mul,m] at e
    linarith
  obtain ⟨i,t⟩ := b
  have y := guards (r:=0) hw.2 (by simp) (zero i)
    (fun j => by simpa using sub_nonneg.mpr (cap i j))
  rw [add_zero] at y
  have z := plus sym W (-h i)
  rw [←sub_eq_add_neg,show B A (-h i) (-h i)=B A (h i) (h i) by simp [B,T,sum_neg_distrib],
    show B A W (-h i)= -B A W (h i) by simp [B,T,sum_neg_distrib]] at z
  obtain ⟨x,v,e⟩ : ∃ x,legal W x ∧ B A x x ≤ B A W W-G := by
    rcases le_total 0 (B A W (h i)) with d|d
    · exact ⟨_,y.2,by linarith⟩
    exact ⟨_,y.1,by rw [plus sym]; linarith⟩
  apply le_trans _ (trial52 sym bin diag W hw x v R r)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (by linarith)) _) (by positivity)

theorem obstruction57 (d t : ℝ) (l : 11/50 ≤ d) (u : d ≤ 1/2) (p : 0 ≤ t) :
    1/50 < d/8-d^2*(2-d)*(1-t)/12 := by
  have f := mul_nonneg (mul_nonneg (sq_nonneg d) (show 0 ≤ 2-d by linarith)) p
  have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u))
    (show 0 ≤ 2-11/50-1/2-d by linarith)
  linarith only [e,f,l,u]

end CenterXI
