import Sandwich
import Mathlib.Algebra.Order.Archimedean.Real.Basic
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

open Exchange

def test (A : V → V → ℝ) (w : V → ℝ) (hw : Law w) :=
  ∀ N : ℕ,∃ R : ℕ,N ≤ R ∧ 2 ≤ R ∧
    (21/25-1/(R : ℝ))^(R^3)/2^(R^2-1) ≤ Z A w hw R

theorem separate (h : ℝ) (p : 0 ≤ h) (R : ℕ) (r : 2 ≤ R)
    (big : 2 < (R : ℝ)*(21/25-h)) :
    h^(R^3) < (21/25-1/(R : ℝ))^(R^3)/2^(R^2-1) := by
  have rp : (0 : ℝ)<R := by exact_mod_cast (by omega : 0<R)
  have rr : (2 : ℝ) ≤ R := by exact_mod_cast r
  let x := 21/25-1/(R : ℝ)
  have xp : 0 < x := by unfold x; field_simp; linarith
  have e : (R : ℝ)*(x-h)>1 := by
    unfold x
    rw [mul_sub,mul_sub,mul_one_div_cancel rp.ne']
    linarith
  have b : 2*h^R < x^R := by
    rcases p.eq_or_lt with z|z
    · rw [←z,zero_pow (by omega : R ≠ 0),mul_zero]; exact pow_pos xp _
    have n : R-1+1=R := by omega
    have a := tangent x h xp.le p (R-1)
    rw [n,←Nat.cast_add_one,n] at a
    have t : h < 1 := by
      by_contra! u
      nlinarith [mul_nonneg rp.le (sub_nonneg.mpr u)]
    have f := mul_lt_mul_of_pos_left (t.trans e) (pow_pos z (R-1))
    have g : h^R=h^(R-1)*h := by rw [←pow_succ,n]
    linarith only [g,f,a]
  have a := pow_lt_pow_left₀ b (by positivity) (show R^2≠0 by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,show R*R^2=R^3 by ring] at a
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le (R^2) 1)) (pow_nonneg p _)) a

theorem criterion (A : V → V → ℝ) (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (diag : ∀ i,A i i=0)
    (w : V → ℝ) (hw : Law w) :
    test A w hw ↔ ∃ y,Half w y ∧ Q A y ≤ 1/50 := by
  obtain ⟨β,⟨y,hy,hb⟩,u,m⟩ := unconditional A sym bin diag w hw
  constructor
  · intro z
    refine ⟨y,hy,?_⟩
    rw [hb]
    by_contra! bad
    have p : 0 < 21/25-(1-8*β) := by linarith
    obtain ⟨N,t⟩ := exists_nat_gt (2/(21/25-(1-8*β)))
    obtain ⟨R,c,r,b⟩ := z N
    have l : (N : ℝ) ≤ R := by exact_mod_cast c
    have hp : 0 ≤ 1-8*β := by
      obtain ⟨s,hs,e⟩ := toSelector hy
      rw [←hb,←e]
      exact scorePos A bin w s hw hs
    exact (not_lt.mpr (b.trans (m R r).2)) (separate _ hp _ r ((div_lt_iff₀ p).mp (t.trans_le l)))
  rintro ⟨v,hv,e⟩ N
  let R := max N 2
  have r : 2 ≤ R := le_max_right _ _
  refine ⟨R,le_max_left _ _,r,le_trans ?_ (m R r).1⟩
  have t : (2:ℝ) ≤ R := by exact_mod_cast r
  have p : 0 < (R : ℝ) := by linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀
  · field_simp; linarith
  exact le_trans (by linarith [u v hv] : _ ≤ 1-8*β-1/(R : ℝ)) (le_max_right _ _)

end MomentX
