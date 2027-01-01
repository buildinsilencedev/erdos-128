import Edit
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def payoff (G : Graph V) (β t : ℝ) (s : V → ℝ) (l : ℝ) (p : V → Prop) :=
  l/2-2*β-max (l-M (cut p s)) 0 + (1-t)/t*(Q G s-β)

theorem tuple (G : Graph V) (I : J → V → Prop) (hw : 0 ≤ w) (hm : M w = 1)
    (ht : 0 < t) (ts : t ≤ 1/4) (gap : Slots.B-β ≤ t^2) (be : β ≤ 1/8)
    (d : ℝ) (dp : 0 ≤ d) (one : ∑ _ : J, d = 1) :
    ∃ s l, Exchange.Half w s ∧ Low w (D G s) l ∧
      (∑ j, d*payoff G β t s l (I j)) - (1-t)/t*(∑ j, Q G (cut (I j) w)) ≤ 2*t/(1-t) := by
  let r := 1-t
  have rp : 0 < r := by unfold r; linarith
  let W : V ⊕ J → ℝ := Sum.elim (r • w) (fun _ => t*d)
  have wn : 0 ≤ W := by
    rintro (i|j)
    · exact mul_nonneg rp.le (hw i)
    exact mul_nonneg ht.le dp
  have wm : M W = 1 := by
    unfold M
    rw [Fintype.sum_sum_type]
    change M (r • w) + (∑ _ : J, t*d) = 1
    rw [Mscale,hm,← mul_sum,one]
    unfold r; ring
  obtain ⟨b,dom,y,yn,yl,ym,yq⟩ := Slots.attained (edited G I) wn wm
  have bb : b ≤ Slots.B := le_csSup Slots.bounded
    (show b ∈ Slots.Values from ⟨_,inferInstance,_,_,dom⟩)
  let u := r⁻¹ • (y ∘ Sum.inl)
  let z := y ∘ Sum.inr
  have un : 0 ≤ u := fun i => mul_nonneg (inv_nonneg.mpr rp.le) (yn _)
  have ul : u ≤ w := fun i => (inv_mul_le_iff₀ rp).mpr (yl (.inl i))
  have eq : y ∘ Sum.inl = r • u := by unfold u; rw [smul_inv_smul₀ rp.ne']
  have zn : 0 ≤ z := fun j => yn _
  have zu (j : J) : z j ≤ t*d := yl (.inr j)
  have mz : M z ≤ t := by
    apply le_trans (sum_le_sum (s:=univ) (fun j _ => zu j))
    rw [← mul_sum,one,mul_one]
  unfold M at ym
  rw [Fintype.sum_sum_type] at ym
  change M (y ∘ Sum.inl) + M z = 1/2 at ym
  rw [eq,Mscale] at ym
  let h := M u - 1/2
  have mass : r*h = t/2-M z := by unfold h; unfold r at *; linarith
  have small : r*|h| ≤ t/2 := by
    rw [← abs_of_pos rp,← abs_mul,mass]
    exact abs_le.mpr ⟨by linarith,by linarith [M0 zn]⟩
  obtain ⟨s,l,hs,hl,cost,cross⟩ := repair G hw hm un ul
  refine ⟨s,l,hs,hl,?_⟩
  let H j := max (l-M (cut (I j) s)) 0
  have step (j : J) : z j*l-t*(d*H j)-z j*|h| ≤ z j*M (cut (I j) u) := by
    have p := mul_le_mul_of_nonneg_left (cross (I j)) (show 0 ≤ z j from zn j)
    have f := mul_le_mul_of_nonneg_left (le_max_left (l-M (cut (I j) s)) 0) (show 0 ≤ z j from zn j)
    have g := mul_le_mul_of_nonneg_right (zu j) (show 0 ≤ H j from le_max_right _ _)
    unfold H h at *
    linarith
  have sum := sum_le_sum (s:=univ) (fun j _ => step j)
  simp only [sum_sub_distrib,← sum_mul,← mul_sum] at sum
  have ee : Q (edited G I) y = r^2*Q (old G I) u +
      r*(∑ j, z j*M (cut (I j) u)) := by
    rw [energy,eq,Qscale,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show cut (I j) (r • u) = r • cut (I j) u by funext i; simp [cut,mul_ite],Mscale]
    change z j * _ = _
    ring
  let C := ∑ j, Q G (cut (I j) w)
  let F := ∑ j, d*H j
  have loss : r^2*(3*h^2/2) + r*M z*|h| + t^2*β ≤ t^2 := by
    have q := pow_le_pow_left₀ (mul_nonneg rp.le (abs_nonneg h)) small 2
    rw [mul_pow,sq_abs] at q
    nlinarith only [q,mul_le_mul_of_nonneg_left be (sq_nonneg t),
      mul_le_mul_of_nonneg_left small ht.le,
      mul_le_mul_of_nonneg_right mz (mul_nonneg rp.le (abs_nonneg h))]
  have core : r*t*(l/2 - F) + r^2*(Q G s-C) ≤ β+2*t^2-t^2*β := by
    rw [show d * ∑ j, H j = F by unfold F; rw [mul_sum]] at sum
    change M z*l-t*F-M z*|h| ≤ _ at sum
    have bnd : Q G s+l*h-3*h^2/2-C ≤ Q (old G I) u :=
      (sub_le_sub cost (le_refl C)).trans (conflict G I un ul)
    linarith only [mul_le_mul_of_nonneg_left bnd (sq_nonneg r),
      mul_le_mul_of_nonneg_left sum rp.le,congrArg (fun a => r*l*a) mass,
      loss,ee,yq,bb,gap]
  have av : (∑ j, d*payoff G β t s l (I j)) =
      l/2-2*β-F+r/t*(Q G s-β) := by
    simp only [payoff,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,one,one_mul,F,H,r]
  rw [av]
  change _ - r/t*C ≤ 2*t/r
  apply (mul_le_mul_iff_right₀ (mul_pos rp ht)).mp
  convert (show r*t*(l/2-F)+r^2*(Q G s-C) - (β-t^2*β) ≤ 2*t^2 by linarith only [core]) using 1
  · field_simp
    unfold r
    ring
  · field_simp

end Pressure
