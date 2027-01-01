import Average
import Greedy
noncomputable section
namespace PivotIX
open Finset Classical

variable {V I : Type} [Fintype V] [Fintype I]

theorem pivots (N : I → V → Prop) (core : V → I) (s : V → ℝ)
    (b : ∀ i,0 ≤ s i ∧ s i ≤ 1) (k l : ℕ) (a : ℝ) (p : 0 < a)
    (sq : (k+1 : ℝ)*a^2=1) :
    ∃ T : Finset I, T.card ≤ k+l ∧
      (∑ v,proj (bits N T) s v)=∑ v,s v ∧
      (∀ i, |corr s (proj (bits N T) s) (N i)| ≤ Fintype.card V*a/4) ∧
      (∑ i ∈ missed N T, (((missed N T).filter (N (core i))).card : ℝ))/2 ≤
        (Fintype.card V : ℝ)^2/(2*(l+1 : ℝ)) := by
  obtain ⟨S,c,d⟩ := cover N l
  obtain ⟨T,h,u,v⟩ := refineBound N S s b k a p sq
  refine ⟨T,by omega,quota _ _,v,edgesBound (fun i => N (core i)) _ _ ?_⟩
  intro i
  apply le_trans _ (d (core i))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨e,f⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun q hq =>
    (mem_filter.mp e).2 q (h hq)⟩,f⟩

theorem dualGap (P M T U L W H B J R β γ : ℝ)
    (pos : 0 < γ) (nonneg : 0 ≤ β)
    (first : P ≤ U+H ∧ U+H ≤ P+B+2*H)
    (second : L-H ≤ M ∧ M ≤ L-H+B+2*H)
    (tail : W-R ≤ T ∧ T ≤ W-R+J+2*R) :
    (P-β*M)/γ-T ≤ (U-β*L+(1+β)*H)/γ-W+R ∧
    (U-β*L+(1+β)*H)/γ-W+R ≤
      (P-β*M)/γ-T+2*((1+β)/γ*(B/2+H)+J/2+R) := by
  constructor
  · field_simp
    linarith only [first.1,mul_le_mul_of_nonneg_left second.1 nonneg,
      mul_le_mul_of_nonneg_left tail.1 pos.le]
  field_simp
  linarith only [first.2,mul_le_mul_of_nonneg_left second.2 nonneg,
    mul_le_mul_of_nonneg_left tail.2 pos.le]

theorem defect (r D q p u ζ ε : ℝ) (rp : 0 ≤ r) (ru : r ≤ 2/3)
    (qp : 1/6 < q) (dn : 0 ≤ D) (slack : p-u < 3*ζ)
    (bound : p*ε ≤ r*D/q+2*(1/24)*r*(p-u)) :
    p*ε+124*D ≤ 128*D+r*ζ/4 := by
  have a : r*D/q ≤ 4*D := (div_le_iff₀ (by linarith : 0 < q)).mpr
    (by nlinarith [mul_nonneg (show 0 ≤ 4*q-r by linarith) dn])
  linarith only [a,bound,mul_le_mul_of_nonneg_left slack.le rp]

end PivotIX
