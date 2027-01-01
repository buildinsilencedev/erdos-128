import Cubic
import Obstruction
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace Pooling
open Finset Classical
variable {I S : Type} [Fintype I] [Fintype S]

theorem concentrate (w K J Z : I → ℝ) (A : I → Prop) [DecidablePred A]
    (n : ∀ i, 0 ≤ w i) (onA : ∀ i, A i → K i=0 ∧ 0 ≤ Z i)
    {m c Δ : ℝ} (mp : 0 < m) (cp : 0 < c)
    (size : (∑ i,if A i then w i else 0) ≤ m)
    (lower : c/16*avg w (fun i => |K i-J i|^3+(if A i then |J i-Z i|^3 else 0)) < Δ) :
    c/64*(∑ i,if A i then w i*Z i else 0)^3 < Δ*m^2 := by
  let v := fun i => if A i then w i else 0
  have h := holder v (fun i => |Z i|) (fun i => by unfold v; split; exact n i; exact le_rfl)
    (fun _ => abs_nonneg _) m mp size
  have e : avg v (fun i => |Z i|)=(∑ i,if A i then w i*Z i else 0) := by
    apply sum_congr rfl
    intro i _
    by_cases a : A i
    · simp [v,a,abs_of_nonneg (onA i a).2]
    simp [v,a]
  rw [e] at h
  have q : avg v (fun i => |Z i|^3) ≤
      4*avg w (fun i => |K i-J i|^3+(if A i then |J i-Z i|^3 else 0)) := by
    unfold avg
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases a : A i
    · have b := bridge (K i-J i) (J i-Z i)
      rw [sub_add_sub_cancel,(onA i a).1,zero_sub,abs_neg] at b
      simp only [zero_sub,abs_neg] at b
      simp only [v,a,ite_true,(onA i a).1,zero_sub,abs_neg]
      linarith only [mul_le_mul_of_nonneg_left b (n i)]
    simp only [v,a,ite_false,zero_mul,add_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (n i) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h cp.le,
    mul_le_mul_of_nonneg_left q (show 0 ≤ c*m^2 by positivity),
    mul_lt_mul_of_pos_right lower (sq_pos_of_pos mp)]

theorem integrated (w r s C : I → ℝ) {σ θ Δ : ℝ} (n : ∀ i, 0 ≤ w i)
    (sp : 0 ≤ σ) (tp : 0 ≤ θ)
    (old : ∀ i, 0 < r i ∧ r i ≤ 1) (new : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (contact : ∀ i, r i < 1 → C i=θ*slope σ (r i))
    (trial : Δ ≤ avg w (fun i => ((1-s i^2)-(1-r i^2))*C i-θ*(charge σ (s i)-charge σ (r i)))/2) :
    Δ ≤ avg w (fun i => if r i=1 then (1-s i^2)*max (C i-θ) 0 else 0)/2 -
      θ*σ/8*avg w (fun i => ((1-s i^2)-(1-r i^2))^2) := by
  have b := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (upper sp tp (old i).1 (old i).2 (new i).1 (new i).2 (contact i)) (n i))
  unfold avg at *
  have eq (i) : w i*(θ*σ/4*((1-s i^2)-(1-r i^2))^2) =
      θ*σ/4*(w i*((1-s i^2)-(1-r i^2))^2) := mul_left_comm _ _ _
  simp only [mul_sub,eq,sum_sub_distrib,←mul_sum] at b trial ⊢
  linarith

theorem theoremA (w r s J C : I → ℝ) {σ θ Δ : ℝ} (n : ∀ i, 0 ≤ w i)
    (mass : ∑ i,w i=1) (sp : 0 < σ) (tp : 0 < θ) (cap : ∀ i, C i ≤ 1)
    (old : ∀ i, 0 < r i ∧ r i ≤ 1) (new : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (contact : ∀ i, r i < 1 → C i=θ*slope σ (r i))
    (trial : Δ ≤ avg w (fun i => ((1-s i^2)-(1-r i^2))*C i-θ*(charge σ (s i)-charge σ (r i)))/2)
    (lower : θ*σ/16*avg w (fun i => |1-r i^2-J i|^3+
      (if r i=1 ∧ s i<1 then |J i-(1-s i^2)|^3 else 0)) < Δ) :
    let D := avg w (fun i => ((1-s i^2)-(1-r i^2))^2)
    let N := ∑ i,if r i=1 ∧ s i<1 then w i*(1-s i^2) else 0
    θ*σ*D/4 < N ∧ (θ*σ)^4*D^3/4096 < Δ := by
  have z (i) : 0 ≤ 1-s i^2 := by nlinarith [(new i).1,(new i).2]
  have l := concentrate w (fun i => 1-r i^2) J (fun i => 1-s i^2) (fun i => r i=1 ∧ s i<1)
    n (fun i h => ⟨by simp [h.1],z i⟩) (m:=1) zero_lt_one (mul_pos tp sp)
    (by rw [←mass]; apply sum_le_sum; intro i _; split; exact le_rfl; exact n i) lower
  rw [one_pow,mul_one] at l
  have b := integrated w r s C n sp.le tp.le old new contact trial
  have e : avg w (fun i => if r i=1 then (1-s i^2)*max (C i-θ) 0 else 0) ≤
      ∑ i,if r i=1 ∧ s i<1 then w i*(1-s i^2) else 0 := by
    apply sum_le_sum
    intro i _
    by_cases h : r i=1
    · rcases (new i).2.eq_or_lt with a|a
      · simp [a]
      simp only [h,a,and_self,ite_true]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (z i)
        (max_le (by linarith [cap i]) zero_le_one)) (n i)
    simp [h]
  apply floorBound (mul_pos tp sp) (sum_nonneg fun i _ => mul_nonneg (n i) (sq_nonneg _)) l
  · unfold avg at b e; linarith only [b,e]
  exact sum_nonneg fun i _ => by split; exact mul_nonneg (n i) (z i); exact le_rfl

end Pooling
