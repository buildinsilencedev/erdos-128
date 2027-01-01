import Mathlib.Algebra.BigOperators.Field
import ConeLaw
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

variable {p : S → ℝ}

theorem diff (p f g : S → ℝ) : mean p (fun s => f s-g s) = mean p f-mean p g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem constMean (hp : Law p) (c : ℝ) : mean p (fun _ => c)=c := by
  rw [mean,←sum_mul,hp.2,one_mul]

theorem scaled (p : S → ℝ) (c : ℝ) (f : S → ℝ) :
    mean p (fun s => c*f s)=c*mean p f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem exchangeSum (p : S → ℝ) (f : S → V → ℝ) :
    mean p (fun s => ∑ i, f s i) = ∑ i, mean p (fun s => f s i) := by
  simp only [mean,mul_sum]; rw [sum_comm]

omit [Fintype V] in
theorem common [Nonempty S] {D F E : Type} (A : D → S → ℝ)
    (R : V → S → ℝ) (B : F → S → ℝ) (X : E → S → ℝ)
    (k : E → ℝ) (up down : E → Prop)
    (mix : ∀ (u : Finset D) (z : u → ℝ), (∀ i, 0 ≤ z i) →
      ∃ s, ∑ i, z i*A i.val s ≤ 0)
    (rows : ∀ i j, ∃ d, A d = fun s => R i s-R j s)
    (ins : ∀ i f, ∃ d, A d = fun s => R i s-B f s)
    (inc : ∀ e, up e → ∃ d, A d = fun s => X e s-k e)
    (dec : ∀ e, down e → ∃ d, A d = fun s => k e-X e s) :
    ∃ p, Law p ∧ (∀ i j, mean p (R i)=mean p (R j)) ∧
      (∀ i f, mean p (R i) ≤ mean p (B f)) ∧
      (∀ e, up e → mean p (X e) ≤ k e) ∧ (∀ e, down e → k e ≤ mean p (X e)) := by
  obtain ⟨p,h,z⟩ := separate A mix
  have le (f g : S → ℝ) (e : ∃ d, A d = fun s => f s-g s) : mean p f ≤ mean p g := by
    obtain ⟨d,r⟩ := e
    have t := z d
    rw [r,diff] at t
    exact sub_nonpos.mp t
  refine ⟨p,h,fun i j => le_antisymm (le _ _ (rows i j)) (le _ _ (rows j i)),
    fun i f => le _ _ (ins i f),fun e u => ?_,fun e u => ?_⟩
  · rw [←constMean h (k e)]
    exact le _ _ (inc e u)
  rw [←constMean h (k e)]
  exact le _ _ (dec e u)

theorem contact (w : V → ℝ) (hw : Law w) (hp : Law p) (R : V → S → ℝ) (l : S → ℝ)
    (b t m : ℝ) (rows : ∀ i j, mean p (R i)=mean p (R j))
    (sum : ∀ s, (∑ i, w i * R i s)=l s/2-2*b+t*m) (i : V) :
    mean p (R i)=mean p l/2-2*b+t*m := by
  have e := exchangeSum p (fun s j => w j*R j s)
  simp only [sum,scaled,rows _ i,←sum_mul,hw.2,one_mul] at e
  rw [←e]
  unfold mean
  simp only [mul_add,mul_sub,←mul_div_assoc,sum_add_distrib,sum_sub_distrib,←sum_div,
    ←sum_mul,hp.2,one_mul]

theorem marginal (w K g : V → ℝ) (x : S → V → ℝ) (l u : S → ℝ)
    (b t m d : ℝ)
    (sat : ∀ s, max (l s-∑ j,K j*(w j*x s j)) 0 = u s*(l s-∑ j,K j*(w j*x s j)))
    (row : mean p (fun s => max (l s-∑ j,K j*(w j*x s j)) 0)+(∑ j,w j*g j)
      = mean p l/2-2*b+t*(m-d)) :
    (∑ j,w j*(K j*mean p (fun s => u s*x s j)-g j)) =
      2*b+mean p (fun s => l s*(u s-1/2))+t*(d-m) := by
  have eq (s) : max (l s-∑ j,K j*(w j*x s j)) 0 =
      (l s*(u s-1/2)+l s/2)-∑ j,w j*(K j*(u s*x s j)) := by
    rw [sat,mul_sub,mul_sum]
    congr 1
    · ring
    exact sum_congr rfl fun _ _ => by ring
  simp only [eq,diff,exchangeSum,scaled] at row
  have a : mean p (fun s => l s*(u s-1/2)+l s/2) =
      mean p (fun s => l s*(u s-1/2))+mean p l/2 := by
    simp [mean,mul_add,sum_add_distrib,←mul_div_assoc,←sum_div]
  rw [a] at row
  simp only [mul_sub,sum_sub_distrib] at row ⊢
  linarith only [row,a]

end ExactLaw
