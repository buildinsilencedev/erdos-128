import Squares
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def bit (x : Bool) : ℝ := x.toNat
def walk2 (p : V → ℝ) (A : V → V → Bool) := μ p fun i => μ p fun j => μ p fun k =>
  bit (A i j)*bit (A j k)
def walk3 (p : V → ℝ) (A : V → V → Bool) := μ p fun i => μ p fun j => μ p fun k =>
  μ p fun u => bit (A i j)*bit (A j k)*bit (A k u)
def cycle4 (p : V → ℝ) (A : V → V → Bool) := μ p fun i => μ p fun j => μ p fun k =>
  μ p fun u => bit (A i j)*bit (A j k)*bit (A k u)*bit (A i u)

theorem baseReal (a b c d e f g h i j : Bool) :
    (base a b c d e f g h i j : ℝ) =
    1000000000000*(bit a*bit e*bit h*bit c) -
    1000000000000*(bit a*bit e*bit h) +158400000000*(bit a*bit e) := by
  cases a <;> cases e <;> cases h <;> cases c <;> norm_num [base,bit]

theorem factorμ (p : V → ℝ) (r : ℝ) (f : V → ℝ) :
    μ p (fun i => r*f i)=r*μ p f := by
  unfold μ
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem constantμ (p : V → ℝ) (m : ∑ i,p i=1) (r : ℝ) :
    μ p (fun _ => r)=r := by simp [μ,←sum_mul,m]

theorem path47 (p : V → ℝ) (A : V → V → Bool) (h : ∀ i,0 ≤ p i) (m : ∑ i,p i=1)
    (s : ∀ i j,A i j=A j i)
    (free : ∀ i j k,(A i j && A i k && A j k) = false) :
    0 ≤ cycle4 p A-walk3 p A+99/625*walk2 p A := by
  have e := pathBase p A h s free
  simp only [sample,baseReal,constantμ p m,addμ,subμ,
    factorμ p 1000000000000,factorμ p 158400000000] at e
  unfold cycle4 walk3 walk2
  linarith only [e]

end CenterXI
