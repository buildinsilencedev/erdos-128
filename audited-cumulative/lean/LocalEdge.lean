import Schur
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

variable {A : V → V → ℝ}
def diff (A : V → V → ℝ) (p : V → ℝ) (i j k : V) :=
  A i k-A j k-(T A p i-T A p j)

theorem edgeVar (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (free : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : V → ℝ) (m : ∑ i,p i=1) (i j : V) (a : A i j=1) :
    innerP p (diff A p i j) (diff A p i j)=T A p i+T A p j-(T A p i-T A p j)^2 := by
  let f := fun k => A i k-A j k
  have e : (∑ k,p k*f k)=T A p i-T A p j := by
    simp only [f,mul_sub,sum_sub_distrib,T,mul_comm]
  have u : diff A p i j=center p f := by
    funext k
    unfold center diff
    rw [e]
  have h (k) : p k*f k*f k=A i k*p k+A j k*p k := by
    unfold f
    rcases bin i k with x|x <;> rcases bin j k with y|y
    · simp [x,y]
    · simp [x,y]
    · simp [x,y]
    exact (free i j k a x y).elim
  rw [u,varianceEdge p f m,e]
  simp only [innerP,h,sum_add_distrib,T]

theorem diagonal (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (free : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : V → ℝ) (i : V) : B A (p*A i) (p*A i)=0 := by
  unfold B T
  simp only [mul_sum,Pi.mul_apply]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k _
  rcases bin i j with a|a
  · simp [a]
  rcases bin i k with b|b
  · simp [b]
  rcases bin j k with c|c
  · simp [c]
  exact (free i j k a b c).elim

theorem localEnergy (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (free : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : V → ℝ) (i j : V) :
    let a := T A p i-T A p j;
    -B A (p*diff A p i j) (p*diff A p i j)=
      2*B A (p*A i) (p*A j)+2*a*(action A p (T A p) i-action A p (T A p) j)-
      B A p p*a^2 := by
  let a := T A p i-T A p j
  let x := p*A i
  let y := p*A j
  let z := p*diff A p i j
  have e (k) : z k=x k-y k-a*p k := by simp only [z,x,y,Pi.mul_apply,diff,a]; ring
  have t (k) : T A z k=T A x k-T A y k-a*T A p k := by
    unfold T
    simp only [e,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have l (k) : z k*T A z k =
      x k*T A x k+y k*T A y k-x k*T A y k-y k*T A x k-
      a*(x k*T A p k-y k*T A p k)-a*(p k*T A x k-p k*T A y k)+a^2*(p k*T A p k) := by
    rw [e,t];ring
  have b : B A z z=B A x x+B A y y-B A x y-B A y x-a*(B A x p-B A y p)-
      a*(B A p x-B A p y)+a^2*B A p p := by
    unfold B
    simp only [l,sum_add_distrib,sum_sub_distrib,←mul_sum]
  have k (v) : B A (p*A v) p=action A p (T A p) v := by
    unfold B action
    exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,T];ring
  rw [symmetry sym y x,symmetry sym p x,symmetry sym p y] at b
  unfold x y at b
  rw [diagonal bin free,diagonal bin free,k,k] at b
  dsimp only
  unfold z a at b
  linarith only [b]

end CenterXI
