import Centering
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

variable {A : V → V → ℝ}

theorem balance (sym : ∀ i j,A i j=A j i) (p x y : V → ℝ) :
    innerP p x (action A p y)=innerP p y (action A p x) := symmetry sym (p*x) (p*y)

theorem rowBound (sym : ∀ i j,A i j=A j i) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (free : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : V → ℝ) (n : ∀ i,0 ≤ p i) (i : V) :
    action A p (T A p) i ≤ B A p p/2 := by
  let f := fun j k => p j*(A j k*p k)
  have e : action A p (T A p) i=∑ j,∑ k,A i j*f j k := by
    simp only [action,T,Pi.mul_apply,mul_sum,f]
  have t : action A p (T A p) i=∑ j,∑ k,A i k*f j k := by
    rw [e,sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by unfold f; rw [sym k j]; ring
  have l (j k) : A i j*f j k+A i k*f j k ≤ f j k := by
    rcases bin j k with a|a
    · simp [f,a]
    have g := free i j k
    have z : 0 ≤ f j k := by simpa [f,a] using mul_nonneg (n j) (n k)
    rcases bin i j with u|u <;> rcases bin i k with v|v
    · simp [u,v,z]
    · simp [u,v]
    · simp [u,v]
    exact (g u v a).elim
  have b := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => l j k
  simp only [sum_add_distrib] at b
  have k : B A p p=∑ j,∑ k,f j k := by simp [B,T,f,mul_sum]
  linarith only [e,t,b,k]

theorem schur (sym : ∀ i j,A i j=A j i) (n : ∀ i j,0 ≤ A i j)
    (p : V → ℝ) (np : ∀ i,0 ≤ p i) (L : ℝ) (lp : 0<L)
    (u : ∀ i,action A p (T A p) i ≤ L^2) (w : V → ℝ) :
    innerP p w (action A p w) ≤ L*innerP p w w := by
  let y := action A p w
  let d := T A p
  let z := fun i => w i^2
  have t (i) : y i^2 ≤ d i*action A p z i := by
    have e := sum_nonneg (s:=univ) (fun j _ => mul_nonneg
      (mul_nonneg (n i j) (np j)) (sq_nonneg (d i*w j-y i)))
    have a (j) : A i j*p j*(d i*w j-y i)^2=d i^2*(A i j*(p*z) j)-
        2*d i*y i*(A i j*(p*w) j)+y i^2*(A i j*p j) := by simp only [Pi.mul_apply,z]; ring
    simp only [a,sum_add_distrib,sum_sub_distrib,←mul_sum] at e
    change 0 ≤ d i^2*action A p z i-2*d i*y i*y i+y i^2*d i at e
    rcases (show 0 ≤ d i from sum_nonneg fun j _ => mul_nonneg (n i j) (np j)).eq_or_lt with a|a
    · have v (j) : A i j*p j=0 := le_antisymm ((single_le_sum
        (f:=fun k => A i k*p k) (fun k _ => mul_nonneg (n i k) (np k)) (mem_univ j)).trans a.ge)
          (mul_nonneg (n i j) (np j))
      have g : y i=0 := sum_eq_zero fun j _ => by
        simp only [Pi.mul_apply,←mul_assoc,v,zero_mul]
      rw [g,←a]; simp
    apply (mul_le_mul_iff_right₀ a).mp
    linarith only [e]
  have a : 2*L*innerP p w y ≤ L^2*innerP p w w+innerP p d (action A p z) := by
    unfold innerP
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (t i) (np i),
      mul_nonneg (np i) (sq_nonneg (L*w i-y i))]
  rw [balance sym p d z] at a
  have b : innerP p z (action A p d) ≤ L^2*innerP p w w := by
    unfold innerP
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold z
    linarith only [mul_le_mul_of_nonneg_left (u i) (mul_nonneg (np i) (sq_nonneg (w i)))]
  apply (mul_le_mul_iff_right₀ lp).mp
  change L*innerP p w y ≤ _
  linarith only [a,b]

end CenterXI
