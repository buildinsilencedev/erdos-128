import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
noncomputable section
namespace MomentX
open Finset Classical
variable {V X : Type} [Fintype V]

def Law (w : V → ℝ) := (∀ i,0 ≤ w i) ∧ (∑ i,w i)=1
def total (q : X → V → ℝ) (step : X → V → X) (F : X → ℝ) : ℕ → X → ℝ
  | 0,_ => 0
  | n+1,x => F x+∑ i,q x i*total q step F n (step x i)

theorem upper (q : X → V → ℝ) (step : X → V → X) (F : X → ℝ)
    (h : ∀ x,Law (q x)) (B : ℝ) (u : ∀ x,F x ≤ B) (n : ℕ) (x : X) :
    total q step F n x ≤ n*B := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    have e := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (ih (step x i)) ((h x).1 i)
    rw [←sum_mul,(h x).2] at e
    rw [total,Nat.cast_succ]
    linarith [u x]

theorem dominate (q w : X → V → ℝ) (step : X → V → X) (F : X → ℝ)
    (h : ∀ x,Law (q x)) (d : ∀ x i,q x i ≤ 2*w x i) (p : ∀ x,0 ≤ F x)
    (k : ℕ) (x : X) :
    0 ≤ total q step F (k+1) x ∧
    total q step F (k+1) x ≤ 2^k*total w step F (k+1) x := by
  induction k generalizing x with
  | zero => simp [total,p]
  | succ k ih =>
    have e (i) := ih (step x i)
    have a := sum_nonneg (s:=univ) fun i _ => mul_nonneg ((h x).1 i) (e i).1
    have b := sum_le_sum (s:=univ) fun i _ =>
      calc
        q x i*total q step F (k+1) (step x i) ≤
            2*w x i*(2^k*total w step F (k+1) (step x i)) :=
          mul_le_mul (d x i) (e i).2 (e i).1 (((h x).1 i).trans (d x i))
        _ = 2^(k+1)*(w x i*total w step F (k+1) (step x i)) := by ring
    rw [←mul_sum] at b
    rw [total]
    have eq : total w step F (k+1+1) x = F x+∑ i,w x i*total w step F (k+1) (step x i) := by rw [total]
    rw [eq]
    exact ⟨add_nonneg (p x) a,by
      linarith only [b,mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k+1)) (p x)]⟩

theorem telescope (q : X → V → ℝ) (step : X → V → X) (F P : X → ℝ)
    (h : ∀ x,Law (q x)) (p : ∀ x,0 ≤ P x) (B : ℝ)
    (drift : ∀ x,B+∑ i,q x i*P (step x i) ≤ F x+P x)
    (n : ℕ) (x : X) : n*B ≤ total q step F n x+P x := by
  induction n generalizing x with
  | zero => simpa [total] using p x
  | succ n ih =>
    have e := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (ih (step x i)) ((h x).1 i)
    simp only [mul_add,sum_add_distrib,←sum_mul,(h x).2] at e
    rw [total,Nat.cast_succ]
    linarith only [e,drift x]

theorem tangent (x a : ℝ) (p : 0 ≤ x) (u : 0 ≤ a) (n : ℕ) :
    a^(n+1)+(n+1 : ℝ)*a^n*(x-a) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    simp only [pow_succ] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_left ih p,
      mul_nonneg (mul_nonneg (show 0 ≤ (n+1 : ℝ) by positivity) (pow_nonneg u n))
        (sq_nonneg (x-a))]

end MomentX
