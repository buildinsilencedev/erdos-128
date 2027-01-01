import AverageFive
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

theorem sq1 (p : V → ℝ) (f : V → Int) (m : Int) (h : 0≤m) :
    0 ≤ μ p (fun i => μ p (fun j => ((m*f i*f j : Int) : ℝ))) := by
  have e : (0 : ℝ) ≤ m := by exact_mod_cast h
  have k (a b c : ℝ) : a*(b*c)=b*(a*c) := mul_left_comm _ _ _
  unfold μ
  simp only [Int.cast_mul]
  have id (i j) : p j*((m : ℝ)*f i*f j)=((m : ℝ)*f i)*(p j*f j) := k _ _ _
  simp only [id,←mul_sum]
  have r (i) (u : ℝ) : p i*((m : ℝ)*f i*u)=(m : ℝ)*u*(p i*f i) := by ring
  simp only [r,←mul_sum]
  rw [mul_assoc]
  exact mul_nonneg e (mul_self_nonneg _)

theorem sq2 (p : V → ℝ) (f : V → V → Int) (m : Int) (h : 0≤m) :
    0 ≤ μ p (fun i => μ p (fun j => μ p (fun u => μ p (fun v =>
      ((m*f i j*f u v : Int) : ℝ))))) := by
  have e : (0 : ℝ) ≤ m := by exact_mod_cast h
  have out (c : ℝ) (g : V → ℝ) : μ p (fun i => c*g i)=c*μ p g := by
    unfold μ
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [Int.cast_mul,out]
  have r (i j) (u : ℝ) : (m : ℝ)*f i j*u=(m : ℝ)*u*f i j := by ring
  rw [show (fun i => μ p (fun j => (m : ℝ)*f i j*(μ p fun u => μ p fun v => (f u v : ℝ)))) =
    (fun i => μ p (fun j => (m : ℝ)*(μ p fun u => μ p fun v => (f u v : ℝ))*f i j)) by
      funext i; apply congrArg (μ p); funext j; exact r i j _]
  simp only [out]
  rw [mul_assoc]
  exact mul_nonneg e (mul_self_nonneg _)

theorem dropFlag (x y : ℝ) (h : 0 ≤ x-y) (p : 0 ≤ y) : 0 ≤ x := by linarith

def base (a _b c _d e _f _g h _i _j : Bool) : Int :=
  if a.toNat*e.toNat=1 then (158400000000 : Int)-1000000000000*Int.ofNat (h.toNat*(1-c.toNat)) else 0

set_option maxHeartbeats 4000000 in
theorem pathBase (p : V → ℝ) (A : V → V → Bool) (h : ∀ i,0 ≤ p i) (s : ∀ i j,A i j=A j i)
    (free : ∀ i j k,(A i j && A i k && A j k) = false) : 0 ≤ sample p A base := by
  have m := weighted p A h s free
  simp only [sample,residual,Int.cast_sub,subμ] at m
  unfold sample base
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=3
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag9 (4*(A x u).toNat+(A y u).toNat+2*(A z u).toNat)) 779626 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=1
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag8 ((A x u).toNat+2*(A y u).toNat+3*(A z u).toNat)) 4286863 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=0
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag7 ((A x u).toNat+2*(A y u).toNat+4*(A z u).toNat)) 2376131 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=0
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag6 ((A x u).toNat+2*(A y u).toNat+4*(A z u).toNat)) 868770 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=1
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag5 ((A x u).toNat+2*(A y u).toNat+3*(A z u).toNat)) 2156378 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    exact sq2 p (fun u v => flag4 (2*((A x u).toNat+(A x v).toNat)+(A u v).toNat)) 278926 (by decide))
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=3
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag3 (4*(A x u).toNat+(A y u).toNat+2*(A z u).toNat)) 939051 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=1
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag2 ((A x u).toNat+2*(A y u).toNat+3*(A z u).toNat)) 1395129 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=3
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag1 (4*(A x u).toNat+(A y u).toNat+2*(A z u).toNat)) 2026921 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  have m := dropFlag _ _ m (by
    apply nonnegμ p h
    intro x
    apply nonnegμ p h
    intro y
    apply nonnegμ p h
    intro z
    by_cases e : (A x y).toNat+2*(A x z).toNat+4*(A y z).toNat=1
    · simp only [e,ite_true]
      exact sq1 p (fun u => flag0 ((A x u).toNat+2*(A y u).toNat+3*(A z u).toNat)) 3622682 (by decide)
    simp only [ite_eq_right e]
    simp [μ])
  exact m

end CenterXI
