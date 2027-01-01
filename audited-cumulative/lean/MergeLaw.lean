import InsertionMini
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

def energy (K : V → V → ℝ) (x : V → ℝ) := (∑ i, ∑ j, K i j*x i*x j)/2
def lift (L : V → I → ℝ) (y : I → ℝ) (i : V) := ∑ a, L i a*y a

theorem quota (L : V → I → ℝ) (x : V → ℝ) (w y : I → ℝ)
    (n : ∀ i a, 0 ≤ L i a) (r : ∀ i, ∑ a, L i a=x i) (c : ∀ a, ∑ i, L i a=w a)
    (b : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (q : ∑ a, w a*y a=1/2) :
    (∀ i, 0 ≤ lift L y i ∧ lift L y i ≤ x i) ∧ ∑ i, lift L y i=1/2 := by
  refine ⟨fun i => ⟨sum_nonneg fun a _ => mul_nonneg (n i a) (b a).1,?_⟩,?_⟩
  · rw [←r i]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (n i a) (b a).2
  unfold lift
  rw [sum_comm]
  simp only [←sum_mul,c,q]

theorem project (K : V → V → ℝ) (L : V → I → ℝ) (w y : I → ℝ) (A : I → I → ℝ)
    (e : ∀ a b, A a b*w a*w b=∑ i, ∑ j, K i j*L i a*L j b) :
    energy K (lift L y) = energy A (fun a => w a*y a) := by
  have h (a b) : A a b*(w a*y a)*(w b*y b) =
      ∑ i, ∑ j, K i j*(L i a*y a)*(L j b*y b) := by
    rw [show A a b*(w a*y a)*(w b*y b)=A a b*w a*w b*y a*y b by ring,e]
    simp only [sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [energy,h,lift,mul_sum,sum_mul]
  congr 1
  conv_rhs =>
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm (f:=fun a i => ∑ b, ∑ j, K i j*(L i a*y a)*(L j b*y b))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

theorem supports (N : I → V → Prop) :
    (univ.image (fun i => univ.filter (N i))).card ≤ 2^Fintype.card V := by
  simpa using (card_le_univ (univ.image (fun i => univ.filter (N i))))

omit [Fintype V] [Fintype I] in
theorem compatible (K : V → V → ℝ) (free : ∀ i j k, 0 < K i j → 0 < K i k → 0 < K j k → False)
    (A : I → I → ℝ)
    (rep : I → V)
    (mask : ∀ a b, 0 < A a b → 0 < K (rep a) (rep b)) :
    ∀ a b c, 0 < A a b → 0 < A a c → 0 < A b c → False :=
  fun a b c x y z => free _ _ _ (mask a b x) (mask a c y) (mask b c z)

omit [Fintype I] in
theorem sharp (K : V → V → ℝ) (L : V → I → ℝ) (w : I → ℝ) (A : I → I → ℝ)
    (e : ∀ a b, A a b*w a*w b=∑ i, ∑ j, K i j*L i a*L j b)
    (wp : ∀ a, 0 < w a) (n : ∀ i a, 0 ≤ L i a) (rep : I → V)
    (same : ∀ i a, 0 < L i a → ∀ j, 0 < K i j → 0 < K (rep a) j)
    (sym : ∀ i j, K i j=K j i) (a b : I) (p : 0 < A a b) : 0 < K (rep a) (rep b) := by
  by_contra bad
  have u := mul_pos (mul_pos p (wp a)) (wp b)
  rw [e] at u
  apply (not_le.mpr u)
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  rcases (n i a).eq_or_lt with h|h
  · rw [←h,mul_zero,zero_mul]
  rcases (n j b).eq_or_lt with k|k
  · rw [←k,mul_zero]
  apply mul_nonpos_of_nonpos_of_nonneg _ k.le
  apply mul_nonpos_of_nonpos_of_nonneg _ h.le
  by_contra! l
  have g := same i a h j l
  rw [sym] at g
  exact bad (by rw [sym]; exact same j b k _ g)

end ExactLaw
