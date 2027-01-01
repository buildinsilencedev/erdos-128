import Law
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def coin (x : ℝ) (b : Bool) := if b then x else 1-x
def dice (f : V → ℝ) (a : V → Bool) := ∏ i, coin (f i) (a i)

theorem coins {f : V → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    PackingGap.Prob (dice f) ∧ (∀ i, av (dice f) (fun a => bit (a i)) = f i) ∧
    ∀ i j, i ≠ j → av (dice f) (fun a => bit (a i)*bit (a j)) = f i*f j := by
  have factor (g : V → Bool → ℝ) :
      av (dice f) (fun a => ∏ i, g i (a i)) =
      ∏ i, (coin (f i) true*g i true + coin (f i) false*g i false) := by
    simp only [av,dice,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun i b => coin (f i) b*g i b)]
    simp
  let b (i j : V) (a : Bool) := if i=j then bit a else 1
  have get (i : V) (a : V → Bool) : ∏ j, b i j (a j) = bit (a i) := by simp [b]
  refine ⟨⟨fun a => prod_nonneg fun i _ => by
    unfold coin; split; exact (h i).1; exact sub_nonneg.mpr (h i).2,?_⟩,?_,?_⟩
  · simpa [av,coin] using factor (fun _ _ => 1)
  · intro i
    have z := factor (b i)
    simp only [get] at z
    rw [z,prod_eq_single i]
    · simp [coin,b,bit]
    · intro j _ e; simp [coin,b,Ne.symm e]
    simp
  · intro i j e
    have z := factor (fun k a => b i k a*b j k a)
    simp only [prod_mul_distrib,get] at z
    rw [z]
    have eq (k : V) : coin (f k) true*(b i k true*b j k true)+
        coin (f k) false*(b i k false*b j k false) =
        (if i=k then f k else 1)*(if j=k then f k else 1) := by
      by_cases a : i=k
      · subst k; simp [b,coin,bit,Ne.symm e]
      by_cases c : j=k <;> simp [b,coin,bit,a,c]
    simp only [eq,prod_mul_distrib]; simp

variable {p : J → ℝ}
theorem swap {I : Type} [Fintype I] (p : J → ℝ) (g : J → I → ℝ) :
    av p (fun j => ∑ i, g j i) = ∑ i, av p (fun j => g j i) := by
  simp only [av,mul_sum]; rw [sum_comm]

theorem spread {f : V → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (s : V → ℝ) :
    av (dice f) (fun a => ((∑ i, s i*bit (a i)) - ∑ i, s i*f i)^2) ≤ ∑ i, s i^2 := by
  obtain ⟨hp,m,b⟩ := coins h
  let z (a : V → Bool) (i : V) := s i*bit (a i) - s i*f i
  have calc1 (i j : V) : av (dice f) (fun a => z a i*z a j) =
      s i*s j*(av (dice f) (fun a => bit (a i)*bit (a j))-f i*f j) := by
    have step (a : V → Bool) : z a i*z a j = s i*s j*
        (bit (a i)*bit (a j)-bit (a i)*f j-bit (a j)*f i+f i*f j) := by unfold z; ring
    have scale (c : ℝ) (g : (V → Bool) → ℝ) : av (dice f) (fun a => c*g a) = c*av (dice f) g := by
      simp only [av,mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
    simp only [step,scale]
    unfold av at *
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_assoc,← sum_mul,m,hp.2]
    simp only [mul_assoc]; ring
  simp only [← sum_sub_distrib,sq,sum_mul,mul_sum]
  rw [swap]
  apply sum_le_sum
  intro i _
  rw [swap,sum_eq_single i]
  · have a (k : V → Bool) : bit (k i)*bit (k i) = bit (k i) := by unfold bit; split <;> simp
    rw [calc1]
    simp only [a,m]
    nlinarith [mul_le_mul_of_nonneg_left (h i).2 (sq_nonneg (s i)),sq_nonneg (s i*f i)]
  · intro j _ e
    rw [calc1,b _ _ e,sub_self,mul_zero]
  simp

theorem coinCost {f : V → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (G : Graph V) (w : V → ℝ) :
    av (dice f) (fun a => Q G (cut (fun i => a i = true) w)) = Q G (w*f) := by
  have scale (c : ℝ) (g : (V → Bool) → ℝ) : av (dice f) (fun a => c*g a) = c*av (dice f) g := by
    simp only [av,mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp only [Q,E,D,M,mul_sum,div_eq_inv_mul]
  rw [swap]
  apply sum_congr rfl
  intro i _
  rw [swap]
  apply sum_congr rfl
  intro j _
  rw [scale]
  congr 1
  by_cases e : G.adj i j
  · have ij : i ≠ j := by intro a; subst j; exact G.free e e e
    have z (a : V → Bool) (k : V) : cut (fun i => a i = true) w k = w k * bit (a k) := by
      simp [cut,bit,mul_ite]
    have step (a : V → Bool) : w i * bit (a i) * (w j * bit (a j)) =
        (w i*w j)*(bit (a i)*bit (a j)) := by ring
    simp only [show ∀ x, cut (G.adj i) x j = x j from fun x => ite_eq_left e,z,step,scale,
      (coins h).2.2 i j ij,Pi.mul_apply]
    ring
  simp [av,cut,e]

end Pressure
