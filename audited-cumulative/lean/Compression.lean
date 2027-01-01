import MergeLaw
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem averageBox (K : V → V → ℝ) (L : V → I → ℝ) (w : I → ℝ) (A : I → I → ℝ)
    (e : ∀ a b, A a b*w a*w b=∑ i, ∑ j, K i j*L i a*L j b)
    (wp : ∀ a, 0 < w a) (n : ∀ i a, 0 ≤ L i a)
    (col : ∀ a, ∑ i, L i a=w a) (box : ∀ i j, 0 ≤ K i j ∧ K i j ≤ 1)
    (a b : I) : 0 ≤ A a b ∧ A a b ≤ 1 := by
  have h : 0 ≤ A a b*w a*w b := by
    rw [e]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (box i j).1 (n i a)) (n j b)
  have u : A a b*w a*w b ≤ w a*w b := by
    rw [e,←col a,←col b,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (n i a) (box i j).2) (n j b)
  rw [mul_assoc] at h u
  have p := mul_pos (wp a) (wp b)
  exact ⟨nonneg_of_mul_nonneg_left h p, (mul_le_iff_le_one_left p).mp u⟩

theorem compression (K : V → V → ℝ) (L : V → I → ℝ) (W : V → ℝ) (w : I → ℝ)
    (A : I → I → ℝ) (β : ℝ)
    (n : ∀ i a, 0 ≤ L i a) (rows : ∀ i, ∑ a,L i a=W i) (col : ∀ a, ∑ i,L i a=w a)
    (wp : ∀ a, 0 < w a)
    (e : ∀ a b, A a b*w a*w b=∑ i, ∑ j, K i j*L i a*L j b)
    (lo : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ W i) → (∑ i,x i)=1/2 → β ≤ energy K x) :
    energy K W=energy A w ∧
    ∀ x, (∀ a, 0 ≤ x a ∧ x a ≤ w a) → (∑ a,x a)=1/2 → β ≤ energy A x := by
  constructor
  · have h := project K L w (fun _ => 1) A e
    have r : lift L (fun _ => 1)=W := by ext i; simp [lift,rows]
    simpa [r] using h
  intro x hx q
  let y := fun a => x a/w a
  have b (a) : 0 ≤ y a ∧ y a ≤ 1 :=
    ⟨div_nonneg (hx a).1 (wp a).le, (div_le_one (wp a)).mpr (hx a).2⟩
  have m (a) : w a*y a=x a := by unfold y; rw [mul_comm,div_mul_cancel₀ _ (wp a).ne']
  obtain ⟨u,v⟩ := quota L W w y n rows col b (by simp only [m,q])
  have h := lo _ u v
  rw [project K L w y A e] at h
  simpa only [m] using h

end ExactLaw
