import Alternative
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}

variable {S C I : Type} [Fintype S] [Fintype C] [Fintype I]
theorem separate [Nonempty S] (R : S → I → ℝ) (T : C → I → ℝ)
    (H : S → ℝ) (g : C → ℝ) (hr : ∀ s i, 0 ≤ R s i) (j : I) (ht : ∀ c, 0 < T c j)
    (fail : ¬ ∃ (p : S → ℝ) (z : C → ℝ), Prob p ∧ (∀ c, 0 ≤ z c) ∧
      (∀ i, ∑ c, z c*T c i ≤ ∑ s, p s*R s i) ∧ ∑ s, p s*H s ≤ ∑ c, z c*g c) :
    ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ c, g c ≤ ∑ i, l i*T c i) ∧
      ∀ s, ∑ i, l i*R s i < H s := by
  let A : S ⊕ C → Option I → ℝ
    | .inl x, none => H x
    | .inl x, some i => -R x i
    | .inr c, none => -g c
    | .inr c, some i => T c i
  have no : ¬ ∀ v : Option I → ℝ, (∀ i, 0 ≤ v i) → ∃ x, ∑ i, v i*A x i ≤ 0 := by
    intro f
    obtain ⟨p,hp,one,h⟩ := Insertion.minimax A f
    have res (i : I) : ∑ c : C, p (.inr c)*T c i ≤ ∑ x : S, p (.inl x)*R x i := by
      have e := h (some i)
      rw [Fintype.sum_sum_type] at e
      simp only [A,mul_neg,sum_neg_distrib] at e
      linarith only [e]
    let m := ∑ x : S, p (.inl x)
    have hm : 0 < m := by
      by_contra! l
      have zero (x : S) : p (.inl x) = 0 :=
        le_antisymm ((single_le_sum (f:=fun y : S => p (.inl y))
          (fun y _ => hp _) (mem_univ x)).trans l) (hp _)
      have b := res j
      simp only [zero,zero_mul,sum_const_zero] at b
      have z (c : C) : p (.inr c) = 0 := by
        have a := (single_le_sum (f:=fun y : C => p (.inr y)*T y j)
          (fun y _ => mul_nonneg (hp _) (ht y).le) (mem_univ c)).trans b
        exact le_antisymm (nonpos_of_mul_nonpos_left a (ht c)) (hp _)
      rw [Fintype.sum_sum_type] at one
      simp [zero,z] at one
    apply fail
    refine ⟨fun x => m⁻¹*p (.inl x),fun c => m⁻¹*p (.inr c),
      ⟨fun _ => mul_nonneg (inv_nonneg.mpr hm.le) (hp _),?_⟩,
      fun _ => mul_nonneg (inv_nonneg.mpr hm.le) (hp _),?_,?_⟩
    · rw [← mul_sum]; exact inv_mul_cancel₀ hm.ne'
    · intro i
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (res i) (inv_nonneg.mpr hm.le)
    · have e := h none
      rw [Fintype.sum_sum_type] at e
      simp only [A,mul_neg,sum_neg_distrib] at e
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [e]) (inv_nonneg.mpr hm.le)
  push Not at no
  obtain ⟨v,hv,h⟩ := no
  have cost (x : S) : (∑ i, v (some i)*R x i) < v none*H x := by
    have e := h (.inl x)
    rw [Fintype.sum_option] at e
    simp only [A,mul_neg,sum_neg_distrib] at e
    linarith
  have pos : 0 < v none := by
    obtain ⟨x⟩ := ‹Nonempty S›
    have q := lt_of_le_of_lt (sum_nonneg (fun i _ => mul_nonneg (hv _) (hr x i))) (cost x)
    exact lt_of_le_of_ne (hv _) (fun z => by rw [← z,zero_mul] at q; exact lt_irrefl _ q)
  refine ⟨fun i => (v none)⁻¹*v (some i),fun _ => mul_nonneg (inv_nonneg.mpr pos.le) (hv _),?_,?_⟩
  · intro c
    have e := h (.inr c)
    rw [Fintype.sum_option] at e
    simp only [A,mul_neg] at e
    simp only [mul_assoc,← mul_sum]
    exact (le_inv_mul_iff₀ pos).mpr (by linarith)
  · intro x
    simp only [mul_assoc,← mul_sum]
    exact (inv_mul_lt_iff₀ pos).mpr (cost x)

end Hist
