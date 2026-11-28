import clebsch.TrimmingCriterion

open scoped BigOperators

namespace Erdos128Research.Clebsch.FiniteSubsetMean

/-- A fixed-size subset whose sum is at most its proportional share of the total. -/
theorem exists_subset_sum_le {V : Type*} [DecidableEq V] (A : Finset V)
    (k : ℕ) (hk : k ≤ A.card) (cost : V → ℝ) :
    ∃ T ⊆ A, T.card = k ∧
      (∑ y ∈ T, cost y) ≤ (k : ℝ) / A.card * ∑ y ∈ A, cost y := by
  by_cases hA : A.Nonempty
  · obtain ⟨T, hTA, hT, hmax⟩ :=
      TrimmingCriterion.exists_maximum_deletion A k hk (fun y => -cost y)
    have hmin (R : Finset V) (hRA : R ⊆ A) (hR : R.card = k) :
        (∑ y ∈ T, cost y) ≤ ∑ y ∈ R, cost y := by
      simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hmax R hRA hR
    let U := A \ T
    have hpair (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ U) : cost x ≤ cost y := by
      have hyT := (Finset.mem_sdiff.mp hy).2
      have hnew : insert y (T.erase x) ⊆ A :=
        Finset.insert_subset ((Finset.mem_sdiff.mp hy).1) (Finset.erase_subset _ _ |>.trans hTA)
      have hye : y ∉ T.erase x := fun h => hyT (Finset.mem_of_mem_erase h)
      have hc : (insert y (T.erase x)).card = k := by
        rw [Finset.card_insert_of_notMem hye, Finset.card_erase_add_one hx, hT]
      have h := hmin _ hnew hc
      rw [Finset.sum_insert hye] at h
      have he := Finset.sum_erase_add T cost hx
      linarith only [h, he]
    have hsum := Finset.sum_le_sum (s := T) fun x hx =>
      Finset.sum_le_sum (s := U) (fun y hy => hpair x hx y hy)
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hsplit := Finset.sum_sdiff (f := cost) hTA
    have hcard := Finset.card_sdiff_add_card_eq_card hTA
    have hcard' : (U.card : ℝ) + T.card = A.card := by
      exact_mod_cast hcard
    have hpos : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    refine ⟨T,hTA,hT,?_⟩
    rw [← mul_div_right_comm, le_div_iff₀ hpos, ← hT, ← hsplit, ← hcard']
    nlinarith only [hsum]
  · have h := Finset.not_nonempty_iff_eq_empty.mp hA
    have hk0 : k = 0 := by simpa [h] using hk
    subst A
    subst k
    exact ⟨∅, Finset.Subset.refl _, by simp⟩

end Erdos128Research.Clebsch.FiniteSubsetMean
