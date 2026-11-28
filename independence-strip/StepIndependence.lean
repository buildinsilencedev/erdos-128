import EqualCellLift

open MeasureTheory Finset
open scoped BigOperators

namespace Erdos128Strip
noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (lab : Ω → V)

def independentMasses (W : Ω × Ω → ℝ) : Set ℝ :=
  {m | ∃ S : Set Ω, MeasurableSet S ∧
    kernelEnergy μ W (S.indicator (fun _ => 1)) = 0 ∧ μ.real S = m}

private theorem weighted_nonneg (G : SimpleGraph V) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ weightedEnergy G x := by
  classical
  unfold weightedEnergy
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (hx i) (hx j)
  · exact le_rfl

private theorem support_indep (G : SimpleGraph V) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (he : weightedEnergy G x = 0) :
    G.IsIndepSet (↑(univ.filter fun i => 0 < x i) : Set V) := by
  classical
  unfold weightedEnergy at he
  intro i hi j hj _ hAdj
  have hi' : 0 < x i := by simpa using hi
  have hj' : 0 < x j := by simpa using hj
  have h (a b : V) : 0 ≤ (if G.Adj a b then x a * x b else 0) := by
    split_ifs
    · exact mul_nonneg (hx a) (hx b)
    · exact le_rfl
  have hall : (∑ a : V, ∑ b : V, if G.Adj a b then x a*x b else 0) = 0 := by linarith
  have hrow := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (fun b _ => h a b))).mp hall i (mem_univ i)
  have hterm := (sum_eq_zero_iff_of_nonneg (fun b _ => h i b)).mp hrow j (mem_univ j)
  have hp := mul_pos hi' hj'
  rw [if_pos hAdj] at hterm
  linarith

theorem independence_max_eq (G : SimpleGraph V)
    (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    (hn : 0 < Fintype.card V) :
    IsGreatest (independentMasses μ (stepKernel lab G)) ((G.indepNum : ℝ)/(Fintype.card V : ℝ)) := by
  classical
  let n : ℝ := Fintype.card V
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  constructor
  · obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    have hcI := G.maximumIndepSet_card_eq_indepNum I hI
    let x : V → ℝ := fun i => if i ∈ I then 1/n else 0
    let S := lab ⁻¹' (I : Set V)
    have hS' : S = ⋃ i : ↥I, cell lab i.1 := by
      ext z
      simp only [S, Set.mem_preimage, mem_coe, Set.mem_iUnion, cell, Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨⟨lab z,h⟩,rfl⟩
      · rintro ⟨i, he⟩
        rw [he]
        exact i.2
    have hS : MeasurableSet S := by
      rw [hS']
      exact MeasurableSet.iUnion (fun i => hcell i.1)
    let f := S.indicator (fun _ => (1 : ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hS
    have hm : mass μ lab f = x := by
      funext i
      by_cases hi : i ∈ I
      · have hh : cellPart lab f i = (cell lab i).indicator (fun _ => 1) := by
          funext z
          by_cases hz : z ∈ cell lab i
          · have he : lab z = i := hz
            have hmem : z ∈ S := by simpa [S, he] using hi
            simp [cellPart, f, hz, hmem]
          · simp [cellPart, hz]
        rw [mass,hh, integral_indicator_const _ (hcell i), hequal i]
        simp [x,hi,n]
      · have hh : cellPart lab f i = 0 := by
          funext z
          by_cases hz : z ∈ cell lab i
          · have he : lab z = i := hz
            have hmem : z ∉ S := by simpa [S, he] using hi
            simp [cellPart, f, hz, hmem]
          · simp [cellPart, hz]
        simp [mass,hh,x,hi]
    refine ⟨S,hS,?_,?_⟩
    · rw [step_energy μ lab G hcell f hf, hm]
      unfold weightedEnergy
      have hz (i j : V) : (if G.Adj i j then x i*x j else 0) = 0 := by
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · have hno : ¬G.Adj i j := fun ha => hI.isIndepSet hi hj ha.ne ha
          simp [hno]
        · simp [x,hj]
        · simp [x,hi]
        · simp [x,hi]
      simp [hz]
    · rw [← integral_indicator_one hS]
      change (∫ z, f z ∂μ) = _
      rw [← mass_sum μ lab hcell f hf, hm]
      simp [x, ← sum_filter, hcI, n, div_eq_mul_inv, mul_comm]
  · rintro m ⟨S,hS,he,rfl⟩
    let f := S.indicator (fun _ => (1:ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hS
    have hb (z : Ω) : 0 ≤ f z ∧ f z ≤ 1 := by
      by_cases hz : z ∈ S <;> simp [f,hz]
    let x := mass μ lab f
    have hx (i : V) : 0 ≤ x i ∧ x i ≤ 1/n := by
      simpa only [hequal i] using mass_bounds μ lab hcell f hf hb i
    have he' : weightedEnergy G x = 0 := (step_energy μ lab G hcell f hf).symm.trans he
    let I := univ.filter fun i => 0 < x i
    have hi : G.IsIndepSet (I : Set V) := support_indep G x (fun i => (hx i).1) he'
    have hc := hi.card_le_indepNum
    have hm : μ.real S = ∑ i, x i := by
      rw [mass_sum μ lab hcell f hf]
      exact (integral_indicator_one hS).symm
    rw [hm]
    calc
      _ = ∑ i ∈ I, x i := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : 0 < x i
        · simp [h]
        · have hz : x i = 0 := le_antisymm (le_of_not_gt h) (hx i).1
          simp [h,hz]
      _ ≤ ∑ _i ∈ I, 1/n := sum_le_sum (fun i _ => (hx i).2)
      _ = (I.card : ℝ)/n := by simp [div_eq_mul_inv]
      _ ≤ (G.indepNum : ℝ)/n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) hnR.le

theorem independence_sup_eq (G : SimpleGraph V)
    (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    (hn : 0 < Fintype.card V) :
    sSup (independentMasses μ (stepKernel lab G)) = (G.indepNum : ℝ)/(Fintype.card V : ℝ) := by
  have h := independence_max_eq μ lab G hcell hequal hn
  exact h.isLUB.csSup_eq ⟨_,h.1⟩

end
end Erdos128Strip
