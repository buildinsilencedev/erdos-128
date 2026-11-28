import StepKernel

open MeasureTheory Finset
open scoped BigOperators

namespace Erdos128Strip
noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (lab : Ω → V)

/-- Feasible measured half profiles, with representatives bounded everywhere. -/
def kernelHalf (f : Ω → ℝ) : Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧ (∫ z, f z ∂μ) = 1/2

/-- Finite selected masses in cells of size 1/|V|. -/
def finiteHalf (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1 / (Fintype.card V : ℝ)) ∧ ∑ i, x i = 1/2

theorem integrable_profile (f : Ω → ℝ) (hf : Measurable f)
    (hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
    exact (hb z).2)

theorem finiteHalf_of_kernelHalf (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    {f : Ω → ℝ} (hf : kernelHalf μ f) :
    finiteHalf (mass μ lab f) := by
  have hi := integrable_profile μ f hf.1 hf.2.1
  constructor
  · intro i
    simpa only [hequal i] using mass_bounds μ lab hcell f hi hf.2.1 i
  · rw [mass_sum μ lab hcell f hi, hf.2.2]

/-- Spread each selected mass uniformly inside its cell. -/
theorem spread_profile (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    (hn : 0 < Fintype.card V) (x : V → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1/(Fintype.card V : ℝ)) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧ mass μ lab f = x := by
  classical
  let n : ℝ := Fintype.card V
  have hp : 0 < n := by dsimp [n]; exact_mod_cast hn
  let f : Ω → ℝ := fun z => n * x (lab z)
  have hf (z : Ω) :
      f z = ∑ i : V, (cell lab i).indicator (fun _ => n*x i) z := by
    rw [sum_eq_single (lab z)]
    · simp [f, cell]
    · intro i _ h
      simp [cell, Ne.symm h]
    · simp
  have hm : Measurable f := by
    rw [show f = (fun z => ∑ i : V, (cell lab i).indicator (fun _ => n*x i) z) from funext hf]
    exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (hcell i))
  refine ⟨f,hm,?_,?_⟩
  · intro z
    refine ⟨mul_nonneg hp.le (hx (lab z)).1, ?_⟩
    change n * x (lab z) ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (hx (lab z)).2
  · funext i
    have hpart : cellPart lab f i = (cell lab i).indicator (fun _ => n*x i) := by
      funext z
      by_cases hz : z ∈ cell lab i
      · have hzi : lab z = i := hz
        simp [cellPart, f, hz, hzi]
      · simp [cellPart, hz]
    rw [mass, hpart, integral_indicator_const _ (hcell i), hequal i]
    change (1/n)*(n*x i) = x i
    field_simp

/-- Exact equality of attainable fractional half energies on equal cells. -/
theorem attainable_half_energy_eq (G : SimpleGraph V)
    (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    (hn : 0 < Fintype.card V) :
    {q : ℝ | ∃ f, kernelHalf μ f ∧ kernelEnergy μ (stepKernel lab G) f = q} =
      {q : ℝ | ∃ x, finiteHalf x ∧ weightedEnergy G x = q} := by
  ext q
  constructor
  · rintro ⟨f,hf,hq⟩
    have he := step_energy μ lab G hcell f (integrable_profile μ f hf.1 hf.2.1)
    exact ⟨_, finiteHalf_of_kernelHalf μ lab hcell hequal hf, he.symm.trans hq⟩
  · rintro ⟨x,hx,hq⟩
    obtain ⟨f,hm,hb,hmass⟩ := spread_profile μ lab hcell hequal hn x hx.1
    have hi := integrable_profile μ f hm hb
    refine ⟨f,⟨hm,hb,?_⟩,?_⟩
    · rw [← mass_sum μ lab hcell f hi, hmass, hx.2]
    · rw [step_energy μ lab G hcell f hi, hmass,hq]

theorem half_optimum_eq (G : SimpleGraph V)
    (hcell : ∀ i, MeasurableSet (cell lab i))
    (hequal : ∀ i, μ.real (cell lab i) = 1/(Fintype.card V : ℝ))
    (hn : 0 < Fintype.card V) :
    sInf {q : ℝ | ∃ f, kernelHalf μ f ∧ kernelEnergy μ (stepKernel lab G) f = q} =
      sInf {q : ℝ | ∃ x, finiteHalf x ∧ weightedEnergy G x = q} :=
  congrArg sInf (attainable_half_energy_eq μ lab G hcell hequal hn)

/-- Dividing each occupancy by n divides unordered energy by n². -/
theorem weightedEnergy_scale (G : SimpleGraph V) (x : V → ℝ) (a : ℝ) :
    weightedEnergy G (fun i => a*x i) = a^2 * weightedEnergy G x := by
  classical
  unfold weightedEnergy
  have h (i j : V) :
      (if G.Adj i j then (a*x i)*(a*x j) else 0) =
        a^2 * (if G.Adj i j then x i*x j else 0) := by
    split_ifs <;> ring
  simp_rw [h, ← Finset.mul_sum]
  ring

theorem normalized_finite_half (x : V → ℝ) (hn : 0 < Fintype.card V) :
    finiteHalf (fun i => x i/(Fintype.card V : ℝ)) ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = (Fintype.card V : ℝ)/2 := by
  let n : ℝ := Fintype.card V
  have hp : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hm : (∑ i : V, x i/n) = (∑ i : V, x i)/n := by
    simp only [div_eq_mul_inv, sum_mul]
  change ((∀ i, 0 ≤ x i/n ∧ x i/n ≤ 1/n) ∧ ∑ i, x i/n = 1/2) ↔ _
  rw [hm, div_eq_iff hp.ne']
  have hz (i : V) : 0 ≤ x i/n ↔ 0 ≤ x i := by
    rw [le_div_iff₀ hp, zero_mul]
  simp only [hz, div_le_div_iff_of_pos_right hp]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1, by linarith only [h2]⟩

end
end Erdos128Strip
