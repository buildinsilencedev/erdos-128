import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Finset
open scoped BigOperators

namespace Erdos128Strip
noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (lab : Ω → V)

def cell (i : V) : Set Ω := lab ⁻¹' {i}

def cellPart (f : Ω → ℝ) (i : V) : Ω → ℝ :=
  (cell lab i).indicator f

def mass (f : Ω → ℝ) (i : V) : ℝ := ∫ x, cellPart lab f i x ∂μ

def stepKernel (G : SimpleGraph V) (p : Ω × Ω) : ℝ := by
  classical
  exact if G.Adj (lab p.1) (lab p.2) then 1 else 0

def kernelEnergy (W : Ω × Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ p, W p * f p.1 * f p.2 ∂(μ.prod μ)) / 2

def weightedEnergy (G : SimpleGraph V) (x : V → ℝ) : ℝ := by
  classical
  exact (∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0) / 2

theorem cell_decompose (f : Ω → ℝ) (x : Ω) :
    ∑ i : V, cellPart lab f i x = f x := by
  classical
  rw [Finset.sum_eq_single (lab x)]
  · simp [cellPart, cell]
  · intro b _ h
    simp [cellPart, cell, Ne.symm h]
  · simp

theorem mass_sum (hcell : ∀ i, MeasurableSet (cell lab i))
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∑ i : V, mass μ lab f i = ∫ x, f x ∂μ := by
  unfold mass
  rw [← integral_finsetSum _ (fun i _ => (show Integrable (cellPart lab f i) μ from hf.indicator (hcell i)))]
  exact integral_congr_ae (Eventually.of_forall (cell_decompose lab f))

theorem mass_bounds (hcell : ∀ i, MeasurableSet (cell lab i))
    (f : Ω → ℝ) (hf : Integrable f μ) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (i : V) :
    0 ≤ mass μ lab f i ∧ mass μ lab f i ≤ μ.real (cell lab i) := by
  refine ⟨integral_nonneg ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ cell lab i <;> simp [cellPart, hx, (hb x).1]
  · rw [← integral_indicator_one (hcell i)]
    apply integral_mono (hf.indicator (hcell i)) ((integrable_const (1 : ℝ)).indicator (hcell i))
    intro x
    by_cases hx : x ∈ cell lab i <;> simp [cellPart, hx, (hb x).2]

theorem step_energy (G : SimpleGraph V) (hcell : ∀ i, MeasurableSet (cell lab i))
    (f : Ω → ℝ) (hf : Integrable f μ) :
    kernelEnergy μ (stepKernel lab G) f = weightedEnergy G (mass μ lab f) := by
  classical
  let g := cellPart lab f
  let term (i j : V) (p : Ω × Ω) :=
    if G.Adj i j then g i p.1 * g j p.2 else 0
  have hg (i : V) : Integrable (g i) μ := hf.indicator (hcell i)
  have ht (i j : V) : Integrable (term i j) (μ.prod μ) := by
    by_cases h : G.Adj i j
    · simpa [term, h] using (hg i).mul_prod (hg j)
    · simp [term, h]
  have hpoint (p : Ω × Ω) :
      stepKernel lab G p * f p.1 * f p.2 = ∑ i : V, ∑ j : V, term i j p := by
    rw [Finset.sum_eq_single (lab p.1)]
    · rw [Finset.sum_eq_single (lab p.2)]
      · by_cases ha : G.Adj (lab p.1) (lab p.2) <;>
          simp [stepKernel, term, ha, g, cellPart, cell]
      · intro j _ hj
        simp [term, g, cellPart, cell, Ne.symm hj]
      · simp
    · intro i _ hi
      simp [term, g, cellPart, cell, Ne.symm hi]
    · simp
  unfold kernelEnergy weightedEnergy
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.Adj i j
  · simp [term, h, integral_prod_mul, mass, g]
  · simp [term, h]

end
end Erdos128Strip
