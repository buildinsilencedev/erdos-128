import CutContinuity
import StepIndependence

open MeasureTheory Filter Finset

namespace Erdos128Strip
noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]

theorem stepKernel_measurable (lab : Ω → V) (G : SimpleGraph V)
    (hcell : ∀ i, MeasurableSet (cell lab i)) :
    Measurable (stepKernel lab G) := by
  classical
  let A : Set (Ω × Ω) :=
    ⋃ i : V, ⋃ j : V, if G.Adj i j then cell lab i ×ˢ cell lab j else ∅
  have hA : MeasurableSet A := by
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro j
    by_cases h : G.Adj i j <;> simp [h, (hcell i).prod (hcell j)]
  have h (p : Ω × Ω) : p ∈ A ↔ G.Adj (lab p.1) (lab p.2) := by
    simp only [A, Set.mem_iUnion]
    constructor
    · rintro ⟨i,j,hij⟩
      by_cases hi : G.Adj i j
      · have he : lab p.1 = i ∧ lab p.2 = j := by
          simpa [hi,cell,Set.mem_prod] using hij
        simpa [he.1,he.2] using hi
      · simp [hi] at hij
    · intro hp
      exact ⟨lab p.1,lab p.2,by simp [hp,cell,Set.mem_prod]⟩
  have hfun : stepKernel lab G = A.indicator (fun _ => (1:ℝ)) := by
    funext p
    by_cases hp : p ∈ A
    · simp [stepKernel,hp,(h p).mp hp]
    · have hno : ¬G.Adj (lab p.1) (lab p.2) := fun ha => hp ((h p).mpr ha)
      simp [stepKernel,hp,hno]
  rw [hfun]
  exact measurable_const.indicator hA

theorem stepKernel_bounds (lab : Ω → V) (G : SimpleGraph V) (p : Ω × Ω) :
    0 ≤ stepKernel lab G p ∧ stepKernel lab G p ≤ 1 := by
  classical
  unfold stepKernel
  split_ifs <;> norm_num

theorem stepKernel_symm (lab : Ω → V) (G : SimpleGraph V) (x y : Ω) :
    stepKernel lab G (x,y) = stepKernel lab G (y,x) := by
  classical
  simp only [stepKernel]
  rw [G.adj_comm (lab x) (lab y)]

omit [Fintype V] in
theorem stepKernel_triangle_zero (lab : Ω → V) (G : SimpleGraph V)
    (h : G.CliqueFree 3) (x y z : Ω) :
    stepKernel lab G (x,y) * stepKernel lab G (x,z) * stepKernel lab G (y,z) = 0 := by
  classical
  by_cases hxy : G.Adj (lab x) (lab y) <;>
    by_cases hxz : G.Adj (lab x) (lab z) <;>
    by_cases hyz : G.Adj (lab y) (lab z) <;>
    simp [stepKernel,hxy,hxz,hyz]
  exact h {lab x,lab y,lab z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)

theorem indicator_energy_zero_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω × Ω → ℝ) (hW : Measurable W)
    (hb : ∀ p, 0 ≤ W p ∧ W p ≤ 1) (S : Set Ω) (hS : MeasurableSet S) :
    kernelEnergy μ W (S.indicator (fun _ => (1:ℝ))) = 0 ↔
      W =ᵐ[(μ.prod μ).restrict (S ×ˢ S)] 0 := by
  have h (p : Ω × Ω) :
      W p * S.indicator (fun _ => (1:ℝ)) p.1 *
        S.indicator (fun _ => (1:ℝ)) p.2 = (S ×ˢ S).indicator W p := by
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1,h2,Set.mem_prod]
  unfold kernelEnergy
  simp_rw [h]
  rw [integral_indicator (hS.prod hS)]
  have hi : Integrable W ((μ.prod μ).restrict (S ×ˢ S)) := by
    apply Integrable.of_bound hW.aestronglyMeasurable 1
    exact Eventually.of_forall (fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hb p).1]; exact (hb p).2)
  have hz := integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun p => (hb p).1) hi
  constructor
  · intro hh
    apply hz.mp
    linarith only [hh]
  · intro hh
    rw [hz.mpr hh, zero_div]

end
end Erdos128Strip
