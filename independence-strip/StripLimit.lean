import FiniteTriangle
import Comparison
import StripSequence

open MeasureTheory Filter Topology
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Release

def sequenceGraphon (G : ∀ j, NearBoundaryGraph j) (j : ℕ) : GraphonI := by
  classical
  letI : NeZero (G j).order := ⟨Nat.ne_of_gt (G j).order_pos⟩
  exact Graphon.ofSimpleGraph (G j).graph

theorem sequenceGraphon_triangle_zero (G : ∀ j, NearBoundaryGraph j) (j : ℕ) :
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) (sequenceGraphon G j) = 0 := by
  classical
  letI : NeZero (G j).order := ⟨Nat.ne_of_gt (G j).order_pos⟩
  exact finite_triangle_zero (G j).graph (G j).triangle_free

theorem sequenceGraphon_independence (G : ∀ j, NearBoundaryGraph j) :
    Tendsto (fun j => sSup (Erdos128Strip.independentMasses volume (sequenceGraphon G j).toAEEqFun))
      atTop (𝓝 (2 / 5 : ℝ)) := by
  classical
  have h (j : ℕ) : sSup (Erdos128Strip.independentMasses volume (sequenceGraphon G j).toAEEqFun) =
      ((G j).graph.indepNum : ℝ) / ((G j).order : ℝ) := by
    letI : NeZero (G j).order := ⟨Nat.ne_of_gt (G j).order_pos⟩
    exact finite_independence (G j).graph
  simp_rw [h]
  exact near_boundary_ratio_tendsto G

/-- Failure of the exact Type-0 finite strip gives a triangle-density-zero limit,
with the approximating independence ratios tending to two fifths. -/
theorem strip_failure_triangle_limit (hf : ¬ ExistentialIndependenceStrip.{0}) :
    ∃ (G : ∀ j, NearBoundaryGraph j) (U : GraphonI) (k : ℕ → ℕ),
      StrictMono k ∧ Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
      Tendsto (fun j =>
        sSup (Erdos128Strip.independentMasses volume (sequenceGraphon G (k j)).toAEEqFun))
        atTop (𝓝 (2 / 5 : ℝ)) ∧
      Tendsto (fun j => Erdos128Strip.halfInf volume (sequenceGraphon G (k j)).toAEEqFun)
        atTop (𝓝 (Erdos128Strip.halfInf volume U.toAEEqFun)) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (f : I ≃ᵐ I) (hf : MeasurePreserving f volume volume),
          Graphon.cutNormDiff ((sequenceGraphon G (k n)).pullback f hf) U < ε := by
  obtain ⟨G⟩ := near_boundary_sequence hf
  obtain ⟨U, k, hk, ht, hc⟩ :=
    zero_density_comparison_subsequence (⊤ : SimpleGraph (Fin 3))
      (sequenceGraphon G) (sequenceGraphon_triangle_zero G)
  exact ⟨G, U, k, hk, ht, (sequenceGraphon_independence G).comp hk.tendsto_atTop,
    half_tendsto_of_equivalence_comparisons _ U hc, hc⟩

end Erdos128StripCompactness
