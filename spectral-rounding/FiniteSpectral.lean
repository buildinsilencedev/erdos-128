import SpectralRounding
import FiniteGraphonTransfer

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128Spectral

open Erdos128Strip Erdos128StripCompactness Erdos128Audit

variable {n : ℕ} [NeZero n]

private theorem finite_step_weight (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    stepKernel (Graphon.toVertex n) F =
      (fun p : I × I => Graphon.adjIndicator F (Graphon.toVertex n p.1) (Graphon.toVertex n p.2)) := by
  funext p
  by_cases h : F.Adj (Graphon.toVertex n p.1) (Graphon.toVertex n p.2) <;>
    simp [stepKernel, Graphon.adjIndicator, h]

/-- The canonical equal-cell kernel of a graph with no isolated vertices. -/
def finitePositiveGraphon (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hneighbors : ∀ i, ∃ j, F.Adj i j) : PositiveGraphon (volume : Measure I) where
  weight := stepKernel (Graphon.toVertex n) F
  measurable := by
    rw [finite_step_weight F]
    exact Graphon.measurable_adjIndicator_comp_toVertex F
  symmetric := fun x y => by
    rw [finite_step_weight F]
    exact Graphon.adjIndicator_symm F _ _
  range := fun p => by
    rw [finite_step_weight F]
    exact Graphon.adjIndicator_mem_Icc F _ _
  floor := 1/(n : ℝ)
  floor_pos := div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos n))
  degree_floor := fun x => by
    classical
    obtain ⟨j,hj⟩ := hneighbors (Graphon.toVertex n x)
    let C := cell (Graphon.toVertex n) j
    have hC : MeasurableSet C := (measurableSet_singleton j).preimage Graphon.measurable_toVertex
    have hci : Integrable (C.indicator (fun _ => (1:ℝ))) volume :=
      (integrable_const _).indicator hC
    have hr : Measurable (fun y => stepKernel (Graphon.toVertex n) F (x,y)) := by
      rw [finite_step_weight F]
      exact (Graphon.measurable_adjIndicator_comp_toVertex F).comp
        (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun y => stepKernel (Graphon.toVertex n) F (x,y)) volume :=
      Integrable.of_mem_Icc 0 1 hr.aemeasurable
        (Eventually.of_forall fun y => by unfold stepKernel; split_ifs <;> norm_num)
    have hle := integral_mono hci hi (fun y => by
      by_cases hy : y ∈ C
      · have hy' : Graphon.toVertex n y = j := hy
        simp only [indicator_of_mem hy, stepKernel, hy', ite_eq_left hj, le_refl]
      · rw [indicator_of_notMem hy]
        unfold stepKernel
        split_ifs <;> norm_num)
    rw [integral_indicator hC, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hle
    exact (toVertex_cell_measure j).symm.trans_le hle

theorem finite_spectral_halfInf (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hneighbors : ∀ i, ∃ j, F.Adj i j)
    (hγ : 0 < (finitePositiveGraphon F hneighbors).gamma)
    (ht : (finitePositiveGraphon F hneighbors).parameter ≤ 1/4) :
    uniformHalfInf F ≤ (finitePositiveGraphon F hneighbors).roundingBound := by
  rw [← finiteGraphon_halfInf_eq_uniformHalfInf F]
  have he : halfInf (volume : Measure I) (Graphon.ofSimpleGraph F).toAEEqFun =
      halfInf volume (finitePositiveGraphon F hneighbors).weight := by
    unfold halfInf
    simp_rw [kernel_energy_congr_ae (finite_step_rep F)]
    rfl
  rw [he]
  exact (finitePositiveGraphon F hneighbors).spectral_half hγ ht

/-- Exact unordered floor-half edge count, with the squared floor factor in both parities. -/
theorem finite_spectral_floorHalf (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hneighbors : ∀ i, ∃ j, F.Adj i j)
    (hγ : 0 < (finitePositiveGraphon F hneighbors).gamma)
    (ht : (finitePositiveGraphon F hneighbors).parameter ≤ 1/4) :
    ∃ S : Set (Fin n), S.ncard = n/2 ∧
      ((F.induce S).edgeSet.ncard : ℝ) ≤
        (2 * ((n/2 : ℕ) : ℝ))^2 * (finitePositiveGraphon F hneighbors).roundingBound := by
  obtain ⟨S,hS,hE⟩ := floorHalf_of_uniformHalfInf F (by simpa using NeZero.pos n)
  refine ⟨S,by simpa using hS,?_⟩
  have h := hE.trans (mul_le_mul_of_nonneg_left (finite_spectral_halfInf F hneighbors hγ ht)
    (sq_nonneg _))
  simpa using h

/-- The first forbidden integer edge count preserves the exact budget on both parities. -/
theorem finite_spectral_sparseFloorHalf (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hneighbors : ∀ i, ∃ j, F.Adj i j)
    (hγ : 0 < (finitePositiveGraphon F hneighbors).gamma)
    (ht : (finitePositiveGraphon F hneighbors).parameter ≤ 1/4)
    (hbudget : (2 * ((n/2 : ℕ) : ℝ))^2 * (finitePositiveGraphon F hneighbors).roundingBound <
      ((n^2/50+1 : ℕ) : ℝ)) : Erdos128Release.SparseFloorHalf F := by
  obtain ⟨S,hS,hE⟩ := finite_spectral_floorHalf F hneighbors hγ ht
  have hnat : (F.induce S).edgeSet.ncard < n^2/50+1 := by
    exact_mod_cast hE.trans_lt hbudget
  exact ⟨S,by simpa using hS,by simpa using (show (F.induce S).edgeSet.ncard ≤ n^2/50 by omega)⟩

end Erdos128Spectral
