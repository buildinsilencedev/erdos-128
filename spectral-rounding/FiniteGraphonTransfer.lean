import FloorTransferAuditCore
import StripRounding

open MeasureTheory
open scoped unitInterval

namespace Erdos128Audit

open Erdos128Strip Erdos128StripCompactness
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.SimpleGraphSparseBridge

/-- For the canonical equal-cell graphon, the half infimum is exactly the
original uniform vertex-measure fractional optimum. -/
theorem finiteGraphon_halfInf_eq_uniformHalfInf {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    halfInf volume (Graphon.ofSimpleGraph G).toAEEqFun = uniformHalfInf G := by
  rw [finite_half_optimum]
  unfold uniformHalfInf
  apply congrArg sInf
  ext c
  let N : ℝ := Fintype.card (Fin n)
  have hn : 0 < Fintype.card (Fin n) := by simpa using NeZero.pos n
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have henergy (f : Fin n → ℝ) :
      weightedEnergy G (fun i => f i / N) = energy (orderedEdges G) f / N^2 := by
    rw [show (fun i => f i / N) = (fun i => N⁻¹ * f i) from funext fun i => by
      simp [div_eq_mul_inv, mul_comm]]
    rw [weightedEnergy_scale, weightedEnergy_eq_orderedEnergy G]
    simp [div_eq_mul_inv, mul_comm, inv_pow]
  constructor
  · rintro ⟨x, hx, hq⟩
    let f : Fin n → ℝ := fun i => N * x i
    have hf : (fun i => f i / N) = x := by
      funext i
      exact (div_eq_iff hN.ne').mpr (mul_comm _ _)
    refine ⟨f, (normalized_finite_half f hn).mp (hf.symm ▸ hx), ?_⟩
    rw [← henergy f, hf, hq]
  · rintro ⟨f, hf, hq⟩
    exact ⟨fun i => f i / N, (normalized_finite_half f hn).mpr hf, (henergy f).trans hq⟩

/-- Exact transfer from the canonical graphon's fractional optimum to both
natural-number floors in the simple graph. -/
theorem finiteGraphon_sparseFloorHalf {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hβ : halfInf volume (Graphon.ofSimpleGraph G).toAEEqFun ≤ 1/50) :
    Erdos128Release.SparseFloorHalf G := by
  apply sparseFloorHalf_of_uniformHalfInf_le G (by simpa using NeZero.pos n)
  rwa [← finiteGraphon_halfInf_eq_uniformHalfInf G]

end Erdos128Audit
