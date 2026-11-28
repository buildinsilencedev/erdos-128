import Graphon.Step
import KernelSemantics

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

variable {n : ℕ} [NeZero n]

/-- The clamped interval label has exactly uniform fibers, including its last fiber at 1. -/
theorem toVertex_cell_measure (i : Fin n) :
    (volume : Measure I).real (Erdos128Strip.cell (Graphon.toVertex n) i) = 1 / (n : ℝ) := by
  let L : ℝ := i.val / (n : ℝ)
  let R : ℝ := (i.val + 1 : ℝ) / (n : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 ≤ L := by positivity
  have hR : R ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast i.isLt)
  have hLen : R - L = 1 / (n : ℝ) := by dsimp [R, L]; ring
  let S : Set ℝ := if i.val + 1 = n then Icc L R else Ico L R
  have hS : MeasurableSet S := by dsimp [S]; split_ifs <;> measurability
  have hSsub : S ⊆ (I : Set ℝ) := by
    intro x hx
    dsimp [S] at hx
    split_ifs at hx
    · exact ⟨hL.trans hx.1, hx.2.trans hR⟩
    · exact ⟨hL.trans hx.1, hx.2.le.trans hR⟩
  have hp : Erdos128Strip.cell (Graphon.toVertex n) i = Subtype.val ⁻¹' S := by
    ext x
    change Graphon.toVertex n x = i ↔ x.val ∈ S
    rw [Fin.ext_iff]
    change min (n - 1) ⌊(n : ℝ) * x.val⌋₊ = i.val ↔ x.val ∈ S
    have ha : 0 ≤ (n : ℝ) * x.val := mul_nonneg hn.le x.2.1
    have hl : i.val ≤ ⌊(n : ℝ) * x.val⌋₊ ↔ L ≤ x.val := by
      rw [Nat.le_floor_iff ha, div_le_iff₀ hn]
      rw [mul_comm]
    have hr : ⌊(n : ℝ) * x.val⌋₊ < i.val + 1 ↔ x.val < R := by
      rw [Nat.floor_lt ha, lt_div_iff₀ hn, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
    dsimp [S]
    split_ifs with hi
    · have hRi : R = 1 := by
        dsimp [R]
        have hc : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
        rw [hc, div_self hn.ne']
      rw [mem_Icc, hRi, and_iff_left x.2.2, ← hl]
      omega
    · rw [mem_Ico, ← hl, ← hr]
      omega
  rw [hp, measureReal_def, ← Measure.map_apply measurable_subtype_coe hS,
    unitInterval.measurePreserving_coe.map_eq, Measure.restrict_apply hS,
    inter_eq_left.mpr hSsub]
  dsimp [S]
  split_ifs
  · rw [Real.volume_Icc, hLen, ENNReal.toReal_ofReal (by positivity)]
  · rw [Real.volume_Ico, hLen, ENNReal.toReal_ofReal (by positivity)]

theorem finite_step_rep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Graphon.ofSimpleGraph G).toAEEqFun =ᵐ[(volume : Measure I).prod volume]
      Erdos128Strip.stepKernel (Graphon.toVertex n) G := by
  filter_upwards [Graphon.ofSimpleGraph_apply G] with p hp
  rw [hp]
  simp only [Graphon.adjIndicator, Erdos128Strip.stepKernel]
  split_ifs <;> rfl

private theorem finite_step_energy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : I → ℝ) :
    Erdos128Strip.kernelEnergy volume (Graphon.ofSimpleGraph G).toAEEqFun f =
      Erdos128Strip.kernelEnergy volume (Erdos128Strip.stepKernel (Graphon.toVertex n) G) f := by
  unfold Erdos128Strip.kernelEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [finite_step_rep G] with p hp
  rw [hp]

theorem finite_independence (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    sSup (Erdos128Strip.independentMasses volume (Graphon.ofSimpleGraph G).toAEEqFun) =
      (G.indepNum : ℝ) / n := by
  have eqm : Erdos128Strip.independentMasses volume (Graphon.ofSimpleGraph G).toAEEqFun =
      Erdos128Strip.independentMasses volume (Erdos128Strip.stepKernel (Graphon.toVertex n) G) := by
    unfold Erdos128Strip.independentMasses
    simp_rw [finite_step_energy G]
  rw [eqm]
  have h := Erdos128Strip.independence_sup_eq volume (Graphon.toVertex n) G
    (fun i => (measurableSet_singleton i).preimage Graphon.measurable_toVertex)
    (by simpa using toVertex_cell_measure (n := n)) (by simpa using NeZero.pos n)
  simpa using h

/-- Preserve the exact half optimum when turning the interval kernel into a graphon. -/
theorem finite_half_optimum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Erdos128Strip.halfInf volume (Graphon.ofSimpleGraph G).toAEEqFun =
      sInf {q : ℝ | ∃ x, Erdos128Strip.finiteHalf x ∧ Erdos128Strip.weightedEnergy G x = q} := by
  unfold Erdos128Strip.halfInf
  simp_rw [finite_step_energy G]
  apply Erdos128Strip.half_optimum_eq volume (Graphon.toVertex n) G
  · exact fun i => (measurableSet_singleton i).preimage Graphon.measurable_toVertex
  · simpa using toVertex_cell_measure (n := n)
  · simpa using NeZero.pos n

end Erdos128StripCompactness
