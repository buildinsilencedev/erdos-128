import StripSemicontinuity
import clebsch.SimpleGraphSparseBridge

open MeasureTheory Filter Topology Finset
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Strip Erdos128Release
open Erdos128Research.Clebsch (energy)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.SimpleGraphSparseBridge

/-- The two directed incidences of each edge account for the factor one half. -/
theorem weightedEnergy_eq_orderedEnergy {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    weightedEnergy G x = energy (orderedEdges G) x := by
  let w : V × V → ℝ := fun e =>
    @ite ℝ (G.Adj e.1 e.2) (Classical.propDecidable _) (x e.1 * x e.2) 0
  let a : V × V → ℝ := fun e => if e.1 < e.2 ∧ G.Adj e.1 e.2 then x e.1 * x e.2 else 0
  have hpair (e : V × V) : w e = a e + a e.swap := by
    obtain ⟨u, v⟩ := e
    rcases lt_trichotomy u v with h | rfl | h
    · simp [w, a, h, not_lt_of_ge h.le]
    · simp [w, a]
    · simp [w, a, h, not_lt_of_ge h.le, G.adj_comm v u, mul_comm (x v) (x u)]
  have hswap : (∑ e : V × V, a e.swap) = ∑ e : V × V, a e :=
    Equiv.sum_comp (Equiv.prodComm V V) a
  have henergy : (∑ e : V × V, a e) = energy (orderedEdges G) x := by
    simp [energy, orderedEdges, a, Finset.sum_filter]
  unfold weightedEnergy
  change (∑ i : V, ∑ j : V, w (i,j)) / 2 = _
  rw [← Fintype.sum_prod_type]
  change (∑ e : V × V, w e) / 2 = _
  simp_rw [hpair]
  rw [sum_add_distrib, hswap, henergy]
  ring

/-- A normalized finite fractional half at cost at most 1/50 gives an
ordinary floor-half at the exact unordered integer budget, in either parity. -/
theorem sparseFloorHalf_of_finiteHalf_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (x : V → ℝ) (hx : finiteHalf x) (hcost : weightedEnergy G x ≤ 1/50) :
    SparseFloorHalf G := by
  let n : ℝ := Fintype.card V
  let y : V → ℝ := fun v => n * x v
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hnorm : (fun v => y v / n) = x := by
    funext v
    dsimp [y]
    field_simp
  have hy : FractionalHalf y := (normalized_finite_half y hn).mp (hnorm.symm ▸ hx)
  have hycost : energy (orderedEdges G) y ≤ n^2/50 := by
    rw [← weightedEnergy_eq_orderedEnergy G, weightedEnergy_scale]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hcost (sq_nonneg n)
  obtain ⟨S, hS, he⟩ := transport_half G
    (round_fractional_half (orderedEdges G) (ordered G) hn y hy hycost)
  exact ⟨S, hS, by omega⟩

/-- Strictness holds for each finite fractional half of a counterexample. -/
theorem finiteHalf_energy_gt_of_failure {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hfail : ¬ SparseFloorHalf G) (x : V → ℝ) (hx : finiteHalf x) :
    1/50 < weightedEnergy G x :=
  lt_of_not_ge fun h => hfail (sparseFloorHalf_of_finiteHalf_le G hn x hx h)

/-- Every measurable fractional half of the canonical counterexample graphon
has cost strictly above the target. -/
theorem finite_graphon_half_energy_gt_of_failure {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfail : ¬ SparseFloorHalf G)
    (f : I → ℝ) (hf : kernelHalf volume f) :
    1/50 < kernelEnergy volume (Graphon.ofSimpleGraph G).toAEEqFun f := by
  have hcell (v : Fin n) : MeasurableSet (cell (Graphon.toVertex n) v) :=
    (measurableSet_singleton v).preimage Graphon.measurable_toVertex
  have hn : 0 < Fintype.card (Fin n) := by simpa using NeZero.pos n
  rw [kernel_energy_congr_ae (finite_step_rep G),
    step_energy volume (Graphon.toVertex n) G hcell f (integrable_profile volume f hf.1 hf.2.1)]
  apply finiteHalf_energy_gt_of_failure G hn hfail
  exact finiteHalf_of_kernelHalf volume (Graphon.toVertex n) hcell
    (by simpa using toVertex_cell_measure (n := n)) hf

/-- The finite cell infimum retains the non-strict bound needed for limits. -/
theorem finite_graphon_halfInf_ge_of_failure {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfail : ¬ SparseFloorHalf G) :
    1/50 ≤ halfInf volume (Graphon.ofSimpleGraph G).toAEEqFun := by
  rw [finite_half_optimum G]
  have hn : 0 < Fintype.card (Fin n) := by simpa using NeZero.pos n
  let x : Fin n → ℝ := fun _ => (1 / 2 : ℝ) / (Fintype.card (Fin n) : ℝ)
  have hx : finiteHalf x := by
    apply (normalized_finite_half (fun _ : Fin n => (1 / 2 : ℝ)) hn).mpr
    exact ⟨fun _ => ⟨by norm_num, by norm_num⟩, by simp [nsmul_eq_mul, div_eq_mul_inv]⟩
  refine le_csInf ?_ ?_
  · exact ⟨weightedEnergy G x, x, hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (finiteHalf_energy_gt_of_failure G hn hfail y hy).le

theorem sequenceGraphon_halfInf_ge (G : ∀ j, NearBoundaryGraph j) (j : ℕ) :
    1/50 ≤ halfInf volume (sequenceGraphon G j).toAEEqFun := by
  classical
  letI : NeZero (G j).order := ⟨Nat.ne_of_gt (G j).order_pos⟩
  exact finite_graphon_halfInf_ge_of_failure (G j).graph (G j).fails

/-- The strict finite independence deficit forces the original orders to diverge. -/
theorem nearBoundary_order_tendsto (G : ∀ j, NearBoundaryGraph j) :
    Tendsto (fun j => (G j).order) atTop atTop := by
  have hbound (j : ℕ) : j + 1 ≤ 5 * (G j).order := by
    have hgap : 5 * (G j).graph.indepNum + 1 ≤ 2 * (G j).order := (G j).below
    have hgapR : 5 * ((G j).graph.indepNum : ℝ) + 1 ≤ 2 * ((G j).order : ℝ) := by
      exact_mod_cast hgap
    have hquot : (1/5 : ℝ) ≤ ((G j).order : ℝ) / ((j : ℝ) + 1) := by
      have hnear := (G j).near
      have hdiv : (1 / ((j : ℝ) + 1)) * ((G j).order : ℝ) =
          ((G j).order : ℝ) / ((j : ℝ) + 1) := by ring
      rw [sub_mul, hdiv] at hnear
      linarith only [hgapR, hnear]
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hreal : (j : ℝ) + 1 ≤ 5 * ((G j).order : ℝ) := by
      have h := (le_div_iff₀ hpos).mp hquot
      linarith only [h]
    exact_mod_cast hreal
  refine tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨5*m, ?_⟩
  intro j hj
  have h := hbound j
  omega

/-- A fixed graphon has a measurable independent set of maximal mass. -/
theorem independenceRatio_attained {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : Graphon X μ) :
    ∃ T : Set X, MeasurableSet T ∧ U.toAEEqFun =ᵐ[(μ.prod μ).restrict (T ×ˢ T)] 0 ∧
      kernelEnergy μ U.toAEEqFun (T.indicator (fun _ => (1 : ℝ))) = 0 ∧
      μ.real T = independenceRatio U := by
  let M := independentMasses μ U.toAEEqFun
  let c := independenceRatio U
  have hM : M.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp [kernelEnergy], by simp⟩
  have hb : BddAbove M := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, _, _, rfl⟩
    simpa [measureReal_def] using (measureReal_mono (μ := μ) (Set.subset_univ S))
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hnear (n : ℕ) : ∃ S : Set X, MeasurableSet S ∧
      kernelEnergy μ U.toAEEqFun (S.indicator (fun _ => (1 : ℝ))) = 0 ∧
      c - δ n ≤ μ.real S ∧ μ.real S ≤ c := by
    have hp : 0 < δ n := by dsimp [δ]; positivity
    obtain ⟨m, hm, hlt⟩ := exists_lt_of_lt_csSup hM (sub_lt_self c hp)
    have hle : m ≤ c := le_csSup hb hm
    obtain ⟨S, hS, hz, rfl⟩ := hm
    exact ⟨S, hS, hz, hlt.le, hle⟩
  choose S hS hz hlo hhi using hnear
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => c - δ n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hδ
  have hm := tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlo hhi
  obtain ⟨T, hT, hTzero, he, hc⟩ :=
    independent_mass_of_comparisons μ (fun _ => U) U S hS hz c hm (by
      intro ε hε
      refine ⟨0, fun _ _ => ⟨MeasurableEquiv.refl X, MeasurePreserving.id μ, ?_⟩⟩
      change Graphon.cutNormDiff (U.pullback id (MeasurePreserving.id μ)) U < ε
      rwa [Graphon.pullback_id, Graphon.cutNormDiff_self])
  exact ⟨T, hT, hTzero, he, le_antisymm (le_csSup hb ⟨T, hT, he, rfl⟩) hc⟩

/-- Failure of the finite strip yields one triangle-free limit satisfying
both the independence lower bound and the fractional-half energy lower bound. -/
theorem strip_failure_boundary_limit (hf : ¬ ExistentialIndependenceStrip.{0}) :
    ∃ (G : ∀ j, NearBoundaryGraph j) (U : GraphonI) (k : ℕ → ℕ),
      StrictMono k ∧ Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
      2/5 ≤ independenceRatio U ∧ 1/50 ≤ halfInf volume U.toAEEqFun ∧
      Tendsto (fun j => (G (k j)).order) atTop atTop ∧
      Tendsto (fun j => halfInf volume (sequenceGraphon G (k j)).toAEEqFun)
        atTop (𝓝 (halfInf volume U.toAEEqFun)) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (e : I ≃ᵐ I) (he : MeasurePreserving e volume volume),
          Graphon.cutNormDiff ((sequenceGraphon G (k n)).pullback e he) U < ε := by
  obtain ⟨G, U, k, hk, ht, ha, hb, hc⟩ := strip_failure_independent_limit hf
  exact ⟨G, U, k, hk, ht, ha,
    ge_of_tendsto' hb (fun j => sequenceGraphon_halfInf_ge G (k j)),
    (nearBoundary_order_tendsto G).comp hk.tendsto_atTop, hb, hc⟩

end Erdos128StripCompactness
