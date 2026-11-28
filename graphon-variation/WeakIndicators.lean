import PositiveSupport
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.Ultrafilter

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace Erdos128StripCompactness

/-- Banach–Alaoglu and real Riesz representation give a weak cluster
density for a sequence of indicators. A finer filter suffices here. -/
theorem weak_indicator_cluster {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : ℕ → Set X)
    (hS : ∀ n, MeasurableSet (S n)) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (f : X → ℝ),
      l ≤ atTop ∧ Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ T : Set X, MeasurableSet T →
        Tendsto (fun n => ∫ x in T, (S n).indicator (fun _ => (1 : ℝ)) x ∂μ)
          l (𝓝 (∫ x in T, f x ∂μ)) := by
  let H := Lp ℝ 2 μ
  let ind (T : Set X) (hT : MeasurableSet T) : H :=
    indicatorConstLp 2 hT (measure_ne_top μ T) 1
  let R := InnerProductSpace.toDual ℝ H
  let u (n : ℕ) : WeakDual ℝ H := (R (ind (S n) (hS n))).toWeakDual
  have hcoeff (T : Set X) (hT : MeasurableSet T) :
      ind T hT =ᵐ[μ] T.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hnorm (n : ℕ) : ‖ind (S n) (hS n)‖ ≤ 1 := by
    simpa [measureUnivNNReal, measure_univ] using (Lp.norm_le_of_ae_bound (f := ind (S n) (hS n)) (show (0 : ℝ) ≤ 1 by norm_num)
      (by
        filter_upwards [hcoeff (S n) (hS n)] with x hx
        rw [hx]
        by_cases h : x ∈ S n <;> simp [h]))
  have hball : Filter.map u atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ H) 1) := by
    rw [le_principal_iff]
    change ∀ᶠ n in (atTop : Filter ℕ), u n ∈ _
    exact Eventually.of_forall fun n => by
      change R (ind (S n) (hS n)) ∈ closedBall (0 : StrongDual ℝ H) 1
      rw [mem_closedBall, dist_zero_right, R.norm_map]
      exact hnorm n
  obtain ⟨z, _, hz⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1).exists_mapClusterPt hball
  obtain ⟨l, hlat, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hz
  let g : H := R.symm z.toStrongDual
  have hgmeas : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hgint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have integral_test (T : Set X) (hT : MeasurableSet T) :
      Tendsto (fun n => ∫ x in T, (S n).indicator (fun _ => (1 : ℝ)) x ∂μ)
        (l : Filter ℕ) (𝓝 (∫ x in T, g x ∂μ)) := by
    have hc := (WeakDual.eval_continuous (ind T hT)).continuousAt.tendsto.comp hlim
    have hEq (v : H) : R v (ind T hT) = ∫ x in T, v x ∂μ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact L2.inner_indicatorConstLp_one hT (measure_ne_top μ T) v
    change Tendsto (fun n => R (ind (S n) (hS n)) (ind T hT))
      (l : Filter ℕ) (𝓝 (z.toStrongDual (ind T hT))) at hc
    rw [← show R g = z.toStrongDual from R.apply_symm_apply _, hEq g] at hc
    simpa only [hEq] using hc.congr' (Eventually.of_forall fun n => by
      rw [hEq]
      exact integral_congr_ae (ae_restrict_of_ae (hcoeff (S n) (hS n))))
  let f : X → ℝ := fun x => max 0 (min 1 (g x))
  have hfi (n : ℕ) : Integrable ((S n).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hS n)
  have hf_nonneg : 0 ≤ᵐ[μ] g := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hgint
    intro T hT _
    exact ge_of_tendsto' (integral_test T hT) (fun n =>
      setIntegral_nonneg hT (fun x _ => by by_cases h : x ∈ S n <;> simp [h]))
  have hf_le : g ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    apply ae_le_of_forall_setIntegral_le hgint (integrable_const 1)
    intro T hT _
    exact le_of_tendsto' (integral_test T hT) (fun n =>
      setIntegral_mono_on (hfi n).integrableOn (integrable_const 1).integrableOn hT
        (fun x _ => by by_cases h : x ∈ S n <;> simp [h]))
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hf_nonneg, hf_le] with x hx hy
    exact (congrArg (max 0) (min_eq_right hy)).trans (max_eq_right hx)
  refine ⟨l, inferInstance, f, hlat, measurable_const.max (measurable_const.min hgmeas),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  intro T hT
  rw [integral_congr_ae (ae_restrict_of_ae hfg)]
  exact integral_test T hT

end Erdos128StripCompactness
