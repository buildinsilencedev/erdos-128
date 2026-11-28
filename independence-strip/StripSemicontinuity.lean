import StripLimit
import ProductLimits
import Mathlib.Topology.Order.LiminfLimsup

open MeasureTheory Filter Topology Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Strip

private theorem indicator_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W : X × X → ℝ) (S : Set X) (hS : MeasurableSet S) :
    kernelEnergy μ W (S.indicator (fun _ => (1 : ℝ))) =
      (∫ p in S ×ˢ S, W p ∂(μ.prod μ)) / 2 := by
  unfold kernelEnergy
  rw [← integral_indicator (hS.prod hS)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1,h2,mem_prod]

/-- The mass limit of independent sets survives comparison-specific
measure-preserving bijections with a fixed cut limit. -/
theorem independent_mass_of_comparisons {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : ℕ → Graphon X μ) (U : Graphon X μ)
    (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (hzero : ∀ n, kernelEnergy μ (W n).toAEEqFun ((S n).indicator (fun _ => (1 : ℝ))) = 0)
    (c : ℝ) (hmass : Tendsto (fun n => μ.real (S n)) atTop (𝓝 c))
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (f : X ≃ᵐ X) (hf : MeasurePreserving f μ μ),
          Graphon.cutNormDiff ((W n).pullback f hf) U < ε) :
    ∃ T : Set X, MeasurableSet T ∧ U.toAEEqFun =ᵐ[(μ.prod μ).restrict (T ×ˢ T)] 0 ∧
      kernelEnergy μ U.toAEEqFun (T.indicator (fun _ => (1 : ℝ))) = 0 ∧ c ≤ μ.real T := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hn (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hchoose (n : ℕ) : ∃ (k : ℕ) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ),
      n ≤ k ∧ Graphon.cutNormDiff ((W k).pullback e he) U < ε n := by
    obtain ⟨N, hN⟩ := hc (ε n) (hn n)
    obtain ⟨e, he, hclose⟩ := hN (max n N) (le_max_right _ _)
    exact ⟨_, e, he, le_max_left _ _, hclose⟩
  choose k e he hk hcut using hchoose
  let A (n : ℕ) := (e n) ⁻¹' S (k n)
  have hA (n : ℕ) : MeasurableSet (A n) := (hS (k n)).preimage (e n).measurable
  have hAmass (n : ℕ) : μ.real (A n) = μ.real (S (k n)) := by
    exact (he n).measureReal_preimage (hS (k n)).nullMeasurableSet
  have hk_lim : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hAmass_lim : Tendsto (fun n => μ.real (A n)) atTop (𝓝 c) := by
    simp_rw [hAmass]
    exact hmass.comp hk_lim
  have hAzero (n : ℕ) :
      kernelEnergy μ ((W (k n)).pullback (e n) (he n)).toAEEqFun
        ((A n).indicator (fun _ => (1 : ℝ))) = 0 := by
    have hInd : (A n).indicator (fun _ => (1 : ℝ)) =
        ((S (k n)).indicator (fun _ => (1 : ℝ))) ∘ (e n) := by
      funext x
      by_cases hx : (e n) x ∈ S (k n) <;> simp [A, hx]
    rw [hInd, graphon_energy_pullback, hzero]
  let V : X × X → ℝ := fun p => max 0 (min 1 (U.toAEEqFun p))
  have hV : Measurable V := measurable_const.max (measurable_const.min U.toAEEqFun.measurable)
  have hVb (p : X × X) : 0 ≤ V p ∧ V p ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hVU : V =ᵐ[μ.prod μ] U.toAEEqFun := by
    filter_upwards [U.ae_mem_Icc] with p hp
    exact (congrArg (max 0) (min_eq_right hp.2)).trans (max_eq_right hp.1)
  have hVe (f : X → ℝ) : kernelEnergy μ V f = kernelEnergy μ U.toAEEqFun f := by
    unfold kernelEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hVU] with p hp using by rw [hp]
  have hbound (n : ℕ) : |kernelEnergy μ V ((A n).indicator (fun _ => (1 : ℝ)))| ≤ ε n / 2 := by
    let B := (W (k n)).pullback (e n) (he n)
    have hr := Graphon.abs_rectIntegralDiff_le B U (hA n) (hA n)
    have heq : Graphon.rectIntegralDiff B U (A n) (A n) =
        2 * (kernelEnergy μ B.toAEEqFun ((A n).indicator (fun _ => (1 : ℝ))) -
        kernelEnergy μ U.toAEEqFun ((A n).indicator (fun _ => (1 : ℝ)))) := by
      unfold Graphon.rectIntegralDiff
      rw [integral_sub (SymmKernel.graphon_integrable B).integrableOn
        (SymmKernel.graphon_integrable U).integrableOn,
        indicator_energy μ _ _ (hA n), indicator_energy μ _ _ (hA n)]
      ring
    rw [heq, hAzero n, zero_sub, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hr
    rw [hVe]
    linarith only [hr, hcut n]
  have henergy : Tendsto (fun n => kernelEnergy μ V ((A n).indicator (fun _ => (1 : ℝ))))
      atTop (𝓝 0) := by
    have heps : Tendsto (fun n => ε n / 2) atTop (𝓝 0) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    apply Metric.tendsto_atTop.mpr
    intro d hd
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp heps d hd
    refine ⟨N, fun n hn' => ?_⟩
    have hh := hN n hn'
    have hεn : 0 ≤ ε n / 2 := div_nonneg (hn n).le (by norm_num)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hεn] at hh
    rw [Real.dist_eq, sub_zero]
    exact (hbound n).trans_lt hh
  obtain ⟨l, hl, g, hlat, hg, hgb, htest⟩ := weak_indicator_cluster μ A hA
  letI : l.NeBot := hl
  have hgzero := zero_energy_of_product_tests μ V hV hVb
    (fun n => (A n).indicator (fun _ => (1 : ℝ))) g
    (fun n => measurable_const.indicator (hA n)) hg
    (fun n x => by by_cases hx : x ∈ A n <;> simp [hx]) hgb htest (henergy.mono_left hlat)
  have hgmass : (∫ x, g x ∂μ) = c := by
    have hu := htest univ MeasurableSet.univ
    have hInt (n : ℕ) : (∫ x, (A n).indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real (A n) := by
      simp [integral_indicator_const _ (hA n)]
    simp only [setIntegral_univ, hInt] at hu
    exact tendsto_nhds_unique hu (hAmass_lim.mono_left hlat)
  obtain ⟨T, hT, hTzero, hTmass⟩ := independent_support_of_zero_energy μ V hV hVb g hg hgb hgzero
  have hVU' : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (T ×ˢ T)] V := ae_restrict_of_ae hVU.symm
  refine ⟨T, hT, hVU'.trans hTzero, ?_, hgmass ▸ hTmass⟩
  rw [← hVe]
  exact (indicator_energy_zero_iff μ V hV hVb T hT).mpr hTzero

/-- Supremal mass of a measurable independent set in a graphon. -/
def independenceRatio {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (W : Graphon X μ) : ℝ := sSup (independentMasses μ W.toAEEqFun)

private theorem independent_masses_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (W : Graphon X μ) :
    BddAbove (independentMasses μ W.toAEEqFun) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨S, _, _, rfl⟩
  simpa [measureReal_def] using (measureReal_mono (μ := μ) (subset_univ S))

private theorem zero_mem_independent_masses {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (W : Graphon X μ) :
    0 ∈ independentMasses μ W.toAEEqFun := by
  exact ⟨∅, MeasurableSet.empty, by simp [kernelEnergy], by simp⟩

/-- Independence is upper semicontinuous for comparison-specific cut
convergence to a fixed graphon via measure-preserving equivalences. -/
theorem independence_limsup_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (W : ℕ → Graphon X μ) (U : Graphon X μ)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ),
          Graphon.cutNormDiff ((W n).pullback e he) U < ε) :
    limsup (fun n => independenceRatio (W n)) atTop ≤ independenceRatio U := by
  have hlo (n : ℕ) : 0 ≤ independenceRatio (W n) :=
    le_csSup (independent_masses_bounded (W n)) (zero_mem_independent_masses (W n))
  have hhi (n : ℕ) : independenceRatio (W n) ≤ 1 := by
    apply csSup_le ⟨0, zero_mem_independent_masses (W n)⟩
    rintro _ ⟨S, _, _, rfl⟩
    simpa [measureReal_def] using (measureReal_mono (μ := μ) (subset_univ S))
  let c := limsup (fun n => independenceRatio (W n)) atTop
  obtain ⟨k, hlim, hk⟩ := exists_seq_tendsto_limsup (u := fun n => independenceRatio (W n))
    (isCoboundedUnder_le_of_le atTop hlo) (isBoundedUnder_of_eventually_le (Eventually.of_forall hhi))
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hchoose (n : ℕ) : ∃ S : Set X, MeasurableSet S ∧
      kernelEnergy μ (W (k n)).toAEEqFun (S.indicator (fun _ => (1 : ℝ))) = 0 ∧
      independenceRatio (W (k n)) - δ n ≤ μ.real S ∧ μ.real S ≤ independenceRatio (W (k n)) := by
    have hd : 0 < δ n := by dsimp [δ]; positivity
    obtain ⟨m, hm, hlt⟩ := exists_lt_of_lt_csSup
      ⟨0, zero_mem_independent_masses (W (k n))⟩
      (sub_lt_self (independenceRatio (W (k n))) hd)
    have hupper := le_csSup (independent_masses_bounded (W (k n))) hm
    obtain ⟨S, hS, hzero, rfl⟩ := hm
    exact ⟨S, hS, hzero, hlt.le, hupper⟩
  choose S hS hzero hlow hhigh using hchoose
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub : Tendsto (fun n => independenceRatio (W (k n)) - δ n) atTop (𝓝 c) := by
    simpa [c, Function.comp_def] using hlim.sub hδ
  have hm : Tendsto (fun n => μ.real (S n)) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsub hlim hlow hhigh
  have hcompare : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      ∃ (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ),
        Graphon.cutNormDiff ((W (k n)).pullback e he) U < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hk.eventually_ge_atTop N)
    exact ⟨M, fun n hn => hN (k n) (hM n hn)⟩
  obtain ⟨T, hT, _, hTzero, hTmass⟩ :=
    independent_mass_of_comparisons μ (W ∘ k) U S hS hzero c hm hcompare
  exact hTmass.trans (le_csSup (independent_masses_bounded U) ⟨T, hT, hTzero, rfl⟩)

/-- If the finite strip fails, its compact limit has independence at least two fifths. -/
theorem strip_failure_independent_limit (hf : ¬ Erdos128Release.ExistentialIndependenceStrip.{0}) :
    ∃ (G : ∀ j, Erdos128Release.NearBoundaryGraph j) (U : GraphonI) (k : ℕ → ℕ),
      StrictMono k ∧ Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
      2 / 5 ≤ independenceRatio U ∧
      Tendsto (fun j => halfInf volume (sequenceGraphon G (k j)).toAEEqFun)
        atTop (𝓝 (halfInf volume U.toAEEqFun)) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (e : I ≃ᵐ I) (he : MeasurePreserving e volume volume),
          Graphon.cutNormDiff ((sequenceGraphon G (k n)).pullback e he) U < ε := by
  obtain ⟨G, U, k, hk, ht, ha, hb, hc⟩ := strip_failure_triangle_limit hf
  have ha' : Tendsto (fun n => independenceRatio (sequenceGraphon G (k n))) atTop (𝓝 (2 / 5)) := ha
  have h := independence_limsup_le volume (fun n => sequenceGraphon G (k n)) U hc
  rw [ha'.limsup_eq] at h
  exact ⟨G, U, k, hk, ht, h, hb, hc⟩

end Erdos128StripCompactness
