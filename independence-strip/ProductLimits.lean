import WeakIndicators
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Filter Topology Set

namespace Erdos128StripCompactness

open Erdos128Strip

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private def pairDensity (f : X → ℝ) (p : X × X) : ℝ := f p.1 * f p.2

private theorem pair_bounds {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : X × X) :
    0 ≤ pairDensity f p ∧ pairDensity f p ≤ 1 :=
  ⟨mul_nonneg (hf _).1 (hf _).1, by
    simpa [pairDensity] using
      mul_le_mul (hf p.1).2 (hf p.2).2 (hf p.2).1 (show (0 : ℝ) ≤ 1 by norm_num)⟩

private theorem pair_integrable {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable (pairDensity f) (μ.prod μ) := by
  apply Integrable.of_bound ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable 1
  exact Eventually.of_forall fun p => by
    show |pairDensity f p| ≤ 1
    rw [abs_of_nonneg (pair_bounds hb p).1]
    exact (pair_bounds hb p).2

/-- Rectangle tests extend to all measurable sets for the uniformly bounded tensor densities. -/
theorem product_test_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hfb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hl : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun i => ∫ x in S, f i x ∂μ) l (𝓝 (∫ x in S, g x ∂μ))) :
    ∀ E : Set (X × X), MeasurableSet E →
      Tendsto (fun i => ∫ p in E, pairDensity (f i) p ∂(μ.prod μ)) l
        (𝓝 (∫ p in E, pairDensity g p ∂(μ.prod μ))) := by
  have hfi i := pair_integrable μ (hf i) (hfb i)
  have hgi := pair_integrable μ hg hgb
  have hrect (a : X → ℝ) (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      (∫ p in S ×ˢ T, pairDensity a p ∂(μ.prod μ)) =
        (∫ x in S, a x ∂μ) * ∫ y in T, a y ∂μ := by
    rw [← Measure.prod_restrict S T]
    exact integral_prod_mul a a
  have rect (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      Tendsto (fun i => ∫ p in S ×ˢ T, pairDensity (f i) p ∂(μ.prod μ)) l
        (𝓝 (∫ p in S ×ˢ T, pairDensity g p ∂(μ.prod μ))) := by
    simp_rw [hrect _ S T hS hT]
    exact (hl S hS).mul (hl T hT)
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  · rintro _ ⟨S, hS, T, hT, rfl⟩
    exact rect S T hS hT
  · intro E hE ih
    have univ_tendsto := rect univ univ MeasurableSet.univ MeasurableSet.univ
    simp only [univ_prod_univ, setIntegral_univ] at univ_tendsto
    have sub_compl {a : X × X → ℝ} (hi : Integrable a (μ.prod μ)) :
        ∫ p in Eᶜ, a p ∂(μ.prod μ) =
          (∫ p, a p ∂(μ.prod μ)) - ∫ p in E, a p ∂(μ.prod μ) := by
      have h := integral_add_compl hE hi
      linarith
    simp_rw [sub_compl (hfi _), sub_compl hgi]
    exact univ_tendsto.sub ih
  · intro E hdisj hE ih
    have hsum : Summable (fun n => (μ.prod μ (E n)).toReal) := by
      apply ENNReal.summable_toReal
      rw [← measure_iUnion hdisj hE]
      exact measure_ne_top _ _
    have hbound (i : ι) (n : ℕ) : ‖∫ p in E n, pairDensity (f i) p ∂(μ.prod μ)‖ ≤
        (μ.prod μ (E n)).toReal := by
      simpa only [one_mul, measureReal_def] using (norm_setIntegral_le_of_norm_le_const_ae
        (μ := μ.prod μ) (s := E n) (f := pairDensity (f i)) (C := 1) (measure_lt_top _ _)
        (Eventually.of_forall (fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pair_bounds (hfb i) p).1]
          exact (pair_bounds (hfb i) p).2)))
    simp_rw [integral_iUnion hE hdisj (hfi _).integrableOn,
      integral_iUnion hE hdisj hgi.integrableOn]
    exact tendsto_tsum_of_dominated_convergence hsum ih
      (Eventually.of_forall fun i n => hbound i n)

/-- In the zero-energy case, set tests on the positive level sets of the
kernel suffice to pass the fixed quadratic energy to the limit. -/
theorem zero_energy_of_product_tests {ι : Type*} {l : Filter ι} [l.NeBot]
    (W : X × X → ℝ) (hW : Measurable W) (hWb : ∀ p, 0 ≤ W p ∧ W p ≤ 1)
    (f : ι → X → ℝ) (g : X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hfb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hl : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun i => ∫ x in S, f i x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    (hz : Tendsto (fun i => kernelEnergy μ W (f i)) l (𝓝 0)) :
    kernelEnergy μ W g = 0 := by
  have hpair := product_test_tendsto μ f g hf hg hfb hgb hl
  have hmul_int (a : X → ℝ) (ha : Measurable a)
      (hab : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
      Integrable (fun p => W p * pairDensity a p) (μ.prod μ) := by
    apply Integrable.of_bound (hW.mul ((ha.comp measurable_fst).mul
      (ha.comp measurable_snd))).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      show |W p * pairDensity a p| ≤ 1
      rw [abs_of_nonneg (mul_nonneg (hWb p).1 (pair_bounds hab p).1)]
      simpa using mul_le_mul (hWb p).2 (pair_bounds hab p).2 (pair_bounds hab p).1
        (show (0 : ℝ) ≤ 1 by norm_num)
  have henergy (a : X → ℝ) : (∫ p, W p * pairDensity a p ∂(μ.prod μ)) =
      2 * kernelEnergy μ W a := by
    unfold kernelEnergy
    simp_rw [pairDensity, ← mul_assoc]
    ring
  have hlev (c : ℝ) (hc : 0 < c) :
      ∫ p in {p | c ≤ W p}, pairDensity g p ∂(μ.prod μ) = 0 := by
    let E : Set (X × X) := {p | c ≤ W p}
    have hE : MeasurableSet E := measurableSet_le measurable_const hW
    have ht := (hpair E hE).const_mul c
    have hz' := hz.const_mul 2
    simp only [mul_zero] at hz'
    have hlower := ge_of_tendsto' (hpair E hE) (fun i =>
      setIntegral_nonneg hE (fun p _ => (pair_bounds (hfb i) p).1))
    have hu := le_of_tendsto_of_tendsto' ht hz' (fun i => by
      rw [← integral_const_mul, ← henergy]
      calc ∫ p in E, c * pairDensity (f i) p ∂(μ.prod μ)
          ≤ ∫ p in E, W p * pairDensity (f i) p ∂(μ.prod μ) :=
            setIntegral_mono_on ((pair_integrable μ (hf i) (hfb i)).const_mul c).integrableOn
              (hmul_int (f i) (hf i) (hfb i)).integrableOn hE
              (fun p hp => mul_le_mul_of_nonneg_right hp (pair_bounds (hfb i) p).1)
        _ ≤ ∫ p, W p * pairDensity (f i) p ∂(μ.prod μ) :=
          setIntegral_le_integral (hmul_int (f i) (hf i) (hfb i))
            (Eventually.of_forall fun p => mul_nonneg (hWb p).1 (pair_bounds (hfb i) p).1))
    exact le_antisymm (nonpos_of_mul_nonpos_right hu hc) hlower
  have hnonneg : 0 ≤ ∫ p, W p * pairDensity g p ∂(μ.prod μ) :=
    integral_nonneg fun p => mul_nonneg (hWb p).1 (pair_bounds hgb p).1
  have hu : (∫ p, W p * pairDensity g p ∂(μ.prod μ)) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro c hc
    let E : Set (X × X) := {p | c ≤ W p}
    have hE : MeasurableSet E := measurableSet_le measurable_const hW
    have hzero : ∫ p in E, pairDensity g p ∂(μ.prod μ) = 0 := hlev c hc
    calc ∫ p, W p * pairDensity g p ∂(μ.prod μ)
        ≤ ∫ p, (c + E.indicator (pairDensity g) p) ∂(μ.prod μ) := by
          apply integral_mono (hmul_int g hg hgb) ((integrable_const c).add
            ((pair_integrable μ hg hgb).indicator hE))
          intro p
          change W p * pairDensity g p ≤ c + E.indicator (pairDensity g) p
          by_cases hp : p ∈ E
          · simp only [Set.indicator_of_mem hp]
            have hle : W p * pairDensity g p ≤ pairDensity g p := by
              simpa using mul_le_mul_of_nonneg_right (hWb p).2 (pair_bounds hgb p).1
            linarith
          · simp only [Set.indicator_of_notMem hp, add_zero]
            calc W p * pairDensity g p ≤ c * pairDensity g p :=
                  mul_le_mul_of_nonneg_right (le_of_not_ge hp) (pair_bounds hgb p).1
              _ ≤ c := by simpa using mul_le_mul_of_nonneg_left (pair_bounds hgb p).2 hc.le
      _ = 0 + c := by
        rw [integral_add (integrable_const c) ((pair_integrable μ hg hgb).indicator hE),
          integral_indicator hE, hzero]
        simp
  linarith only [henergy g, hu, hnonneg]

end Erdos128StripCompactness
