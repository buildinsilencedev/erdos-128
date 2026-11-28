import ProductLimits
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal BigOperators

namespace Erdos128Variation

noncomputable section

def Profile {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem profile_integrable {f : X → ℝ} (hf : Profile f) : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1 (Eventually.of_forall fun x =>
    by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1] using (hf.2 x).2)

theorem weak_profile_cluster {ι : Type*} (l₀ : Filter ι) [l₀.NeBot]
    (f : ι → X → ℝ) (hf : ∀ j, Profile (f j)) :
    ∃ (l : Filter ι) (_ : l.NeBot) (g : X → ℝ),
      l ≤ l₀ ∧ Profile g ∧
      ∀ T : Set X, MeasurableSet T →
        Tendsto (fun j => ∫ x in T, f j x ∂μ) l (𝓝 (∫ x in T, g x ∂μ)) := by
  let H := Lp ℝ 2 μ
  let ind (T : Set X) (hT : MeasurableSet T) : H :=
    indicatorConstLp 2 hT (measure_ne_top μ T) 1
  let R := InnerProductSpace.toDual ℝ H
  have hbound (j : ι) : ∀ᵐ x ∂μ, ‖f j x‖ ≤ 1 := Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg ((hf j).2 x).1] using ((hf j).2 x).2
  have hmem (j : ι) : MemLp (f j) 2 μ :=
    MemLp.of_bound (hf j).1.aestronglyMeasurable 1 (hbound j)
  let v (j : ι) : H := (hmem j).toLp (f j)
  have hv (j : ι) : v j =ᵐ[μ] f j := (hmem j).coeFn_toLp
  let u (j : ι) : WeakDual ℝ H := (R (v j)).toWeakDual
  have hnorm (j : ι) : ‖v j‖ ≤ 1 := by
    have hb : ∀ᵐ x ∂μ, ‖v j x‖ ≤ 1 := by
      filter_upwards [hv j, hbound j] with x hh hx
      simpa only [hh] using hx
    simpa [measureUnivNNReal, measure_univ] using
      (Lp.norm_le_of_ae_bound (f := v j) (show (0 : ℝ) ≤ 1 by norm_num) hb)
  have hball : Filter.map u l₀ ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ H) 1) := by
    rw [le_principal_iff]
    change ∀ᶠ j in l₀, u j ∈ _
    exact Eventually.of_forall fun j => by
      change R (v j) ∈ closedBall (0 : StrongDual ℝ H) 1
      rw [mem_closedBall, dist_zero_right, R.norm_map]
      exact hnorm j
  obtain ⟨z, _, hz⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 1).exists_mapClusterPt hball
  obtain ⟨l, hlat, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hz
  let g : H := R.symm z.toStrongDual
  have hgmeas : Measurable g := (Lp.stronglyMeasurable g).measurable
  have hgint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have integral_test (T : Set X) (hT : MeasurableSet T) :
      Tendsto (fun j => ∫ x in T, f j x ∂μ) (l : Filter ι) (𝓝 (∫ x in T, g x ∂μ)) := by
    have hc := (WeakDual.eval_continuous (ind T hT)).continuousAt.tendsto.comp hlim
    have hEq (a : H) : R a (ind T hT) = ∫ x in T, a x ∂μ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact L2.inner_indicatorConstLp_one hT (measure_ne_top μ T) a
    change Tendsto (fun j => R (v j) (ind T hT))
      (l : Filter ι) (𝓝 (z.toStrongDual (ind T hT))) at hc
    rw [← show R g = z.toStrongDual from R.apply_symm_apply _, hEq g] at hc
    apply hc.congr' (Eventually.of_forall fun j => ?_)
    rw [hEq]
    exact integral_congr_ae (ae_restrict_of_ae (hv j))
  have hg0 : 0 ≤ᵐ[μ] g := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hgint
    intro T hT _
    exact ge_of_tendsto' (integral_test T hT) (fun j =>
      setIntegral_nonneg hT (fun x _ => ((hf j).2 x).1))
  have hg1 : g ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    apply ae_le_of_forall_setIntegral_le hgint (integrable_const 1)
    intro T hT _
    exact le_of_tendsto' (integral_test T hT) (fun j =>
      setIntegral_mono_on (profile_integrable μ (hf j)).integrableOn
        (integrable_const 1).integrableOn hT (fun x _ => ((hf j).2 x).2))
  let k : X → ℝ := fun x => max 0 (min 1 (g x))
  have hkg : k =ᵐ[μ] g := by
    filter_upwards [hg0, hg1] with x hx hy
    exact (congrArg (max 0) (min_eq_right hy)).trans (max_eq_right hx)
  refine ⟨l, inferInstance, k, hlat,
    ⟨measurable_const.max (measurable_const.min hgmeas),
     fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, ?_⟩
  intro T hT
  rw [integral_congr_ae (ae_restrict_of_ae hkg)]
  exact integral_test T hT

/-- Measurable-set tests determine integration against every integrable test
on profiles bounded by one. This works along arbitrary filters. -/
theorem weighted_test_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ) (hf : ∀ j, Profile (f j)) (hg : Profile g)
    (ht : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, f j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    (K : X → ℝ) (hK : Integrable K μ) :
    Tendsto (fun j => ∫ x, K x * f j x ∂μ) l (𝓝 (∫ x, K x * g x ∂μ)) := by
  classical
  have kmul {L u : X → ℝ} (hL : Integrable L μ) (hu : Profile u) :
      Integrable (fun x => L x * u x) μ :=
    hL.mul_bdd hu.1.aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hu.2 x).1] using (hu.2 x).2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS, hSint⟩ := (memLp_one_iff_integrable.mpr hK).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ε := ENNReal.ofReal (ε / 3)) (by positivity)
  have hsint : Integrable (⇑S) μ := memLp_one_iff_integrable.mp hSint
  have hsmall : (∫ x, ‖K x - S x‖ ∂μ) < ε / 3 := by
    rw [eLpNorm_one_eq_lintegral_enorm (hK.sub hsint).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hK.sub hsint)] at hS
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ε / 3)).mp hS
  have herr {u : X → ℝ} (hu : Profile u) :
      |(∫ x, K x * u x ∂μ) - ∫ x, S x * u x ∂μ| < ε/3 := by
    rw [← integral_sub (kmul hK hu) (kmul hsint hu), ← Real.norm_eq_abs]
    apply lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
    have hi : Integrable (fun x => K x * u x - S x * u x) μ :=
      (kmul hK hu).sub (kmul hsint hu)
    refine (integral_mono hi.norm (hK.sub hsint).norm (fun x => ?_)).trans_lt hsmall
    rw [← sub_mul, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hu.2 x).1] using (hu.2 x).2
  have sexpand (u : X → ℝ) (hu : Profile u) :
      (∫ x, S x * u x ∂μ) =
        ∑ c ∈ S.range, c * ∫ x in S ⁻¹' {c}, u x ∂μ := by
    let D (c : ℝ) := fun x => c * (S ⁻¹' {c}).indicator u x
    have hi (c : ℝ) : Integrable (D c) μ :=
      ((profile_integrable μ hu).indicator (S.measurableSet_fiber c)).const_mul c
    calc
      (∫ x, S x * u x ∂μ) = ∫ x, ∑ c ∈ S.range, D c x ∂μ := by
        congr 1
        funext x
        rw [Finset.sum_eq_single (S x)]
        · simp [D]
        · intro c _ hc
          simp [D, Set.indicator_of_notMem, hc.symm]
        · exact fun h => (h (S.mem_range_self x)).elim
      _ = ∑ c ∈ S.range, ∫ x, D c x ∂μ :=
        integral_finsetSum _ (fun c _ => hi c)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        rw [show D c = (fun x => c * (S ⁻¹' {c}).indicator u x) from rfl,
          integral_const_mul, integral_indicator (S.measurableSet_fiber c)]
  have hsT : Tendsto (fun j => ∫ x, S x * f j x ∂μ) l (𝓝 (∫ x, S x * g x ∂μ)) := by
    simp_rw [sexpand _ (hf _)]
    rw [sexpand _ hg]
    exact tendsto_finsetSum _ (fun c _ => (ht _ (S.measurableSet_fiber c)).const_mul c)
  filter_upwards [Metric.tendsto_nhds.mp hsT (ε/3) (by linarith)] with j hj
  have h₁ := herr (hf j)
  have h₂ := herr hg
  rw [Real.dist_eq] at hj ⊢
  calc |(∫ x, K x * f j x ∂μ) - ∫ x, K x * g x ∂μ|
      ≤ |(∫ x, K x * f j x ∂μ) - ∫ x, S x * f j x ∂μ| +
        |(∫ x, S x * f j x ∂μ) - ∫ x, S x * g x ∂μ| +
        |(∫ x, K x * g x ∂μ) - ∫ x, S x * g x ∂μ| := by
        rw [← abs_neg ((∫ x, K x * g x ∂μ) - ∫ x, S x * g x ∂μ), neg_sub]
        have H := abs_sub_le (∫ x, K x * f j x ∂μ) (∫ x, S x * f j x ∂μ)
          (∫ x, K x * g x ∂μ)
        have J := abs_sub_le (∫ x, S x * f j x ∂μ) (∫ x, S x * g x ∂μ)
          (∫ x, K x * g x ∂μ)
        linarith only [H, J]
    _ < ε := by linarith

open Erdos128Strip

def Tensor (f : X → ℝ) (p : X × X) : ℝ := f p.1 * f p.2

theorem profile_tensor {f : X → ℝ} (hf : Profile f) : Profile (Tensor f) :=
  ⟨(hf.1.comp measurable_fst).mul (hf.1.comp measurable_snd), fun p =>
    ⟨mul_nonneg (hf.2 _).1 (hf.2 _).1, by
      simpa [Tensor] using mul_le_mul (hf.2 p.1).2 (hf.2 p.2).2
        (hf.2 p.2).1 zero_le_one⟩⟩

theorem kernel_energy_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ) (hf : ∀ j, Profile (f j)) (hg : Profile g)
    (ht : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, f j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    (W : X × X → ℝ) (hW : Profile W) :
    Tendsto (fun j => kernelEnergy μ W (f j)) l (𝓝 (kernelEnergy μ W g)) := by
  have hprod : ∀ S : Set (X × X), MeasurableSet S →
      Tendsto (fun j => ∫ x in S, Tensor (f j) x ∂(μ.prod μ)) l
        (𝓝 (∫ x in S, Tensor g x ∂(μ.prod μ))) :=
    Erdos128StripCompactness.product_test_tendsto μ f g
      (fun j => (hf j).1) hg.1 (fun j => (hf j).2) hg.2 ht
  have h := weighted_test_tendsto (μ.prod μ) (fun j => Tensor (f j)) (Tensor g)
    (fun j => profile_tensor (hf j)) (profile_tensor hg) hprod W
    (profile_integrable (μ.prod μ) hW)
  simpa only [kernelEnergy, Tensor, mul_assoc] using h.div_const 2

theorem kernel_energy_nonneg {W : X × X → ℝ} (hW : Profile W)
    {f : X → ℝ} (hf : Profile f) : 0 ≤ kernelEnergy μ W f := by
  unfold kernelEnergy
  exact div_nonneg (integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (hW.2 p).1 (hf.2 p.1).1) (hf.2 p.2).1) (by norm_num)

theorem half_value_attained (W : X × X → ℝ) (hW : Profile W) :
    ∃ f, kernelHalf μ f ∧ kernelEnergy μ W f = halfInf μ W := by
  let A : Set ℝ := {q | ∃ f, kernelHalf μ f ∧ kernelEnergy μ W f = q}
  have hlo : BddBelow A := ⟨0, by
    rintro _ ⟨f, hf, rfl⟩
    exact kernel_energy_nonneg μ hW ⟨hf.1, hf.2.1⟩⟩
  have hne : A.Nonempty := ⟨_, fun _ => (1/2 : ℝ),
    ⟨measurable_const, fun _ => by norm_num, by simp⟩, rfl⟩
  have hseq (n : ℕ) : ∃ f, kernelHalf μ f ∧
      kernelEnergy μ W f < sInf A + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨f, hf, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne
      (show sInf A < sInf A + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨f, hf, hz⟩
  choose f hf hcost using hseq
  obtain ⟨l, hl, g, hlat, hg, htest⟩ :=
    weak_profile_cluster μ atTop f (fun n => ⟨(hf n).1, (hf n).2.1⟩)
  letI := hl
  have hmu := htest Set.univ MeasurableSet.univ
  simp only [setIntegral_univ, (hf _).2.2] at hmu
  have hmass : (∫ x, g x ∂μ) = (1/2 : ℝ) :=
    tendsto_nhds_unique hmu tendsto_const_nhds
  have hlim : Tendsto (fun n => kernelEnergy μ W (f n)) l (𝓝 (sInf A)) := by
    have ht : Tendsto (fun n : ℕ => sInf A + 1 / ((n : ℝ) + 1))
        l (𝓝 (sInf A)) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := sInf A)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mono_left hlat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro n
      exact csInf_le hlo ⟨f n, hf n, rfl⟩
    · exact fun n => (hcost n).le
  exact ⟨g, ⟨hg.1, hg.2, hmass⟩,
    tendsto_nhds_unique (kernel_energy_tendsto μ f g (fun n => ⟨(hf n).1, (hf n).2.1⟩)
      hg htest W hW) hlim⟩

theorem indicator_limit_L1 {ι : Type*} {l : Filter ι} (f : ι → X → ℝ)
    (hf : ∀ j, Profile (f j)) (S : Set X) (hS : MeasurableSet S)
    (ht : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun j => ∫ x in A, f j x ∂μ) l
        (𝓝 (∫ x in A, S.indicator (fun _ => (1 : ℝ)) x ∂μ))) :
    Tendsto (fun j => ∫ x, |f j x - S.indicator (fun _ => (1 : ℝ)) x| ∂μ)
      l (𝓝 0) := by
  have hi : Integrable (S.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hS
  have hval (j : ι) :
      (∫ x, |f j x - S.indicator (fun _ => (1 : ℝ)) x| ∂μ) =
      ((∫ x in S, (1 : ℝ) ∂μ) - ∫ x in S, f j x ∂μ) + ∫ x in Sᶜ, f j x ∂μ := by
    have hji : Integrable (fun x => |f j x - S.indicator (fun _ => (1 : ℝ)) x|) μ := by
      simpa only [Pi.sub_apply, Pi.abs_apply] using ((profile_integrable μ (hf j)).sub hi).abs
    rw [← integral_add_compl hS hji,
      ← integral_sub (integrable_const (1 : ℝ)).integrableOn
        (profile_integrable μ (hf j)).integrableOn]
    congr 1
    · apply setIntegral_congr_fun hS
      intro x hx
      simp only [Set.indicator_of_mem hx]
      rw [abs_of_nonpos (sub_nonpos.mpr ((hf j).2 x).2)]
      ring
    · apply setIntegral_congr_fun hS.compl
      intro x hx
      simp [Set.indicator_of_notMem hx, abs_of_nonneg ((hf j).2 x).1]
  have htS : (∫ x in S, S.indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∫ x in S, (1 : ℝ) ∂μ := by
    apply setIntegral_congr_fun hS
    intro x hx
    simp [hx]
  have htC : (∫ x in Sᶜ, S.indicator (fun _ => (1 : ℝ)) x ∂μ) = 0 := by
    calc
      _ = ∫ _ : X in Sᶜ, (0 : ℝ) ∂μ := ?_
      _ = 0 := by simp
    
    apply setIntegral_congr_fun hS.compl
    intro x hx
    simp [Set.indicator_of_notMem hx]
  simp_rw [hval]
  have hS' := ht S hS
  have hC' := ht Sᶜ hS.compl
  rw [htS] at hS'
  rw [htC] at hC'
  simpa only [sub_self, zero_add] using ((tendsto_const_nhds (x := ∫ x in S, (1 : ℝ) ∂μ)).sub hS').add hC'

theorem Profile.comp {Y : Type*} [MeasurableSpace Y] {f : X → ℝ} {g : Y → X}
    (hf : Profile f) (hg : Measurable g) : Profile (f ∘ g) :=
  ⟨hf.1.comp hg, fun y => hf.2 (g y)⟩

theorem Profile.mul {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    Profile (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun x => ⟨mul_nonneg (hf.2 x).1 (hg.2 x).1,
    (mul_le_mul (hf.2 x).2 (hg.2 x).2 (hg.2 x).1 zero_le_one).trans_eq (one_mul _)⟩⟩

def degree (W : X × X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, W (x,y) * f y ∂μ

theorem degree_profile {W : X × X → ℝ} (hW : Profile W) {f : X → ℝ} (hf : Profile f) :
    Profile (degree μ W f) := by
  refine ⟨((hW.1.mul (hf.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable, fun x => ?_⟩
  have h : Profile (fun y => W (x,y) * f y) :=
    (hW.comp (measurable_const.prodMk measurable_id)).mul hf
  exact ⟨integral_nonneg fun y => (h.2 y).1,
    (integral_mono (profile_integrable μ h) (integrable_const (1:ℝ))
      (fun y => (h.2 y).2)).trans_eq (by simp)⟩

/-- Kernel of the degree map followed by its adjoint. -/
def gramKernel (W : X × X → ℝ) (p : X × X) : ℝ :=
  ∫ x, W (x,p.1) * W (x,p.2) ∂μ

theorem gram_profile {W : X × X → ℝ} (hW : Profile W) : Profile (gramKernel μ W) := by
  have hA : Measurable (fun q : (X × X) × X => W (q.2,q.1.1) * W (q.2,q.1.2)) :=
    (hW.1.comp (measurable_snd.prodMk measurable_fst.fst)).mul
     (hW.1.comp (measurable_snd.prodMk measurable_fst.snd))
  refine ⟨(hA.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, fun p => ?_⟩
  have h : Profile (fun x => W (x,p.1) * W (x,p.2)) :=
    (hW.comp (measurable_id.prodMk measurable_const)).mul
      (hW.comp (measurable_id.prodMk measurable_const))
  exact ⟨integral_nonneg fun x => (h.2 x).1,
    (integral_mono (profile_integrable μ h) (integrable_const (1:ℝ))
      (fun x => (h.2 x).2)).trans_eq (by simp)⟩

theorem degree_sq_eq_energy {W : X × X → ℝ} (hW : Profile W)
    {f : X → ℝ} (hf : Profile f) :
    (∫ x, (degree μ W f x)^2 ∂μ) = 2 * kernelEnergy μ (gramKernel μ W) f := by
  let J (q : X × (X × X)) : ℝ := W (q.1,q.2.1) * W (q.1,q.2.2) * f q.2.1 * f q.2.2
  have hJ : Profile J := (((hW.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (hW.comp (measurable_fst.prodMk measurable_snd.snd))).mul
    (hf.comp measurable_snd.fst)).mul (hf.comp measurable_snd.snd)
  have hjI := profile_integrable (μ.prod (μ.prod μ)) hJ
  have hl (x : X) : (∫ p : X × X, J (x,p) ∂(μ.prod μ)) = (degree μ W f x)^2 := by
    unfold degree
    rw [pow_two, ← integral_prod_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp [J]; ring
  have hr (p : X × X) : (∫ x, J (x,p) ∂μ) =
      gramKernel μ W p * f p.1 * f p.2 := by
    unfold gramKernel
    rw [← integral_mul_const, ← integral_mul_const]
  calc
    (∫ x, (degree μ W f x)^2 ∂μ) = ∫ x, ∫ p : X × X, J (x,p) ∂(μ.prod μ) ∂μ := by
      simp_rw [hl]
    _ = ∫ q, J q ∂(μ.prod (μ.prod μ)) := (integral_prod J hjI).symm
    _ = ∫ p, ∫ x, J (x,p) ∂μ ∂(μ.prod μ) := integral_prod_symm J hjI
    _ = _ := by simp_rw [hr]; unfold kernelEnergy; ring

theorem degree_average {W : X × X → ℝ} (hW : Profile W)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) (x : X) :
    degree μ W (fun y => (f y + g y) / 2) x =
      (degree μ W f x + degree μ W g x) / 2 := by
  have hi (u : X → ℝ) (hu : Profile u) : Integrable (fun y => W (x,y)*u y) μ :=
    profile_integrable μ ((hW.comp (measurable_const.prodMk measurable_id)).mul hu)
  unfold degree
  rw [← integral_add (hi f hf) (hi g hg), ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

theorem profile_average {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    Profile (fun x => (f x + g x)/2) := by
  refine ⟨(hf.1.add hg.1).div_const _, fun x => ?_⟩
  constructor <;> linarith [(hf.2 x).1, (hf.2 x).2, (hg.2 x).1, (hg.2 x).2]

/-- Strong degree convergence from the strip project's measurable-set tests.
The proof works for every filter, by polarization with a bounded Gram kernel. -/
theorem degree_L2_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ) (hf : ∀ j, Profile (f j)) (hg : Profile g)
    (ht : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, f j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    (W : X × X → ℝ) (hW : Profile W) :
    Tendsto (fun j => ∫ x, (degree μ W (f j) x - degree μ W g x)^2 ∂μ)
      l (𝓝 0) := by
  let A (j : ι) (x : X) := (f j x+g x)/2
  have hA (j : ι) : Profile (A j) := profile_average (hf j) hg
  have ha : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, A j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)) := by
    intro S hS
    have h := ((ht S hS).add (tendsto_const_nhds
      (x := ∫ x in S, g x ∂μ))).div_const 2
    have he (j : ι) : (∫ x in S, A j x ∂μ) =
        ((∫ x in S, f j x ∂μ) + ∫ x in S, g x ∂μ)/2 := by
      unfold A
      rw [integral_div, integral_add (profile_integrable μ (hf j)).integrableOn
        (profile_integrable μ hg).integrableOn]
    simp_rw [he]
    have hc : ((∫ x in S, g x ∂μ) + ∫ x in S, g x ∂μ) / 2 = ∫ x in S, g x ∂μ := by ring
    simpa only [hc] using h
  have sqt (u : ι → X → ℝ) (hu : ∀ j, Profile (u j))
      (hu' : ∀ S : Set X, MeasurableSet S →
        Tendsto (fun j => ∫ x in S, u j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ))) :
      Tendsto (fun j => ∫ x, (degree μ W (u j) x)^2 ∂μ) l
        (𝓝 (∫ x, (degree μ W g x)^2 ∂μ)) := by
    simp_rw [degree_sq_eq_energy μ hW (hu _), degree_sq_eq_energy μ hW hg]
    exact (kernel_energy_tendsto μ u g hu hg hu' _ (gram_profile μ hW)).const_mul 2
  have ht1 := sqt f hf ht
  have ht2 := sqt A hA ha
  have hq {u : X → ℝ} (hu : Profile u) :
      Integrable (fun x => (degree μ W u x)^2) μ := by
    simpa only [pow_two] using (profile_integrable μ
      ((degree_profile μ hW hu).mul (degree_profile μ hW hu)))
  have he (j : ι) :
      (∫ x, (degree μ W (f j) x-degree μ W g x)^2 ∂μ) =
      (2*(∫ x, (degree μ W (f j) x)^2 ∂μ)+2*(∫ x, (degree μ W g x)^2 ∂μ)) -
        4*(∫ x, (degree μ W (A j) x)^2 ∂μ) := by
    have h1 : Integrable (fun x => 2 * (degree μ W (f j) x)^2) μ := (hq (hf j)).const_mul 2
    have h2 : Integrable (fun x => 2 * (degree μ W g x)^2) μ := (hq hg).const_mul 2
    have h3 : Integrable (fun x => 4 * (degree μ W (A j) x)^2) μ := (hq (hA j)).const_mul 4
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 h2]
    have hsub := integral_sub (h1.add h2) h3
    simp only [Pi.add_apply, Pi.sub_apply] at hsub
    rw [← hsub]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (degree μ W (f j) x - degree μ W g x)^2 =
        2 * (degree μ W (f j) x)^2 + 2 * (degree μ W g x)^2 -
          4 * (degree μ W (A j) x)^2
      rw [show degree μ W (A j) x = _ from degree_average μ hW (hf j) hg x]
      ring
  simp_rw [he]
  convert ((ht1.const_mul 2).add (tendsto_const_nhds
      (x := 2 * ∫ x, (degree μ W g x)^2 ∂μ))).sub (ht2.const_mul 4) using 1 <;> ring

theorem profile_complement {f : X → ℝ} (hf : Profile f) : Profile (fun x => 1-f x) :=
  ⟨measurable_const.sub hf.1, fun x => ⟨sub_nonneg.mpr (hf.2 x).2, sub_le_self _ (hf.2 x).1⟩⟩

theorem profile_indicator {f : X → ℝ} (hf : Profile f) {S : Set X} (hS : MeasurableSet S) :
    Profile (S.indicator f) :=
  ⟨hf.1.indicator hS, fun x => by
    by_cases hx : x ∈ S
    · simpa [hx] using hf.2 x
    · simp [hx]⟩

/-- Selecting an occupation with prescribed mass never requires splitting
a measurable atom: one scales the available density. -/
theorem select_capacity {f : X → ℝ} (hf : Profile f) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ ∫ x, f x ∂μ) :
    ∃ g, Profile g ∧ (∀ x, g x ≤ f x) ∧ (∫ x, g x ∂μ) = r := by
  by_cases hz : (∫ x, f x ∂μ) = 0
  · refine ⟨fun _ => 0, ⟨measurable_const, fun _ => by norm_num⟩, fun x => (hf.2 x).1, ?_⟩
    have hh : r = 0 := le_antisymm (hz ▸ hr') hr
    simp [hh]
  · let c := r / ∫ x, f x ∂μ
    have hp : 0 < ∫ x, f x ∂μ :=
      lt_of_le_of_ne (integral_nonneg fun x => (hf.2 x).1) (Ne.symm hz)
    have hc : 0 ≤ c ∧ c ≤ 1 := ⟨div_nonneg hr hp.le, (div_le_one hp).mpr hr'⟩
    refine ⟨fun x => c*f x, ⟨measurable_const.mul hf.1, fun x => ?_⟩, fun x => ?_, ?_⟩
    · exact ⟨mul_nonneg hc.1 (hf.2 x).1,
        (mul_le_mul_of_nonneg_right hc.2 (hf.2 x).1).trans_eq (one_mul _)
          |>.trans (hf.2 x).2⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hc.2 (hf.2 x).1
    · rw [integral_const_mul, div_mul_cancel₀ _ hz]

theorem select_on {f : X → ℝ} (hf : Profile f) {S : Set X} (hS : MeasurableSet S)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ ∫ x in S, f x ∂μ) :
    ∃ g, Profile g ∧ (∀ x, g x ≤ f x) ∧ (∀ x ∉ S, g x = 0) ∧
      (∫ x, g x ∂μ) = r := by
  obtain ⟨g,hg,hgf,hgm⟩ := select_capacity μ (profile_indicator hf hS) hr
    (by rwa [integral_indicator hS])
  refine ⟨g,hg,fun x => (hgf x).trans ?_, fun x hx => ?_,hgm⟩
  · by_cases hx : x ∈ S
    · simp [hx]
    · simpa [hx] using (hf.2 x).1
  · exact le_antisymm (by simpa [hx] using hgf x) (hg.2 x).1

def Bilinear (W : X × X → ℝ) (f g : X → ℝ) : ℝ :=
  ∫ p, W p * f p.1 * g p.2 ∂(μ.prod μ)

private theorem bi_integrable {W : X × X → ℝ} (hW : Profile W)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    Integrable (fun p : X × X => W p * f p.1 * g p.2) (μ.prod μ) :=
  profile_integrable _ ((hW.mul (hf.comp measurable_fst)).mul (hg.comp measurable_snd))

theorem bilinear_degree {W : X × X → ℝ} (hW : Profile W)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    Bilinear μ W f g = ∫ x, f x * degree μ W g x ∂μ := by
  unfold Bilinear degree
  rw [integral_prod _ (bi_integrable μ hW hf hg)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ y, W (x,y)*f x*g y ∂μ) = f x * ∫ y, W (x,y)*g y ∂μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring

theorem bilinear_symm {W : X × X → ℝ} (hW : ∀ x y, W (x,y) = W (y,x))
    (f g : X → ℝ) : Bilinear μ W f g = Bilinear μ W g f := by
  unfold Bilinear
  have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding (fun p : X × X => W p * f p.1 * g p.2)
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change W (p.2,p.1)*f p.2*g p.1 = _
    rw [hW p.2 p.1]
    ring

theorem energy_add_profile {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y) = W (y,x)) {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    kernelEnergy μ W (fun x => f x+g x) =
      kernelEnergy μ W f + (∫ x, g x * degree μ W f x ∂μ) + kernelEnergy μ W g := by
  have hcross := bilinear_degree μ hW hg hf
  rw [← hcross]
  have hpoly :
      (∫ p : X × X, W p * (f p.1+g p.1) * (f p.2+g p.2) ∂(μ.prod μ)) =
        Bilinear μ W f f + Bilinear μ W f g + Bilinear μ W g f + Bilinear μ W g g := by
    unfold Bilinear
    let a (p : X × X) := W p * f p.1 * f p.2
    let b (p : X × X) := W p * f p.1 * g p.2
    let c (p : X × X) := W p * g p.1 * f p.2
    let d (p : X × X) := W p * g p.1 * g p.2
    change _ = (∫ p, a p ∂(μ.prod μ)) + (∫ p, b p ∂(μ.prod μ)) +
      (∫ p, c p ∂(μ.prod μ)) + (∫ p, d p ∂(μ.prod μ))
    have ha : Integrable a (μ.prod μ) := bi_integrable μ hW hf hf
    have hb : Integrable b (μ.prod μ) := bi_integrable μ hW hf hg
    have hc : Integrable c (μ.prod μ) := bi_integrable μ hW hg hf
    have hd : Integrable d (μ.prod μ) := bi_integrable μ hW hg hg
    rw [← integral_add ha hb]
    have h2 := integral_add (ha.add hb) hc
    have h3 := integral_add ((ha.add hb).add hc) hd
    simp only [Pi.add_apply] at h2 h3
    rw [← h2, ← h3]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp [a, b, c, d]; ring
  change _ / 2 = Bilinear μ W f f / 2 + _ + Bilinear μ W g g / 2
  rw [hpoly, bilinear_symm μ hsym f g]
  ring

theorem energy_move_remainder {W : X × X → ℝ} (hW : Profile W)
    {r : X → ℝ} (hr : Profile r) :
    kernelEnergy μ W r ≤ (∫ x, r x ∂μ)^2 / 2 := by
  unfold kernelEnergy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [pow_two, ← integral_prod_mul]
  refine integral_mono (bi_integrable μ hW hr hr)
    (profile_integrable (μ.prod μ) (profile_tensor hr)) (fun p => ?_)
  exact mul_le_mul_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right (hW.2 p).2 (hr.2 p.1).1)
    (hr.2 p.2).1

theorem profile_sub {f r : X → ℝ} (hf : Profile f) (hr : Profile r)
    (h : ∀ x, r x ≤ f x) : Profile (fun x => f x - r x) :=
  ⟨hf.1.sub hr.1, fun x => ⟨sub_nonneg.mpr (h x), (sub_le_self _ (hr.2 x).1).trans (hf.2 x).2⟩⟩

theorem profile_add {f r : X → ℝ} (hf : Profile f) (hr : Profile r)
    (h : ∀ x, r x ≤ 1 - f x) : Profile (fun x => f x + r x) :=
  ⟨hf.1.add hr.1, fun x => ⟨add_nonneg (hf.2 x).1 (hr.2 x).1, by linarith only [h x]⟩⟩

theorem degree_add {W : X × X → ℝ} (hW : Profile W) {f r : X → ℝ}
    (hf : Profile f) (hr : Profile r) (x : X) :
    degree μ W (fun y => f y+r y) x = degree μ W f x+degree μ W r x := by
  have hi (u : X → ℝ) (hu : Profile u) : Integrable (fun y => W (x,y)*u y) μ :=
    profile_integrable μ ((hW.comp (measurable_const.prodMk measurable_id)).mul hu)
  unfold degree
  rw [← integral_add (hi f hf) (hi r hr)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring

theorem energy_remove_profile {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y) = W (y,x)) {f r : X → ℝ} (hf : Profile f) (hr : Profile r)
    (h : ∀ x, r x ≤ f x) :
    kernelEnergy μ W (fun x => f x-r x) =
      kernelEnergy μ W f - (∫ x, r x*degree μ W f x ∂μ) + kernelEnergy μ W r := by
  let g : X → ℝ := fun x => f x-r x
  have hg : Profile g := profile_sub hf hr h
  have he : (fun x => g x+r x) = f := by funext x; dsimp [g]; ring
  have ha := energy_add_profile μ hW hsym hg hr
  rw [he] at ha
  have hc : (∫ x, r x*degree μ W g x ∂μ) + ∫ x, r x*degree μ W r x ∂μ =
      ∫ x, r x*degree μ W f x ∂μ := by
    rw [← integral_add
      (profile_integrable μ (hr.mul (degree_profile μ hW hg)))
      (profile_integrable μ (hr.mul (degree_profile μ hW hr)))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change r x * degree μ W g x + r x * degree μ W r x = _
      rw [← mul_add, ← degree_add μ hW hg hr, he]
  have hh : 2 * kernelEnergy μ W r = ∫ x, r x*degree μ W r x ∂μ := by
    rw [← bilinear_degree μ hW hr hr]
    unfold Bilinear kernelEnergy
    ring
  linarith only [ha, hc, hh]

theorem half_value_le {W : X × X → ℝ} (hW : Profile W) {f : X → ℝ} (hf : kernelHalf μ f) :
    halfInf μ W ≤ kernelEnergy μ W f := by
  unfold halfInf
  refine csInf_le ?_ ?_
  ·
    exact ⟨0, by
      rintro _ ⟨u,hu,rfl⟩
      exact kernel_energy_nonneg μ hW ⟨hu.1, hu.2.1⟩⟩
  · exact ⟨f,hf,rfl⟩

theorem remove_to_half {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y) = W (y,x)) {f : X → ℝ} (hf : Profile f)
    {S : Set X} (hS : MeasurableSet S) {r b : ℝ} (hr : 0 ≤ r)
    (hcap : r ≤ ∫ x in S, f x ∂μ) (hquota : (∫ x, f x ∂μ)-r=1/2)
    (hprice : ∀ᵐ x ∂μ, x ∈ S → b ≤ degree μ W f x) :
    halfInf μ W ≤ kernelEnergy μ W f - b*r + r^2/2 := by
  obtain ⟨g,hg,hgf,hgs,hgm⟩ := select_on μ hf hS hr hcap
  have hcost : b*r ≤ ∫ x, g x*degree μ W f x ∂μ := by
    rw [← hgm, ← integral_const_mul]
    apply integral_mono_ae ((profile_integrable μ hg).const_mul _)
      (profile_integrable μ (hg.mul (degree_profile μ hW hf)))
    filter_upwards [hprice] with x hx
    by_cases hh : x ∈ S
    · rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hx hh) (hg.2 x).1
    · simp [hgs x hh]
  have hk : kernelHalf μ (fun x => f x-g x) := by
    have hp := profile_sub hf hg hgf
    refine ⟨hp.1,hp.2,?_⟩
    rw [integral_sub (profile_integrable μ hf) (profile_integrable μ hg), hgm, hquota]
  have h := half_value_le μ hW hk
  rw [energy_remove_profile μ hW hsym hf hg hgf] at h
  have hr' := energy_move_remainder μ hW hg
  rw [hgm] at hr'
  linarith only [h, hcost, hr']

theorem fill_to_half {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y) = W (y,x)) {f : X → ℝ} (hf : Profile f)
    {S : Set X} (hS : MeasurableSet S) {r b : ℝ} (hr : 0 ≤ r)
    (hcap : r ≤ ∫ x in S, 1 - f x ∂μ) (hquota : (∫ x, f x ∂μ)+r=1/2)
    (hprice : ∀ᵐ x ∂μ, x ∈ S → degree μ W f x ≤ b) :
    halfInf μ W ≤ kernelEnergy μ W f + b*r + r^2/2 := by
  obtain ⟨g,hg,hgf,hgs,hgm⟩ := select_on μ (profile_complement hf) hS hr hcap
  have hcost : (∫ x, g x*degree μ W f x ∂μ) ≤ b*r := by
    rw [← hgm, ← integral_const_mul]
    apply integral_mono_ae (profile_integrable μ (hg.mul (degree_profile μ hW hf)))
      ((profile_integrable μ hg).const_mul _)
    filter_upwards [hprice] with x hx
    by_cases hh : x ∈ S
    · rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hx hh) (hg.2 x).1
    · simp [hgs x hh]
  have hk : kernelHalf μ (fun x => f x+g x) := by
    have hp := profile_add hf hg hgf
    refine ⟨hp.1,hp.2,?_⟩
    rw [integral_add (profile_integrable μ hf) (profile_integrable μ hg), hgm, hquota]
  have h := half_value_le μ hW hk
  rw [energy_add_profile μ hW hsym hf hg] at h
  have hr' := energy_move_remainder μ hW hg
  rw [hgm] at hr'
  linarith only [h, hcost, hr']

def LegalPrice (W : X × X → ℝ) (f : X → ℝ) (price : ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 < f x → degree μ W f x ≤ price) ∧
  (∀ᵐ x ∂μ, f x < 1 → price ≤ degree μ W f x)

theorem degree_diff_bound {W : X × X → ℝ} (hW : Profile W) {f g : X → ℝ}
    (hf : Profile f) (hg : Profile g) (x : X) :
    |degree μ W f x - degree μ W g x| ≤ ∫ y, |f y-g y| ∂μ := by
  have hi (v : X → ℝ) (hv : Profile v) : Integrable (fun y => W (x,y)*v y) μ :=
    profile_integrable μ ((hW.comp (measurable_const.prodMk measurable_id)).mul hv)
  have hab : Integrable (fun y => |f y - g y|) μ := by
    simpa only [Pi.sub_apply,Pi.abs_apply] using
      ((profile_integrable μ hf).sub (profile_integrable μ hg)).abs
  unfold degree
  rw [← integral_sub (hi f hf) (hi g hg), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi f hf).sub (hi g hg)).norm hab (fun y => ?_))
  simp only [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hW.2 _).1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hW.2 (x,y)).2 (abs_nonneg _)

theorem moving_indicator_lower {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (hf : ∀ j, Profile (f j)) (S : Set X) (hS : MeasurableSet S)
    (hm : (μ S).toReal = 1/2)
    (ht : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun j => ∫ x in A, f j x ∂μ) l
        (𝓝 (∫ x in A, S.indicator (fun _ => (1 : ℝ)) x ∂μ)))
    {W : X × X → ℝ} (hW : Profile W) (hsym : ∀ x y, W (x,y) = W (y,x))
    {price : ℝ} (hprice : LegalPrice μ W (S.indicator (fun _ => (1 : ℝ))) price)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in l,
      let δ := (∫ x, f j x ∂μ) - 1/2
      halfInf μ W + price*δ ≤ kernelEnergy μ W (f j) + ε*|δ| + δ^2/2 := by
  let g := S.indicator (fun _ : X => (1 : ℝ))
  have hg : Profile g := profile_indicator ⟨measurable_const, fun _ => by norm_num⟩ hS
  have ht' := indicator_limit_L1 μ f hf S hS ht
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with j hj
  dsimp only
  let d := (∫ x, f j x ∂μ)-1/2
  change halfInf μ W + price*d ≤ kernelEnergy μ W (f j) + ε*|d| + d^2/2
  have hdeg (x : X) : |degree μ W (f j) x - degree μ W g x| ≤ ε :=
    (degree_diff_bound μ hW (hf j) hg x).trans hj.le
  have him := integral_add_compl hS (profile_integrable μ (hf j))
  have hone : (∫ _ : X in S, (1 : ℝ) ∂μ) = 1/2 := by
    simpa [measureReal_def] using hm
  have hsle : (∫ x in S, f j x ∂μ) ≤ 1/2 := by
    rw [← hone]
    exact setIntegral_mono_on (profile_integrable μ (hf j)).integrableOn
      (integrable_const 1).integrableOn hS (fun x _ => ((hf j).2 x).2)
  by_cases hn : 0 ≤ d
  · have hc : d ≤ ∫ x in Sᶜ, f j x ∂μ := by dsimp [d]; linarith only [him, hsle]
    have hp : ∀ᵐ x ∂μ, x ∈ Sᶜ → price-ε ≤ degree μ W (f j) x := by
      filter_upwards [hprice.2] with x hx hxS
      have hl := hx (by simp [g,Set.indicator_of_notMem hxS])
      have hh := (abs_le.mp (hdeg x)).1
      linarith only [hl, hh]
    have hq := remove_to_half μ hW hsym (hf j) hS.compl hn hc
      (show (∫ x, f j x ∂μ)-d=1/2 by dsimp [d]; ring) hp
    rw [abs_of_nonneg hn]
    linarith only [hq]
  · have hneg : 0 ≤ -d := neg_nonneg.mpr (le_of_not_ge hn)
    have hc : -d ≤ ∫ x in S, 1 - f j x ∂μ := by
      rw [integral_sub (integrable_const (1:ℝ)).integrableOn
        (profile_integrable μ (hf j)).integrableOn, hone]
      have hnon : 0 ≤ ∫ x in Sᶜ, f j x ∂μ := setIntegral_nonneg hS.compl
        (fun x _ => ((hf j).2 x).1)
      dsimp [d]
      linarith only [him, hnon]
    have hp : ∀ᵐ x ∂μ, x ∈ S → degree μ W (f j) x ≤ price+ε := by
      filter_upwards [hprice.1] with x hx hxS
      have hl := hx (by simp [g,hxS])
      have hh := (abs_le.mp (hdeg x)).2
      linarith only [hl, hh]
    have hq := fill_to_half μ hW hsym (hf j) hS hneg hc
      (show (∫ x, f j x ∂μ)+(-d)=1/2 by dsimp [d]; ring) hp
    rw [abs_of_neg (lt_of_not_ge hn)]
    linarith only [hq]

theorem degree_deviation_integrable {W : X × X → ℝ} (hW : Profile W)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) :
    Integrable (fun x => (degree μ W f x - degree μ W g x)^2) μ := by
  have h₁ := degree_profile μ hW hf
  have h₂ := degree_profile μ hW hg
  apply Integrable.of_bound ((h₁.1.sub h₂.1).pow_const 2).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh : |degree μ W f x - degree μ W g x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(h₁.2 x).1, (h₂.2 x).2],
                   by linarith [(h₁.2 x).2, (h₂.2 x).1]⟩
    calc _ = |degree μ W f x - degree μ W g x|^2 := (sq_abs _).symm
         _ ≤ 1 := by nlinarith only [hh, abs_nonneg (degree μ W f x - degree μ W g x)]

theorem moving_fractional_lower {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ) (hf : ∀ j, Profile (f j)) (hg : kernelHalf μ g)
    (ht : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, f j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    {W : X × X → ℝ} (hW : Profile W) (hsym : ∀ x y, W (x,y) = W (y,x))
    (price : ℝ) (R : Set X) (hR : MeasurableSet R)
    (hocc : 0 < ∫ x in R, g x ∂μ) (hav : 0 < ∫ x in R, 1-g x ∂μ)
    (hprice : ∀ᵐ x ∂μ, x ∈ R → degree μ W g x = price)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in l,
      let δ := (∫ x, f j x ∂μ) - 1/2
      halfInf μ W + price*δ ≤ kernelEnergy μ W (f j) + ε*|δ| + δ^2/2 := by
  have hgp : Profile g := ⟨hg.1,hg.2.1⟩
  let m := min (∫ x in R, g x ∂μ) (∫ x in R, 1-g x ∂μ) / 4
  have hmp : 0 < m := div_pos (lt_min hocc hav) (by norm_num)
  have hm1 : 2*m < ∫ x in R, g x ∂μ := by
    dsimp [m]
    linarith only [min_le_left (∫ x in R, g x ∂μ) (∫ x in R, 1-g x ∂μ), hocc]
  have hm2 : 2*m < ∫ x in R, 1-g x ∂μ := by
    dsimp [m]
    linarith only [min_le_right (∫ x in R, g x ∂μ) (∫ x in R, 1-g x ∂μ), hav]
  have huv (u : X → ℝ) (hu : Profile u) :
      (∫ x in R, 1-u x ∂μ) = (∫ _ in R, (1 : ℝ) ∂μ) - ∫ x in R, u x ∂μ :=
    integral_sub (integrable_const (1:ℝ)).integrableOn (profile_integrable μ hu).integrableOn
  have ha : Tendsto (fun j => ∫ x in R, 1-f j x ∂μ) l (𝓝 (∫ x in R, 1-g x ∂μ)) := by
    simp_rw [huv _ (hf _)]
    rw [huv _ hgp]
    exact tendsto_const_nhds.sub (ht R hR)
  have hd := degree_L2_tendsto μ f g hf hgp ht W hW
  have hmass := ht Set.univ MeasurableSet.univ
  simp only [setIntegral_univ, hg.2.2] at hmass
  have hdelta : Tendsto (fun j => |(∫ x, f j x ∂μ)-1/2|) l (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      (hmass.sub (tendsto_const_nhds (x := (1/2:ℝ)))).abs
  filter_upwards [(ht R hR).eventually (lt_mem_nhds hm1),
    ha.eventually (lt_mem_nhds hm2),
    hd.eventually (gt_mem_nhds (mul_pos hmp (sq_pos_of_pos hε))),
    hdelta.eventually (gt_mem_nhds hmp)] with j hj1 hj2 hj3 hj4
  dsimp only
  let d := (∫ x, f j x ∂μ)-1/2
  let G : Set X := R ∩ {x | |degree μ W (f j) x - degree μ W g x| ≤ ε}
  have hG : MeasurableSet G := by
    have hnorm := ((degree_profile μ hW (hf j)).1.sub (degree_profile μ hW hgp).1).norm
    exact hR.inter (measurableSet_le (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hnorm) measurable_const)
  have hsplit : G ∪ (R \ G) = R := union_sdiff_cancel (fun _ hx => hx.1)
  have bad_mass {u : X → ℝ} (hu : Profile u) : (∫ x in R \ G, u x ∂μ) < m := by
    let V (x : X) := (degree μ W (f j) x - degree μ W g x)^2
    have hi : Integrable V μ := degree_deviation_integrable μ hW (hf j) hgp
    have hc : 0 < ε^2 := sq_pos_of_pos hε
    have hb : (∫ x in R \ G, u x ∂μ) ≤ (∫ x, V x ∂μ) / ε^2 := by
      calc
        _ ≤ ∫ x in R \ G, V x / ε^2 ∂μ := by
          apply setIntegral_mono_on (profile_integrable μ hu).integrableOn
            (hi.div_const _).integrableOn (hR.diff hG)
          intro x hx
          have hh : ε < |degree μ W (f j) x - degree μ W g x| := by
            apply lt_of_not_ge
            exact fun h => hx.2 ⟨hx.1, h⟩
          have hv : ε^2 ≤ V x := by
            dsimp [V]
            rw [← sq_abs (degree μ W (f j) x - degree μ W g x)]
            exact pow_le_pow_left₀ hε.le hh.le 2
          exact (hu.2 x).2.trans ((le_div_iff₀ hc).2 (by simpa using hv))
        _ ≤ ∫ x, V x / ε^2 ∂μ := setIntegral_le_integral (hi.div_const _)
          (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) hc.le)
        _ = _ := integral_div _ _
    exact hb.trans_lt ((div_lt_iff₀ hc).2 hj3)
  have good_mass {u : X → ℝ} (hu : Profile u) (htot : 2*m < ∫ x in R, u x ∂μ) :
      m < ∫ x in G, u x ∂μ := by
    have hint := profile_integrable μ hu
    have hu' := setIntegral_union Set.disjoint_sdiff_right (hR.diff hG)
      (f := u) hint.integrableOn hint.integrableOn
    rw [hsplit] at hu'
    linarith only [hu', htot, bad_mass hu]
  have hl (x : X) (hx : x ∈ G) :
      |degree μ W (f j) x - degree μ W g x| ≤ ε := hx.2
  have hp1 : ∀ᵐ x ∂μ, x ∈ G → price-ε ≤ degree μ W (f j) x := by
    filter_upwards [hprice] with x hx hxG
    have h1 := (abs_le.mp (hl x hxG)).1
    linarith only [h1,hx hxG.1]
  have hp2 : ∀ᵐ x ∂μ, x ∈ G → degree μ W (f j) x ≤ price+ε := by
    filter_upwards [hprice] with x hx hxG
    have h1 := (abs_le.mp (hl x hxG)).2
    linarith only [h1,hx hxG.1]
  change halfInf μ W + price*d ≤ kernelEnergy μ W (f j) + ε*|d|+d^2/2
  by_cases hn : 0 ≤ d
  · have hc : d ≤ ∫ x in G, f j x ∂μ :=
      ((le_abs_self d).trans hj4.le).trans (good_mass (hf j) hj1).le
    have hq := remove_to_half μ hW hsym (hf j) hG hn hc
      (show (∫ x, f j x ∂μ)-d=1/2 by dsimp [d]; ring) hp1
    rw [abs_of_nonneg hn]
    linarith only [hq]
  · have hn' : 0 ≤ -d := neg_nonneg.mpr (le_of_not_ge hn)
    have hc : -d ≤ ∫ x in G, 1-f j x ∂μ :=
      ((neg_le_abs d).trans hj4.le).trans (good_mass (profile_complement (hf j)) hj2).le
    have hq := fill_to_half μ hW hsym (hf j) hG hn' hc
      (show (∫ x, f j x ∂μ)+(-d)=1/2 by dsimp [d]; ring) hp2
    rw [abs_of_neg (lt_of_not_ge hn)]
    linarith only [hq]

/-- The capacity estimate for the lower variation, valid for both the
indicator and the fractional limit at every admissible price. -/
theorem moving_profiles_lower {ι : Type*} {l : Filter ι}
    (f : ι → X → ℝ) (g : X → ℝ) (hf : ∀ j, Profile (f j)) (hg : kernelHalf μ g)
    (ht : ∀ S : Set X, MeasurableSet S →
      Tendsto (fun j => ∫ x in S, f j x ∂μ) l (𝓝 (∫ x in S, g x ∂μ)))
    {W : X × X → ℝ} (hW : Profile W) (hsym : ∀ x y, W (x,y) = W (y,x))
    (price : ℝ) (hprice : LegalPrice μ W g price)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in l,
      let δ := (∫ x, f j x ∂μ) - 1/2
      halfInf μ W + price*δ ≤ kernelEnergy μ W (f j) + ε*|δ| + δ^2/2 := by
  have hgp : Profile g := ⟨hg.1,hg.2.1⟩
  by_cases hbin : ∀ᵐ x ∂μ, g x=0 ∨ g x=1
  · let S := {x | g x = 1}
    have hS : MeasurableSet S := hg.1 (measurableSet_singleton (1 : ℝ))
    have hs : g =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hbin] with x hx
      rcases hx with hx | hx
      · have hn : x ∉ S := by simp [S,hx]
        simp [Set.indicator_of_notMem hn,hx]
      · have hy : x ∈ S := hx
        simp [Set.indicator_of_mem hy,hx]
    have hmass : (μ S).toReal = 1/2 := by
      have h := hg.2.2
      rw [integral_congr_ae hs] at h
      change (∫ x, S.indicator (1 : X → ℝ) x ∂μ) = 1/2 at h
      rw [integral_indicator_one hS] at h
      exact h
    have hdeg (x : X) : degree μ W g x =
        degree μ W (S.indicator (fun _ => (1 : ℝ))) x := by
      apply integral_congr_ae
      exact hs.mono fun y hy => by simp only [hy]
    have hprice' : LegalPrice μ W (S.indicator (fun _ => (1 : ℝ))) price := by
      constructor
      · filter_upwards [hs,hprice.1] with x hx hy hz
        rw [← hdeg]
        exact hy (by simpa only [hx] using hz)
      · filter_upwards [hs,hprice.2] with x hx hy hz
        rw [← hdeg]
        exact hy (by simpa only [hx] using hz)
    apply moving_indicator_lower μ f hf S hS hmass _ hW hsym hprice' ε hε
    intro A hA
    rw [← integral_congr_ae (ae_restrict_of_ae hs)]
    exact ht A hA
  · let R := {x | 0 < g x ∧ g x < 1}
    have hR : MeasurableSet R := (measurableSet_lt measurable_const hg.1).inter
      (measurableSet_lt hg.1 measurable_const)
    have hRp : 0 < μ R := by
      apply pos_iff_ne_zero.mpr
      intro hz
      have h' : ∀ᵐ x ∂μ, x ∉ R := by
        rw [ae_iff]
        simpa only [Classical.not_not, Set.setOf_mem_eq] using hz
      apply hbin
      filter_upwards [h'] with x hx
      have hx' := hgp.2 x
      change ¬ (0 < g x ∧ g x < 1) at hx
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_antisymm (le_of_not_gt h) hx'.1)
      · exact Or.inr (le_antisymm hx'.2 (le_of_not_gt h))
    have hp {u : X → ℝ} (hu : Profile u) (hl : ∀ x ∈ R, 0 < u x) :
        0 < ∫ x in R, u x ∂μ := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun x => (hu.2 x).1)
        (profile_integrable μ hu).integrableOn).2
      have sub : R ⊆ Function.support u ∩ R := by
        intro x hx
        exact ⟨ne_of_gt (hl x hx),hx⟩
      exact lt_of_lt_of_le hRp (measure_mono sub)
    apply moving_fractional_lower μ f g hf hg ht hW hsym price R hR
      (hp hgp (fun _ hx => hx.1))
      (hp (profile_complement hgp) (fun _ hx => sub_pos.mpr hx.2)) _ ε hε
    filter_upwards [hprice.1,hprice.2] with x hx hy hz
    exact le_antisymm (hx hz.1) (hy hz.2)

end
end Erdos128Variation
