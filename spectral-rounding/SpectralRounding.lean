import SignRounding
import NormalizedGraphon
import KernelCompact
import CutContinuity

open MeasureTheory Filter Set
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral

variable {X : Type*} [MeasurableSpace X]

/-- Total variation between probability measures, in the event-supremum convention. -/
def totalVariation (π μ : Measure X) : ℝ :=
  sSup {v : ℝ | ∃ A : Set X, MeasurableSet A ∧ v = |π.real A - μ.real A|}

theorem abs_measure_sub_le_tv (π μ : Measure X) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    |π.real A - μ.real A| ≤ totalVariation π μ := by
  unfold totalVariation
  refine le_csSup ?_ ⟨A,hA,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨B,_,rfl⟩
  have h₁ : π.real B ≤ 1 := (measureReal_mono (subset_univ B)).trans_eq probReal_univ
  have h₂ : μ.real B ≤ 1 := (measureReal_mono (subset_univ B)).trans_eq probReal_univ
  have h₃ : 0 ≤ π.real B := measureReal_nonneg
  have h₄ : 0 ≤ μ.real B := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃,h₄], by linarith only [h₁,h₂,h₃,h₄]⟩

theorem totalVariation_nonneg (π μ : Measure X) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ] : 0 ≤ totalVariation π μ := by
  simpa using abs_measure_sub_le_tv π μ MeasurableSet.empty

/-- The rescaling estimate with the square outside the full imbalance factor. -/
theorem rescaled_half_bound_squared {ρ t v b m q : ℝ}
    (hρ : 0 ≤ ρ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hb : 0 ≤ b) (hq : q ≤ t) (hmq : m ≤ q)
    (htv : m ≤ b+2*v) :
    ρ*(q+m)/(4*(1+b)^2) ≤ ρ*t/(2*(1+max 0 (t-2*v))^2) := by
  let d := max 0 (t-2*v)
  change ρ*(q+m)/(4*(1+b)^2) ≤ ρ*t/(2*(1+d)^2)
  have hd₀ : 0 ≤ d := le_max_left _ _
  have hbb : 0 < 1+b := by linarith
  have hdd : 0 < 1+d := by linarith
  have hden₁ : 0 < 4*(1+b)^2 := by positivity
  have hden₂ : 0 < 2*(1+d)^2 := by positivity
  suffices h : (q+m)*(1+d)^2 ≤ 2*t*(1+b)^2 by
    apply (div_le_div_iff₀ hden₁ hden₂).2
    have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ)
    linarith only [hh]
  by_cases hdb : d ≤ b
  · have h₁ := mul_le_mul_of_nonneg_right (show q+m ≤ 2*t by linarith)
      (sq_nonneg (1+d))
    have h₂ : (1+d)^2 ≤ (1+b)^2 := by
      have h := mul_le_mul (show 1+d ≤ 1+b by linarith) (show 1+d ≤ 1+b by linarith)
        hdd.le hbb.le
      simpa only [pow_two] using h
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  · have hbd : b < d := lt_of_not_ge hdb
    have hd : d = t-2*v := max_eq_right (by
      by_contra! h
      have hh : d = 0 := max_eq_left h.le
      linarith)
    have hx := mul_le_mul_of_nonneg_right (show q+m ≤ 2*t-(d-b) by linarith)
      (sq_nonneg (1+d))
    have hsum : 0 ≤ 2+d+b := by linarith
    have hcoeff : 2*t*(2+d+b) ≤ (1+d)^2 := calc
      _ ≤ (1/2)*(2+d+b) := mul_le_mul_of_nonneg_right (by linarith) hsum
      _ ≤ 1+d := by linarith only [hbd]
      _ ≤ _ := by nlinarith only [hd₀,sq_nonneg d]
    have hproduct := mul_nonneg (sub_nonneg.mpr hbd.le) (sub_nonneg.mpr hcoeff)
    exact hx.trans (by nlinarith only [hproduct])

namespace PositiveGraphon

open WalkKernel Erdos128Strip

variable {μ : Measure X} [IsProbabilityMeasure μ] (G : PositiveGraphon μ)

abbrev lambdaMin : ℝ := bottom G.walk.operator
abbrev gamma : ℝ := clippedGap G.walk.operator (oneVector G.stationaryMeasure)
def parameter : ℝ := (1+G.lambdaMin)/G.gamma
abbrev variation : ℝ := totalVariation G.stationaryMeasure μ
def roundingBound : ℝ :=
  G.density*G.parameter/(2*(1+max 0 (G.parameter-2*G.variation))^2)

theorem bottom_eigenvector (hγ : 0 < G.gamma) (ht : G.parameter ≤ 1/4) :
    0 ≤ G.parameter ∧ ∃ f : WalkKernel.L2 G.stationaryMeasure, ‖f‖ = 1 ∧
      G.walk.operator f = (G.gamma*G.parameter-1) • f := by
  have hprod : G.gamma*G.parameter = 1+G.lambdaMin := by
    unfold parameter
    rw [mul_div_cancel₀ _ hγ.ne']
  have hγ₁ : G.gamma ≤ 1 := clippedGap_le_one _ _
  have hbound : 1+G.lambdaMin ≤ 1/4 := by
    rw [← hprod]
    calc
      G.gamma*G.parameter ≤ G.gamma*(1/4) := mul_le_mul_of_nonneg_left ht hγ.le
      _ ≤ 1/4 := by linarith only [hγ₁]
  have hneg : G.lambdaMin < 0 := by linarith only [hbound]
  have hlower := (bottom_spectral G.walk.operator G.walk.operator_selfAdjoint
    G.walk.operator_contraction one_ne_zero G.walk.operator_one).2.1
  refine ⟨div_nonneg (by linarith only [hlower]) hγ.le,?_⟩
  obtain ⟨f,hf,hPf⟩ := bottom_attained G.walk.operator G.walk.operator_selfAdjoint
    G.walk.operator_contraction one_ne_zero G.walk.operator_one
    (HilbertKernel.compact_walk G.stationaryMeasure G.walk) hneg
  exact ⟨f,hf,by rw [hprod,add_sub_cancel_left,hPf]⟩

private theorem orient_sign (f : WalkKernel.L2 G.stationaryMeasure) :
    ∃ (A : Set X) (_ : MeasurableSet A) (σ : ℝ),
      1/2 ≤ μ.real A ∧ σ^2 = 1 ∧
        ∀ x, f x * (@ite ℝ (x ∈ A) (Classical.propDecidable _) 1 (-1)) = σ * |f x| := by
  classical
  let A : Set X := {x | 0 ≤ f x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (Lp.stronglyMeasurable f).measurable
  by_cases hmass : 1/2 ≤ μ.real A
  · refine ⟨A,hA,1,hmass,by norm_num,?_⟩
    intro x
    by_cases hx : 0 ≤ f x
    · simp [A,hx,abs_of_nonneg hx]
    · simp [A,hx,abs_of_neg (lt_of_not_ge hx),mul_neg]
  · have hAc : 1/2 ≤ μ.real Aᶜ := by
      rw [measureReal_compl hA]
      simp only [probReal_univ]
      linarith only [le_of_not_ge hmass]
    refine ⟨Aᶜ,hA.compl,-1,hAc,by norm_num,?_⟩
    intro x
    by_cases hx : 0 ≤ f x
    · simp [A,hx,abs_of_nonneg hx,mul_neg]
    · simp [A,hx,abs_of_neg (lt_of_not_ge hx),mul_neg]

theorem sideFlow_original (A : Set X) (hA : MeasurableSet A) :
    G.walk.sideFlow A hA =
      (∫ p, G.weight p * A.indicator (fun _ => (1:ℝ)) p.1 *
        A.indicator (fun _ => (1:ℝ)) p.2 ∂(μ.prod μ)) / G.density := by
  unfold sideFlow
  rw [G.walk.inner_operator]
  have he := side_ae (π := G.stationaryMeasure) A hA
  calc
    _ = ∫ p, G.normalized p *
        (A.indicator (fun _ => (1:ℝ)) p.1 * A.indicator (fun _ => (1:ℝ)) p.2)
        ∂(G.stationaryMeasure.prod G.stationaryMeasure) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
        Measure.quasiMeasurePreserving_snd.ae he] with p hp hq
      change G.normalized p * (_ * _) = _
      rw [hp,hq]
    _ = _ := by rw [G.edge_integral]; simp only [mul_assoc]

/-- Original-measure fractional half from spectral rounding of the reversible walk. -/
theorem spectral_half_witness (hγ : 0 < G.gamma) (ht : G.parameter ≤ 1/4) :
    ∃ g : X → ℝ, kernelHalf μ g ∧ kernelEnergy μ G.weight g ≤ G.roundingBound := by
  classical
  obtain ⟨ht₀,f,hf,hPf⟩ := G.bottom_eigenvector hγ ht
  obtain ⟨A,hA,σ,hAhalf,hσ,halign⟩ := G.orient_sign f
  let b := 2*μ.real A-1
  let q := G.walk.sameFlow A hA
  let m := ⟪oneVector G.stationaryMeasure,signVector A hA⟫_ℝ
  have hb : 0 ≤ b := by dsimp [b]; linarith only [hAhalf]
  have hq : q ≤ G.parameter := G.walk.rounded_sameFlow A hA f σ hσ halign G.parameter ht₀ ht hγ hf hPf
  obtain ⟨_,_,hmq,hp⟩ := G.walk.sign_forms A hA
  have hm : m ≤ b+2*G.variation := by
    have h := (le_abs_self _).trans (abs_measure_sub_le_tv G.stationaryMeasure μ hA)
    change _ ≤ G.variation at h
    dsimp only [m,b]
    rw [sign_inner]
    linarith only [h]
  let g := A.indicator (fun _ => (1+b)⁻¹)
  have hb' : 0 < 1+b := by linarith only [hb]
  have hg : kernelHalf μ g := by
    refine ⟨measurable_const.indicator hA,fun x => ?_,?_⟩
    · by_cases hx : x ∈ A
      · simp only [g,indicator_of_mem hx]
        exact ⟨inv_nonneg.mpr hb'.le, inv_le_one_of_one_le₀ (by linarith only [hb])⟩
      · simp [g,hx]
    · change (∫ x, g x ∂μ) = _
      rw [show g = A.indicator (fun _ => (1+b)⁻¹) from rfl, integral_indicator hA, integral_const]
      rw [measureReal_restrict_apply_univ, smul_eq_mul, ← div_eq_mul_inv]
      apply (div_eq_iff hb'.ne').mpr
      dsimp only [b]
      ring
  have henergy : kernelEnergy μ G.weight g = G.density*(q+m)/(4*(1+b)^2) := by
    have hscale (x : X) : g x = (1+b)⁻¹ * A.indicator (fun _ => (1:ℝ)) x := by
      by_cases hx : x ∈ A <;> simp [g,hx]
    unfold kernelEnergy
    have heq :
        (fun p : X × X => G.weight p * g p.1 * g p.2) =
        (fun p => ((1+b)⁻¹)^2 * (G.weight p *
          A.indicator (fun _ => (1:ℝ)) p.1 * A.indicator (fun _ => (1:ℝ)) p.2)) := by
      funext p
      rw [hscale,hscale]
      ring
    rw [heq, integral_const_mul]
    let I := ∫ p, G.weight p * A.indicator (fun _ => (1:ℝ)) p.1 *
      A.indicator (fun _ => (1:ℝ)) p.2 ∂(μ.prod μ)
    have hI : I = G.walk.sideFlow A hA * G.density :=
      ((eq_div_iff G.density_pos.ne').mp (G.sideFlow_original A hA)).symm
    change ((1+b)⁻¹)^2 * I / 2 = _
    rw [hI]
    change 2 * G.walk.sideFlow A hA = q+m at hp
    rw [show G.walk.sideFlow A hA = (q+m)/2 by linarith only [hp]]
    field_simp [hb'.ne']
    ring
  refine ⟨g,hg,?_⟩
  rw [henergy]
  exact rescaled_half_bound_squared G.density_pos.le ht₀ ht
    hb hq ((le_abs_self _).trans hmq) hm

/-- The audited original vertex-measure bound, with gap and bottom defined from the walk. -/
theorem spectral_half (hγ : 0 < G.gamma) (ht : G.parameter ≤ 1/4) :
    halfInf μ G.weight ≤
      G.density*G.parameter/(2*(1+max 0 (G.parameter-2*G.variation))^2) := by
  obtain ⟨g,hg,henergy⟩ := G.spectral_half_witness hγ ht
  refine le_trans ?_ henergy
  unfold halfInf
  refine csInf_le ?_ ⟨g,hg,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  unfold kernelEnergy
  exact div_nonneg (integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (G.range p).1 (hf.2.1 p.1).1) (hf.2.1 p.2).1) (by norm_num)

end PositiveGraphon
end Erdos128Spectral
