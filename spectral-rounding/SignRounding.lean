import WalkForms
import BottomSpectrum

open MeasureTheory Filter Set
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral.WalkKernel

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
variable (K : WalkKernel π)

def side (A : Set X) (hA : MeasurableSet A) : L2 π :=
  indicatorConstLp 2 hA (measure_ne_top π A) (1:ℝ)

theorem side_ae (A : Set X) (hA : MeasurableSet A) :
    side (π := π) A hA =ᵐ[π] A.indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

def signVector (A : Set X) (hA : MeasurableSet A) : L2 π :=
  (2:ℝ) • side A hA - oneVector π

theorem sign_ae (A : Set X) (hA : MeasurableSet A) :
    signVector (π := π) A hA =ᵐ[π] fun x => @ite ℝ (x ∈ A) (Classical.propDecidable _) 1 (-1) := by
  classical
  filter_upwards [Lp.coeFn_sub ((2:ℝ) • side A hA) (oneVector π),
    Lp.coeFn_smul (2:ℝ) (side (π := π) A hA), side_ae (π := π) A hA, one_ae (π := π)]
    with x hx hs ha he
  rw [show signVector A hA x = _ from hx, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, ha, he]
  by_cases hm : x ∈ A <;> norm_num [hm]

theorem sign_unit (A : Set X) (hA : MeasurableSet A) :
    ⟪signVector (π := π) A hA,signVector A hA⟫_ℝ = 1 := by
  classical
  rw [L2.inner_def]
  calc
    _ = ∫ _ : X, (1:ℝ) ∂π := by
      apply integral_congr_ae
      filter_upwards [sign_ae (π := π) A hA] with x hx
      rw [Real.inner_apply, hx]
      by_cases hm : x ∈ A <;> norm_num [hm]
    _ = 1 := by simp

theorem side_inner (A : Set X) (hA : MeasurableSet A) :
    ⟪oneVector π,side A hA⟫_ℝ = π.real A := by
  rw [one_inner, integral_congr_ae (side_ae (π := π) A hA), integral_indicator hA]
  simp

theorem sign_inner (A : Set X) (hA : MeasurableSet A) :
    ⟪oneVector π,signVector A hA⟫_ℝ = 2*π.real A-1 := by
  rw [signVector, inner_sub_right, real_inner_smul_right, side_inner, one_unit]

theorem form_nonneg (a : L2 π) (ha : 0 ≤ᵐ[π] a) : 0 ≤ ⟪a,K.operator a⟫_ℝ := by
  rw [K.inner_operator]
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with p h₁ h₂
  exact mul_nonneg (K.nonneg p) (mul_nonneg h₁ h₂)

def sideFlow (A : Set X) (hA : MeasurableSet A) : ℝ :=
  ⟪side A hA,K.operator (side A hA)⟫_ℝ

def sameFlow (A : Set X) (hA : MeasurableSet A) : ℝ :=
  K.sideFlow A hA + ⟪oneVector π-side A hA,K.operator (oneVector π-side A hA)⟫_ℝ

theorem sign_forms (A : Set X) (hA : MeasurableSet A) :
    2*K.sameFlow A hA = 1+⟪signVector A hA, K.operator (signVector A hA)⟫_ℝ ∧
    K.sameFlow A hA ≤ 1 ∧
    |⟪oneVector π,signVector A hA⟫_ℝ| ≤ K.sameFlow A hA ∧
    2*K.sideFlow A hA = K.sameFlow A hA+⟪oneVector π,signVector A hA⟫_ℝ := by
  classical
  let e := oneVector π
  let a := side (π := π) A hA
  let s := signVector (π := π) A hA
  let p := K.sideFlow A hA
  let r := ⟪e-a,K.operator (e-a)⟫_ℝ
  let m := ⟪e,s⟫_ℝ
  have h1 : ⟪e,e⟫_ℝ = 1 := one_unit
  have hPe : K.operator e = e := K.operator_one
  have hEa : ⟪e,K.operator a⟫_ℝ = ⟪e,a⟫_ℝ := by
    calc
      _ = ⟪K.operator e,a⟫_ℝ := (K.operator_symmetric e a).symm
      _ = _ := by rw [hPe]
  have haE : ⟪a,e⟫_ℝ = ⟪e,a⟫_ℝ := real_inner_comm _ _
  have hr : r = 1-2*⟪e,a⟫_ℝ+p := by
    dsimp only [r,p,sideFlow]
    change ⟪e-a,K.operator (e-a)⟫_ℝ = 1-2*⟪e,a⟫_ℝ+⟪a,K.operator a⟫_ℝ
    simp only [map_sub, hPe, inner_sub_right, inner_sub_left, h1, hEa, haE]
    ring
  have hm : m = 2*⟪e,a⟫_ℝ-1 := by
    change ⟪e,(2:ℝ) • a-e⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, h1]
  have hs : ⟪s,K.operator s⟫_ℝ = 4*p-4*⟪e,a⟫_ℝ+1 := by
    change ⟪(2:ℝ) • a-e,K.operator ((2:ℝ) • a-e)⟫_ℝ = _
    simp only [map_sub, map_smul, hPe, inner_sub_right, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, h1, hEa, haE]
    change _ = 4*⟪a,K.operator a⟫_ℝ-4*⟪e,a⟫_ℝ+1
    ring
  have hp0 : 0 ≤ p := K.form_nonneg a (by
    filter_upwards [side_ae (π := π) A hA] with x hx
    change (0:ℝ) ≤ a x
    change a x = _ at hx
    rw [hx]
    by_cases h : x ∈ A <;> simp [h])
  have hr0 : 0 ≤ r := K.form_nonneg (e-a) (by
    filter_upwards [Lp.coeFn_sub e a, one_ae (π := π), side_ae (π := π) A hA] with x h₁ h₂ h₃
    change (0:ℝ) ≤ (e-a) x
    change e x = 1 at h₂
    change a x = _ at h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    by_cases h : x ∈ A <;> simp [h])
  have hnorm : ‖s‖^2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (sign_unit A hA)
  have htop : ⟪s,K.operator s⟫_ℝ ≤ 1 := by
    have h := (real_inner_le_norm s (K.operator s)).trans
      (mul_le_mul_of_nonneg_left (K.operator_contraction s) (norm_nonneg s))
    simpa only [← pow_two, hnorm] using h
  change 2*(p+r) = 1+⟪s,K.operator s⟫_ℝ ∧ p+r ≤ 1 ∧ |m| ≤ p+r ∧
    2*p = p+r+m
  refine ⟨by linarith only [hr,hs], by linarith only [hr,hs,htop], abs_le.mpr ⟨?_,?_⟩, ?_⟩
  all_goals linarith only [hp0,hr0,hr,hm]

theorem rounded_sameFlow (A : Set X) (hA : MeasurableSet A) (f : L2 π)
    (σ : ℝ) (hσ : σ^2 = 1)
    (halign : ∀ x, f x * (@ite ℝ (x ∈ A) (Classical.propDecidable _) 1 (-1)) = σ*|f x|)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hγ : 0 < clippedGap K.operator (oneVector π))
    (hf : ‖f‖ = 1)
    (hPf : K.operator f = (clippedGap K.operator (oneVector π)*t-1) • f) :
    K.sameFlow A hA ≤ t := by
  classical
  let e := oneVector π
  let s := signVector (π := π) A hA
  let γ := clippedGap K.operator e
  let a := absolute f
  have hγ₁ : γ ≤ 1 := clippedGap_le_one _ _
  have he : ⟪e,e⟫_ℝ = 1 := one_unit
  have hPe : K.operator e = e := K.operator_one
  have hf' : ⟪f,f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hf]; norm_num
  have hsa (u v : L2 π) : ⟪u,K.operator v⟫_ℝ = ⟪K.operator u,v⟫_ℝ :=
    (K.operator_symmetric u v).symm
  have hef : ⟪e,f⟫_ℝ = 0 := by
    have hh := hsa e f
    rw [hPf,hPe,real_inner_smul_right] at hh
    have hh' : (γ*t-1-1)*⟪e,f⟫_ℝ = 0 := by linarith only [hh]
    have hle : γ*t ≤ 1/4 := (mul_le_mul_of_nonneg_right hγ₁ ht₀).trans (by simpa using ht₁)
    exact (mul_eq_zero.mp hh').resolve_left (by linarith only [hle])
  have hgap (u : L2 π) (hu : ⟪e,u⟫_ℝ = 0) :
      ⟪u,K.operator u⟫_ℝ ≤ (1-γ)*⟪u,u⟫_ℝ :=
    centered_bound K.operator K.operator_contraction e u hu
  have haNorm : ‖a‖^2 = 1 := by rw [absolute_norm, hf]; norm_num
  have ha : ⟪a,a⟫_ℝ = 1 := (real_inner_self_eq_norm_sq _).trans haNorm
  have hDir : 1-⟪a,K.operator a⟫_ℝ ≤ γ*t := by
    have h := K.absolute_dirichlet_le f
    change ‖a‖^2 - _ ≤ _ at h
    rw [haNorm,hf,hPf,real_inner_smul_right,hf'] at h
    linarith only [h]
  have hw := Erdos128Audit.projectionLoss_of_dirichlet K.operator.toLinearMap
    e a γ t hsa he ha hPe hgap hγ hDir
  have halign' : ⟪f,s⟫_ℝ = σ*⟪e,a⟫_ℝ := by
    change ⟪f,s⟫_ℝ = σ*⟪oneVector π,a⟫_ℝ
    rw [one_inner, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [sign_ae (π := π) A hA, absolute_ae f] with x hx ha'
    change s x = _ at hx
    change a x = _ at ha'
    rw [Real.inner_apply,hx,ha']
    exact halign x
  have hw' : 1-(⟪f,s⟫_ℝ)^2 ≤ t := by
    rw [halign',mul_pow,hσ,one_mul]
    exact hw
  obtain ⟨hq,hq₁,hm,_⟩ := K.sign_forms A hA
  exact Erdos128Audit.sameSide_of_selfAdjoint K.operator.toLinearMap e f s γ t
    (K.sameFlow A hA) hsa he hf' (sign_unit A hA) hef hPe hPf hgap hγ.le hγ₁
    ht₀ ht₁ hw' hq hq₁ hm

end Erdos128Spectral.WalkKernel
