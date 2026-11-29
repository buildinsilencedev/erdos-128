import L2Walk
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral.HilbertKernel

variable {X : Type*} [MeasurableSpace X]
abbrev L2 (π : Measure X) := Lp ℝ 2 π

variable (π : Measure X) [IsProbabilityMeasure π]

private theorem norm_sq (ν : Measure X) (f : L2 ν) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private theorem tensor_memLp (f g : L2 π) :
    MemLp (fun p : X × X => f p.1 * g p.2) 2 (π.prod π) := by
  have hm := ((Lp.aestronglyMeasurable f).comp_fst (ν := π)).mul
    ((Lp.aestronglyMeasurable g).comp_snd (μ := π))
  apply (memLp_two_iff_integrable_sq hm).2
  change Integrable (fun p : X × X => (f p.1 * g p.2)^2) (π.prod π)
  simpa only [mul_pow] using (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

def tensor (f g : L2 π) : L2 (π.prod π) :=
  (tensor_memLp π f g).toLp (fun p => f p.1 * g p.2)

theorem tensor_ae (f g : L2 π) :
    tensor π f g =ᵐ[π.prod π] fun p => f p.1 * g p.2 :=
  (tensor_memLp π f g).coeFn_toLp

theorem norm_tensor (f g : L2 π) : ‖tensor π f g‖ = ‖f‖ * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, norm_sq, norm_sq, norm_sq, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_ae π f g] with p hp
  rw [hp, mul_pow]

private def tensorLinear : L2 π →ₗ[ℝ] L2 π →ₗ[ℝ] L2 (π.prod π) :=
  LinearMap.mk₂ ℝ (tensor π)
    (fun f f' g => by
      apply Lp.ext
      filter_upwards [tensor_ae π (f+f') g, tensor_ae π f g, tensor_ae π f' g,
        Lp.coeFn_add (tensor π f g) (tensor π f' g),
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f f')] with p ha hb hc hd hf
      simp only [ha, hb, hc, hf, hd, Pi.add_apply, add_mul])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [tensor_ae π (c • f) g, tensor_ae π f g, Lp.coeFn_smul c (tensor π f g),
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with p ha hb hc hf
      simp only [ha, hb, hc, hf, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun f g g' => by
      apply Lp.ext
      filter_upwards [tensor_ae π f (g+g'), tensor_ae π f g, tensor_ae π f g',
        Lp.coeFn_add (tensor π f g) (tensor π f g'),
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g g')] with p ha hb hc hd hg
      simp only [ha, hb, hc, hg, hd, Pi.add_apply, mul_add])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [tensor_ae π f (c • g), tensor_ae π f g, Lp.coeFn_smul c (tensor π f g),
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with p ha hb hc hg
      simp only [ha, hb, hc, hg, Pi.smul_apply, smul_eq_mul]
      ring)

private def formLinear (k : L2 (π.prod π)) : L2 π →ₗ[ℝ] L2 π →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ⟪k, tensorLinear π g f⟫_ℝ)
    (fun f f' g => by rw [map_add, inner_add_right])
    (fun c f g => by rw [map_smul, real_inner_smul_right]; rfl)
    (fun f g g' => by rw [map_add]; simp only [LinearMap.add_apply, inner_add_right])
    (fun c f g => by rw [map_smul]; simp only [LinearMap.smul_apply, real_inner_smul_right]; rfl)

private def form (k : L2 (π.prod π)) : L2 π →L[ℝ] L2 π →L[ℝ] ℝ :=
  (formLinear π k).mkContinuous₂ ‖k‖ (fun f g => by
    change ‖⟪k,tensor π g f⟫_ℝ‖ ≤ ‖k‖ * ‖f‖ * ‖g‖
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖k‖ * ‖tensor π g f‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [norm_tensor]; ring)

def ofKernel (k : L2 (π.prod π)) : L2 π →L[ℝ] L2 π :=
  InnerProductSpace.continuousLinearMapOfBilin (form π k)

theorem inner_ofKernel (k : L2 (π.prod π)) (f g : L2 π) :
    ⟪g,ofKernel π k f⟫_ℝ = ⟪k,tensor π g f⟫_ℝ := by
  rw [real_inner_comm]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _

theorem inner_ofKernel_integral (k : L2 (π.prod π)) (f g : L2 π) :
    ⟪g,ofKernel π k f⟫_ℝ = ∫ p, k p * (g p.1 * f p.2) ∂(π.prod π) := by
  rw [inner_ofKernel, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensor_ae π g f] with p hp
  rw [Real.inner_apply, hp]

theorem ofKernel_add (k l : L2 (π.prod π)) : ofKernel π (k+l) = ofKernel π k + ofKernel π l := by
  ext f : 1
  apply ext_inner_left ℝ
  intro g
  simp only [add_apply, inner_add_right, inner_ofKernel, inner_add_left]

theorem ofKernel_smul (a : ℝ) (k : L2 (π.prod π)) : ofKernel π (a • k) = a • ofKernel π k := by
  ext f : 1
  apply ext_inner_left ℝ
  intro g
  simp only [smul_apply, real_inner_smul_right, inner_ofKernel, real_inner_smul_left]

theorem norm_ofKernel_le (k : L2 (π.prod π)) : ‖ofKernel π k‖ ≤ ‖k‖ := by
  rw [ofKernel, InnerProductSpace.continuousLinearMapOfBilin]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖(InnerProductSpace.toDual ℝ (L2 π)).symm (form π k f)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro g
  change ‖⟪k,tensor π g f⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖k‖ * ‖tensor π g f‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [norm_tensor]; ring

def kernelOperator : L2 (π.prod π) →L[ℝ] (L2 π →L[ℝ] L2 π) :=
  (show L2 (π.prod π) →ₗ[ℝ] (L2 π →L[ℝ] L2 π) from
    { toFun := ofKernel π
      map_add' := ofKernel_add π
      map_smul' := ofKernel_smul π }).mkContinuous 1 (fun k => by
        rw [one_mul]
        exact norm_ofKernel_le π k)

theorem ofKernel_tensor (u v : L2 π) :
    ofKernel π (tensor π u v) = (innerSL ℝ v).smulRight u := by
  ext f : 1
  apply ext_inner_left ℝ
  intro g
  rw [inner_ofKernel_integral, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right, L2.inner_def, L2.inner_def]
  simp only [Real.inner_apply]
  rw [mul_comm, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_ae π u v] with p hp
  rw [hp]
  ring

theorem operator_eq_ofKernel (K : WalkKernel π) :
    ∃ k : L2 (π.prod π), k =ᵐ[π.prod π] K.kernel ∧ K.operator = ofKernel π k := by
  have hK : MemLp K.kernel 2 (π.prod π) := by
    apply (memLp_two_iff_integrable_sq K.measurable.aestronglyMeasurable).2
    apply Integrable.of_mem_Icc 0 (K.bound^2) (K.measurable.pow_const 2).aemeasurable
    exact Eventually.of_forall fun p => ⟨sq_nonneg _, (sq_le_sq₀ (K.nonneg p)
      ((K.nonneg p).trans (K.bounded p))).mpr (K.bounded p)⟩
  let k := hK.toLp K.kernel
  have hk : k =ᵐ[π.prod π] K.kernel := hK.coeFn_toLp
  refine ⟨k,hk,?_⟩
  ext f : 1
  apply ext_inner_left ℝ
  intro g
  rw [K.inner_operator, inner_ofKernel_integral]
  apply integral_congr_ae
  filter_upwards [hk] with p hp
  rw [hp]

end Erdos128Spectral.HilbertKernel
