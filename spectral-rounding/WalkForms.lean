import L2Walk
import SpectralProjection

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral.WalkKernel

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
variable (K : WalkKernel π)

def oneVector (π : Measure X) [IsProbabilityMeasure π] : L2 π :=
  (memLp_const (μ := π) (p := 2) (1:ℝ)).toLp (fun _ => 1)

theorem one_ae : oneVector π =ᵐ[π] (fun _ => 1) :=
  (memLp_const (μ := π) (p := 2) (1:ℝ)).coeFn_toLp

theorem one_inner (f : L2 π) : ⟪oneVector π,f⟫_ℝ = ∫ x, f x ∂π := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [one_ae (π := π)] with x hx
  rw [Real.inner_apply, hx, one_mul]

theorem one_unit : ⟪oneVector π,oneVector π⟫_ℝ = 1 := by
  rw [one_inner, integral_congr_ae (one_ae (π := π))]
  simp

theorem one_ne_zero : oneVector π ≠ 0 := by
  intro h
  have hbad := one_unit (π := π)
  rw [h, inner_zero_right] at hbad
  norm_num at hbad

theorem operator_one : K.operator (oneVector π) = oneVector π := by
  apply Lp.ext
  have h := K.operator_ae (oneVector π)
  rw [show K.run (oneVector π) = fun _ => 1 from (K.run_congr (one_ae (π := π))).trans K.run_one] at h
  exact h.trans (one_ae (π := π)).symm

theorem pair_fst (f : X → ℝ) (hf : Integrable f π) :
    (∫ p, K.kernel p * f p.1 ∂(π.prod π)) = ∫ x, f x ∂π := by
  have hi : Integrable (fun p : X × X => K.kernel p * f p.1) (π.prod π) := by
    simpa only [mul_one] using K.pair_integrable f (fun _ => 1) hf (integrable_const _)
  rw [integral_prod _ hi]
  simp_rw [integral_mul_const, K.row, one_mul]

theorem pair_snd (f : X → ℝ) (hf : Integrable f π) :
    (∫ p, K.kernel p * f p.2 ∂(π.prod π)) = ∫ x, f x ∂π := by
  have hi : Integrable (fun p : X × X => K.kernel p * f p.2) (π.prod π) := by
    simpa only [one_mul] using K.pair_integrable (fun _ => 1) f (integrable_const _) hf
  rw [integral_prod _ hi]
  exact K.stationary f hf

omit [IsProbabilityMeasure π] in
private theorem norm_sq (f : L2 π) :
    (∫ x, f x ^ 2 ∂π) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

theorem square_integrable (f : L2 π) (c : ℝ) :
    Integrable (fun p : X × X => K.kernel p * (f p.1 + c*f p.2)^2) (π.prod π) := by
  let F (p : X × X) := K.kernel p * f p.1 ^ 2
  let S (p : X × X) := K.kernel p * f p.2 ^ 2
  let T (p : X × X) := K.kernel p * (f p.1 * f p.2)
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hf₂ := (Lp.memLp f).integrable_sq
  have hF : Integrable F (π.prod π) := by
    simpa only [F, mul_one] using K.pair_integrable (fun x => f x^2) (fun _ => 1) hf₂ (integrable_const _)
  have hS : Integrable S (π.prod π) := by
    simpa only [S, one_mul] using K.pair_integrable (fun _ => 1) (fun x => f x^2) (integrable_const _) hf₂
  have hT : Integrable T (π.prod π) := K.pair_integrable f f hf hf
  exact ((hF.add (hS.const_mul (c^2))).add (hT.const_mul (2*c))).congr
    (Eventually.of_forall fun p => by
      change F p + c^2*S p + (2*c)*T p = _
      dsimp [F,S,T]
      ring)

theorem square_form (f : L2 π) (c : ℝ) :
    (∫ p, K.kernel p * (f p.1 + c*f p.2)^2 ∂(π.prod π)) =
      (1+c^2)*‖f‖^2 + 2*c*⟪f,K.operator f⟫_ℝ := by
  let F (p : X × X) := K.kernel p * f p.1 ^ 2
  let S (p : X × X) := K.kernel p * f p.2 ^ 2
  let T (p : X × X) := K.kernel p * (f p.1 * f p.2)
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hf₂ := (Lp.memLp f).integrable_sq
  have hF : Integrable F (π.prod π) := by
    simpa only [F, mul_one] using K.pair_integrable (fun x => f x^2) (fun _ => 1) hf₂ (integrable_const _)
  have hS : Integrable S (π.prod π) := by
    simpa only [S, one_mul] using K.pair_integrable (fun _ => 1) (fun x => f x^2) (integrable_const _) hf₂
  have hT : Integrable T (π.prod π) := K.pair_integrable f f hf hf
  have h1 : Integrable (fun p => c^2*S p) (π.prod π) := hS.const_mul _
  have h2 : Integrable (fun p => (2*c)*T p) (π.prod π) := hT.const_mul _
  have hsum : Integrable (fun p => F p+c^2*S p) (π.prod π) := hF.add h1
  calc
    _ = ∫ p, (F p+c^2*S p)+(2*c)*T p ∂(π.prod π) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by dsimp [F,S,T]; ring
    _ = _ := by
      rw [integral_add hsum h2, integral_add hF h1, integral_const_mul, integral_const_mul]
      dsimp only [F,S,T]
      rw [K.pair_fst _ hf₂, K.pair_snd _ hf₂, norm_sq, ← K.inner_operator]
      ring

omit [IsProbabilityMeasure π] in
private theorem abs_memLp (f : L2 π) : MemLp (fun x => |f x|) 2 π := by
  simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm

def absolute (f : L2 π) : L2 π := (abs_memLp f).toLp _

omit [IsProbabilityMeasure π] in
theorem absolute_ae (f : L2 π) : absolute f =ᵐ[π] fun x => |f x| :=
  (abs_memLp f).coeFn_toLp

theorem absolute_norm (f : L2 π) : ‖absolute f‖^2 = ‖f‖^2 := by
  rw [← norm_sq, ← norm_sq]
  apply integral_congr_ae
  filter_upwards [absolute_ae f] with x hx
  rw [hx, sq_abs]

theorem absolute_dirichlet_le (f : L2 π) :
    ‖absolute f‖^2 - ⟪absolute f,K.operator (absolute f)⟫_ℝ ≤ ‖f‖^2 + ⟪f,K.operator f⟫_ℝ := by
  have h := integral_mono_ae (K.square_integrable (absolute f) (-1)) (K.square_integrable f 1) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (absolute_ae f),
      Measure.quasiMeasurePreserving_snd.ae (absolute_ae f)] with p hp hq
    rw [hp,hq]
    apply mul_le_mul_of_nonneg_left _ (K.nonneg p)
    simpa only [neg_one_mul, sub_eq_add_neg, one_mul] using Erdos128Audit.abs_abs_dirichlet (f p.1) (f p.2))
  rw [K.square_form, K.square_form] at h
  norm_num at h
  linarith only [h]

end Erdos128Spectral.WalkKernel
