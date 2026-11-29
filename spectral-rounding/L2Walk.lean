import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral

variable {X : Type*} [MeasurableSpace X]

/-- A bounded symmetric Markov kernel expressed relative to its stationary law. -/
structure WalkKernel (π : Measure X) where
  kernel : X × X → ℝ
  measurable : Measurable kernel
  symmetric : ∀ x y, kernel (x,y) = kernel (y,x)
  nonneg : ∀ p, 0 ≤ kernel p
  bound : ℝ
  bounded : ∀ p, kernel p ≤ bound
  row : ∀ x, (∫ y, kernel (x,y) ∂π) = 1

namespace WalkKernel

variable {π : Measure X} [IsProbabilityMeasure π] (K : WalkKernel π)

def run (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, K.kernel (x,y) * f y ∂π

omit [IsProbabilityMeasure π] in
theorem row_integrable (f : X → ℝ) (hf : Integrable f π) (x : X) :
    Integrable (fun y => K.kernel (x,y) * f y) π :=
  hf.bdd_mul (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (K.nonneg (x,y))]
      exact K.bounded (x,y))

theorem pair_integrable (f g : X → ℝ) (hf : Integrable f π) (hg : Integrable g π) :
    Integrable (fun p : X × X => K.kernel p * (f p.1 * g p.2)) (π.prod π) :=
  (hf.mul_prod hg).bdd_mul K.measurable.aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (K.nonneg p)]
      exact K.bounded p)

theorem run_integrable (f : X → ℝ) (hf : Integrable f π) : Integrable (K.run f) π := by
  have h : Integrable (fun p : X × X => K.kernel p * f p.2) (π.prod π) := by
    simpa only [one_mul] using K.pair_integrable (fun _ => 1) f (integrable_const _) hf
  exact h.integral_prod_left

omit [IsProbabilityMeasure π] in
theorem run_congr {f g : X → ℝ} (h : f =ᵐ[π] g) : K.run f = K.run g := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

omit [IsProbabilityMeasure π] in
theorem run_one : K.run (fun _ => 1) = fun _ => 1 := by
  funext x
  simp only [run, mul_one, K.row]

theorem stationary (f : X → ℝ) (hf : Integrable f π) :
    (∫ x, K.run f x ∂π) = ∫ x, f x ∂π := by
  let F (p : X × X) := K.kernel p * (1 * f p.2)
  have hF : Integrable F (π.prod π) :=
    K.pair_integrable (fun _ => 1) f (integrable_const _) hf
  calc
    (∫ x, K.run f x ∂π) = ∫ p, F p ∂(π.prod π) := by
      rw [integral_prod _ hF]
      simp only [F, one_mul, run]
    _ = ∫ y, f y ∂π := by
      rw [integral_prod_symm _ hF]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        simp only [F, one_mul, K.symmetric, integral_mul_const, K.row, one_mul]

theorem run_square_le (f : X → ℝ) (hf : Integrable f π)
    (h2 : Integrable (fun y => f y ^ 2) π) (x : X) :
    K.run f x ^ 2 ≤ K.run (fun y => f y ^ 2) x := by
  let m := K.run f x
  let A (y : X) := K.kernel (x,y) * f y ^ 2
  let B (y : X) := (2*m) * (K.kernel (x,y) * f y)
  let C (y : X) := K.kernel (x,y) * m^2
  have hA : Integrable A π := K.row_integrable _ h2 x
  have hB : Integrable B π := (K.row_integrable f hf x).const_mul _
  have hC : Integrable C π := by
    simpa only [mul_one] using (K.row_integrable (fun _ => 1) (integrable_const _) x).mul_const (m^2)
  have hn : 0 ≤ ∫ y, A y - B y + C y ∂π :=
    integral_nonneg fun y => by
      have h := mul_nonneg (K.nonneg (x,y)) (sq_nonneg (f y - m))
      dsimp [A,B,C]
      nlinarith only [h]
  have hAB : Integrable (fun y => A y - B y) π := hA.sub hB
  rw [integral_add hAB hC, integral_sub hA hB] at hn
  simp only [B, C, integral_const_mul, integral_mul_const, K.row, one_mul] at hn
  change 0 ≤ K.run (fun y => f y ^ 2) x - 2*m*m + m^2 at hn
  change m^2 ≤ _
  nlinarith only [hn]

abbrev L2 (π : Measure X) := Lp ℝ 2 π

theorem run_memLp (f : L2 π) : MemLp (K.run f) 2 π := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hf₂ := (Lp.memLp f).integrable_sq
  apply (memLp_two_iff_integrable_sq (K.run_integrable _ hf).aestronglyMeasurable).2
  refine (K.run_integrable _ hf₂).mono' ((K.run_integrable _ hf).aestronglyMeasurable.pow 2) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact K.run_square_le _ hf hf₂ x

def action (f : L2 π) : L2 π := (K.run_memLp f).toLp (K.run f)

theorem action_ae (f : L2 π) : K.action f =ᵐ[π] K.run f :=
  (K.run_memLp f).coeFn_toLp

omit [IsProbabilityMeasure π] in
private theorem norm_sq_L2 (f : L2 π) : ‖f‖^2 = ∫ x, f x ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext x
  change f x * f x = f x ^ 2
  ring

theorem action_contraction (f : L2 π) : ‖K.action f‖ ≤ ‖f‖ := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hf₂ := (Lp.memLp f).integrable_sq
  have h : ‖K.action f‖^2 ≤ ‖f‖^2 := by
    rw [norm_sq_L2, norm_sq_L2, ← K.stationary _ hf₂]
    apply integral_mono_ae (Lp.memLp (K.action f)).integrable_sq (K.run_integrable _ hf₂)
    filter_upwards [K.action_ae f] with x hx
    rw [hx]
    exact K.run_square_le _ hf hf₂ x
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def linearAction : L2 π →ₗ[ℝ] L2 π where
  toFun := K.action
  map_add' f g := by
    apply Lp.ext
    filter_upwards [K.action_ae (f+g), K.action_ae f, K.action_ae g,
      Lp.coeFn_add (K.action f) (K.action g)] with x hfg hf hg hh
    have he : K.run (f+g : L2 π) = K.run (fun y => f y + g y) :=
      K.run_congr (Lp.coeFn_add f g)
    rw [hfg, he, hh]
    change _ = K.action f x + K.action g x
    rw [hf,hg]
    simp only [run, mul_add]
    exact integral_add (K.row_integrable _ ((Lp.memLp f).integrable (by norm_num)) x)
      (K.row_integrable _ ((Lp.memLp g).integrable (by norm_num)) x)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [K.action_ae (c • f), K.action_ae f,
      Lp.coeFn_smul c (K.action f)] with x hcf hf hh
    have he : K.run (c • f : L2 π) = K.run (fun y => c * f y) :=
      K.run_congr (Lp.coeFn_smul c f)
    rw [hcf, he]
    change K.run (fun y => c * f y) x = (c • K.action f : L2 π) x
    rw [hh]
    change _ = c * K.action f x
    rw [hf]
    unfold run
    simp only [mul_left_comm (K.kernel (x,_)) c, integral_const_mul]

/-- The real L² Markov operator associated with the bounded kernel. -/
def operator : L2 π →L[ℝ] L2 π :=
  K.linearAction.mkContinuous 1 (fun f => by
    rw [one_mul]
    change ‖K.action f‖ ≤ ‖f‖
    exact K.action_contraction f)

theorem operator_ae (f : L2 π) : K.operator f =ᵐ[π] K.run f := K.action_ae f

theorem operator_contraction (f : L2 π) : ‖K.operator f‖ ≤ ‖f‖ := K.action_contraction f

theorem inner_operator (f g : L2 π) :
    ⟪f, K.operator g⟫_ℝ = ∫ p, K.kernel p * (f p.1 * g p.2) ∂(π.prod π) := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hg := (Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  rw [L2.inner_def, integral_prod _ (K.pair_integrable f g hf hg)]
  apply integral_congr_ae
  filter_upwards [K.operator_ae g] with x hx
  rw [Real.inner_apply]
  rw [hx]
  unfold run
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by ring

theorem operator_symmetric : K.operator.IsSymmetric := by
  intro f g
  change ⟪K.operator f, g⟫_ℝ = ⟪f, K.operator g⟫_ℝ
  rw [real_inner_comm g (K.operator f), K.inner_operator, K.inner_operator]
  rw [← integral_prod_swap (fun p : X × X => K.kernel p * (f p.1 * g p.2))]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change K.kernel p * (g p.1 * f p.2) = K.kernel p.swap * (f p.2 * g p.1)
    rw [mul_comm (g p.1), show K.kernel p = K.kernel p.swap from K.symmetric p.1 p.2]

theorem operator_selfAdjoint : IsSelfAdjoint K.operator :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.operator_symmetric

end WalkKernel
end Erdos128Spectral
