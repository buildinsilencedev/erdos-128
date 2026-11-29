import L2Walk
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Erdos128Spectral

variable {X : Type*} [MeasurableSpace X]

def degree (μ : Measure X) (W : X × X → ℝ) (x : X) : ℝ :=
  ∫ y, W (x,y) ∂μ

/-- Pointwise measurable representative of a graphon with a positive degree floor. -/
structure PositiveGraphon (μ : Measure X) where
  weight : X × X → ℝ
  measurable : Measurable weight
  symmetric : ∀ x y, weight (x,y) = weight (y,x)
  range : ∀ p, weight p ∈ Set.Icc (0:ℝ) 1
  floor : ℝ
  floor_pos : 0 < floor
  degree_floor : ∀ x, floor ≤ degree μ weight x

namespace PositiveGraphon

variable {μ : Measure X} [IsProbabilityMeasure μ] (G : PositiveGraphon μ)

abbrev d := degree μ G.weight

theorem degree_measurable : Measurable G.d :=
  G.measurable.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
theorem degree_pos (x : X) : 0 < G.d x := G.floor_pos.trans_le (G.degree_floor x)

theorem degree_le_one (x : X) : G.d x ≤ 1 := by
  have hm := G.measurable.comp (measurable_const.prodMk measurable_id : Measurable (fun y => (x,y)))
  have hI : Integrable (fun y => G.weight (x,y)) μ := Integrable.of_mem_Icc 0 1 hm.aemeasurable (Eventually.of_forall fun y => G.range (x,y))
  simpa [degree] using integral_mono hI (integrable_const (1:ℝ)) (fun y => (G.range (x,y)).2)

theorem degree_integrable : Integrable G.d μ :=
  Integrable.of_mem_Icc 0 1 G.degree_measurable.aemeasurable
    (Eventually.of_forall fun x => ⟨(G.degree_pos x).le,G.degree_le_one x⟩)

def density : ℝ := ∫ x, G.d x ∂μ

theorem density_eq_ordered : G.density = ∫ p, G.weight p ∂(μ.prod μ) := by
  have hi : Integrable G.weight (μ.prod μ) :=
    Integrable.of_mem_Icc 0 1 G.measurable.aemeasurable (Eventually.of_forall G.range)
  rw [integral_prod _ hi]
  rfl

theorem density_pos : 0 < G.density := by
  have h := integral_mono (integrable_const G.floor) G.degree_integrable G.degree_floor
  exact G.floor_pos.trans_le (by simpa [density] using h)

def stationaryMeasure : Measure X := μ.withDensity (fun x => ENNReal.ofReal (G.d x / G.density))

theorem density_measurable : Measurable (fun x => ENNReal.ofReal (G.d x / G.density)) :=
  (G.degree_measurable.div_const _).ennreal_ofReal

theorem stationary_integral (f : X → ℝ) :
    (∫ x, f x ∂G.stationaryMeasure) = ∫ x, (G.d x / G.density) * f x ∂μ := by
  unfold stationaryMeasure
  rw [integral_withDensity_eq_integral_toReal_smul G.density_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (G.d x / G.density)).toReal • f x = _
    rw [ENNReal.toReal_ofReal (div_nonneg (G.degree_pos x).le G.density_pos.le), smul_eq_mul]

instance stationary_probability : IsProbabilityMeasure G.stationaryMeasure := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := G.stationary_integral (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [show (fun x => G.d x / G.density) = (fun x => G.d x * G.density⁻¹) from
    funext fun _ => div_eq_mul_inv _ _, integral_mul_const] at h
  change G.stationaryMeasure.real Set.univ = G.density * G.density⁻¹ at h
  rwa [mul_inv_cancel₀ (ne_of_gt G.density_pos)] at h

theorem stationary_ae_iff {P : X → Prop} : (∀ᵐ x ∂G.stationaryMeasure, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [stationaryMeasure, ae_withDensity_iff G.density_measurable]
  have h (x : X) : ENNReal.ofReal (G.d x / G.density) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (G.degree_pos x) G.density_pos))
  exact ⟨fun H => H.mono (fun x hx => hx (h x)), fun H => H.mono (fun _ hx _ => hx)⟩

def normalized (p : X × X) : ℝ := G.density * G.weight p / (G.d p.1 * G.d p.2)

theorem normalized_row (x : X) : (∫ y, G.normalized (x,y) ∂G.stationaryMeasure) = 1 := by
  rw [G.stationary_integral]
  have heq (y : X) : (G.d y / G.density) * G.normalized (x,y) = G.weight (x,y) * (G.d x)⁻¹ := by
    unfold normalized
    field_simp [ne_of_gt G.density_pos, ne_of_gt (G.degree_pos x), ne_of_gt (G.degree_pos y)]
  simp_rw [heq, integral_mul_const]
  change G.d x * (G.d x)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (G.degree_pos x))

def walk : WalkKernel G.stationaryMeasure where
  kernel := G.normalized
  measurable := (measurable_const.mul G.measurable).div
    ((G.degree_measurable.comp measurable_fst).mul (G.degree_measurable.comp measurable_snd))
  symmetric x y := by unfold normalized; simp only [G.symmetric x y, mul_comm (G.d x)]
  nonneg p := div_nonneg (mul_nonneg G.density_pos.le (G.range p).1)
    (mul_nonneg (G.degree_pos p.1).le (G.degree_pos p.2).le)
  bound := G.density / G.floor^2
  bounded p := by
    apply div_le_div₀ G.density_pos.le _ (sq_pos_of_pos G.floor_pos) _
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (G.range p).2 G.density_pos.le
    · simpa only [pow_two] using mul_le_mul (G.degree_floor p.1) (G.degree_floor p.2)
        G.floor_pos.le (G.degree_pos p.1).le
  row := G.normalized_row

/-- Pointwise realization of the reversible walk in the original measure. -/
theorem run_original (f : X → ℝ) (x : X) :
    G.walk.run f x = (∫ y, G.weight (x,y) * f y ∂μ) / G.d x := by
  unfold WalkKernel.run
  rw [G.stationary_integral, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (G.d y / G.density) * (G.normalized (x,y) * f y) = _
    unfold normalized
    field_simp [ne_of_gt G.density_pos, ne_of_gt (G.degree_pos x), ne_of_gt (G.degree_pos y)]

theorem edge_integral (f : X × X → ℝ) :
    (∫ p, G.normalized p * f p ∂(G.stationaryMeasure.prod G.stationaryMeasure)) =
      (∫ p, G.weight p * f p ∂(μ.prod μ)) / G.density := by
  rw [stationaryMeasure, prod_withDensity G.density_measurable G.density_measurable]
  have h : Measurable (fun p : X × X => ENNReal.ofReal (G.d p.1 / G.density) *
      ENNReal.ofReal (G.d p.2 / G.density)) :=
    (G.density_measurable.comp measurable_fst).mul (G.density_measurable.comp measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul h
    (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  rw [div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    dsimp only
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg (G.degree_pos p.1).le G.density_pos.le),
      ENNReal.toReal_ofReal (div_nonneg (G.degree_pos p.2).le G.density_pos.le), smul_eq_mul, normalized]
    field_simp [ne_of_gt G.density_pos, ne_of_gt (G.degree_pos p.1), ne_of_gt (G.degree_pos p.2)]

end PositiveGraphon
end Erdos128Spectral
