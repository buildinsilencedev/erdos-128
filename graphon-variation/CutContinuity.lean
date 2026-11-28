import EqualCellLift
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace Erdos128Strip
noncomputable section

/-- A single layer-cake step. Only the level-set tests of the particular
weight are needed. The threshold integral is over a probability interval. -/
theorem layer_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g f : X → ℝ)
    (hg : Measurable g) (hf : Measurable f)
    (hgb : ∀ x, |g x| ≤ 1) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (c : ℝ)
    (htest : ∀ t : ℝ, |∫ x in {x | 0 < t ∧ t ≤ f x}, g x ∂μ| ≤ c) :
    |∫ x, g x * f x ∂μ| ≤ c := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  letI : IsProbabilityMeasure ν := ⟨by
    simp [ν, Measure.restrict_apply, Real.volume_Ioc]⟩
  let T : Set (X × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ f p.1}
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hf.comp measurable_fst))
  let F := T.indicator (fun p : X × ℝ => g p.1)
  have hF : Integrable F (μ.prod ν) := by
    apply Integrable.of_bound ((hg.comp measurable_fst).indicator hT).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ T
    · simpa [F,hp,Real.norm_eq_abs] using hgb p.1
    · simp [F,hp]
  have hfib (x : X) : (∫ t, F (x,t) ∂ν) = g x * f x := by
    have hcon : (fun t => F (x,t)) =
        (Set.Ioc 0 (f x)).indicator (fun _ => g x) := by
      funext t
      rfl
    rw [hcon, integral_indicator_const _ measurableSet_Ioc]
    have hsub : Set.Ioc 0 (f x) ⊆ Set.Ioc (0:ℝ) 1 := Set.Ioc_subset_Ioc_right (hfb x).2
    have hmeasure : ν.real (Set.Ioc 0 (f x)) = f x := by
      rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (hfb x).1]
    rw [hmeasure, smul_eq_mul, mul_comm]
  have hrow (t : ℝ) : |∫ x, F (x,t) ∂μ| ≤ c := by
    have hset : MeasurableSet {x | 0 < t ∧ t ≤ f x} :=
      (MeasurableSet.const (0 < t)).inter (measurableSet_le measurable_const hf)
    have hcon : (fun x => F (x,t)) = {x | 0 < t ∧ t ≤ f x}.indicator g := by
      funext x
      rfl
    rw [hcon, integral_indicator hset]
    exact htest t
  have hswap : (∫ x, g x * f x ∂μ) = ∫ t, ∫ x, F (x,t) ∂μ ∂ν := by
    simp_rw [← hfib]
    rw [← integral_prod _ hF, integral_prod_symm _ hF]
  rw [hswap]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ _t : ℝ, c ∂ν := by
      apply integral_mono _ (integrable_const c) hrow
      simpa only [Real.norm_eq_abs] using hF.integral_prod_right.norm
    _ = c := by simp

/-- Rectangle domination on the common probability space. For the cut norm
one may take c to be the supremum of the absolute rectangle integrals. -/
def RectangleBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Ω × Ω → ℝ) (c : ℝ) : Prop :=
  ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
    |∫ p in S ×ˢ T, K p ∂(μ.prod μ)| ≤ c

theorem bounded_bilinear_of_rectangles {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Ω × Ω → ℝ)
    (hK : Measurable K) (hbK : ∀ p, |K p| ≤ 1)
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (c : ℝ) (hc : RectangleBound μ K c) :
    |∫ p, (K p * f p.1) * g p.2 ∂(μ.prod μ)| ≤ c := by
  have hprod {a b : ℝ} (ha : |a| ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hb.1]
    calc
      _ ≤ 1*b := mul_le_mul_of_nonneg_right ha hb.1
      _ ≤ 1 := by simpa using hb.2
  apply layer_bound (μ.prod μ) _ _ (hK.mul (hf.comp measurable_fst))
    (hg.comp measurable_snd) (fun p => hprod (hbK p) (hfb p.1)) (fun p => hgb p.2) c
  intro t
  let B := {y | 0 < t ∧ t ≤ g y}
  have hB : MeasurableSet B :=
    (MeasurableSet.const (0 < t)).inter (measurableSet_le measurable_const hg)
  let D : Set (Ω × Ω) := Prod.snd ⁻¹' B
  have hD : MeasurableSet D := measurable_snd hB
  change |∫ p in D, K p*f p.1 ∂(μ.prod μ)| ≤ c
  rw [← integral_indicator hD]
  have hi : D.indicator (fun p => K p*f p.1) =
      (fun p => D.indicator K p * f p.1) := by
    funext p
    by_cases hp : p ∈ D <;> simp [hp]
  rw [hi]
  have hbD (p : Ω × Ω) : |D.indicator K p| ≤ 1 := by
    by_cases hp : p ∈ D <;> simp [hp,hbK p]
  apply layer_bound (μ.prod μ) _ _ (hK.indicator hD)
    (hf.comp measurable_fst) hbD (fun p => hfb p.1) c
  intro s
  let A := {x | 0 < s ∧ s ≤ f x}
  have hA : MeasurableSet A :=
    (MeasurableSet.const (0 < s)).inter (measurableSet_le measurable_const hf)
  let C : Set (Ω × Ω) := Prod.fst ⁻¹' A
  have hC : MeasurableSet C := measurable_fst hA
  change |∫ p in C, D.indicator K p ∂(μ.prod μ)| ≤ c
  rw [← integral_indicator hC]
  have hCD : C.indicator (D.indicator K) = (A ×ˢ B).indicator K := by
    funext p
    change _ = _
    by_cases hp : p.1 ∈ A <;> by_cases hq : p.2 ∈ B <;>
      simp [C,D,hp,hq,Set.mem_prod]
  rw [hCD, integral_indicator (hA.prod hB)]
  exact hc A B hA hB

theorem cut_energy_continuity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W U : Ω × Ω → ℝ)
    (hW : Measurable W) (hU : Measurable U)
    (hbW : ∀ p, 0 ≤ W p ∧ W p ≤ 1) (hbU : ∀ p, 0 ≤ U p ∧ U p ≤ 1)
    (f : Ω → ℝ) (hf : Measurable f) (hbf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (c : ℝ) (hc : RectangleBound μ (fun p => W p-U p) c) :
    |kernelEnergy μ W f-kernelEnergy μ U f| ≤ c/2 := by
  have hK (p : Ω × Ω) : |W p-U p| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hbW p).1,(hbW p).2,(hbU p).1,(hbU p).2]
  have he := bounded_bilinear_of_rectangles μ (fun p => W p-U p)
    (hW.sub hU) hK f f hf hf hbf hbf c hc
  have hi (K : Ω × Ω → ℝ) (hm : Measurable K)
      (hb : ∀ p, 0 ≤ K p ∧ K p ≤ 1) :
      Integrable (fun p => K p*f p.1*f p.2) (μ.prod μ) := by
    apply Integrable.of_bound ((hm.mul (hf.comp measurable_fst)).mul
      (hf.comp measurable_snd)).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    change |K p * f p.1 * f p.2| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hb p).1 (hbf p.1).1) (hbf p.2).1)]
    exact (mul_le_one₀ (mul_le_one₀ (hb p).2 (hbf p.1).1 (hbf p.1).2)
      (hbf p.2).1 (hbf p.2).2)
  unfold kernelEnergy
  rw [← sub_div, ← integral_sub (hi W hW hbW) (hi U hU hbU), abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [sub_mul] using div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)

/-- The infimum uses the same measurable mass-constrained profiles for both kernels. -/
def halfInf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Ω × Ω → ℝ) : ℝ :=
  sInf {q : ℝ | ∃ f, kernelHalf μ f ∧ kernelEnergy μ W f = q}

theorem cut_half_inf_continuity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W U : Ω × Ω → ℝ)
    (hW : Measurable W) (hU : Measurable U)
    (hbW : ∀ p, 0 ≤ W p ∧ W p ≤ 1) (hbU : ∀ p, 0 ≤ U p ∧ U p ≤ 1)
    (c : ℝ) (hc : RectangleBound μ (fun p => W p-U p) c) :
    |halfInf μ W-halfInf μ U| ≤ c/2 := by
  let E (K : Ω × Ω → ℝ) := {q : ℝ | ∃ f, kernelHalf μ f ∧ kernelEnergy μ K f = q}
  have hn (K : Ω × Ω → ℝ) : (E K).Nonempty := by
    refine ⟨_, fun _ => (1/2 : ℝ), ⟨measurable_const, ?_, ?_⟩, rfl⟩
    · intro x
      norm_num
    · simp
  have hb (K : Ω × Ω → ℝ) (hK : ∀ p, 0 ≤ K p) : BddBelow (E K) := by
    refine ⟨0, ?_⟩
    rintro a ⟨f,hf,rfl⟩
    unfold kernelEnergy
    exact div_nonneg (integral_nonneg
      (fun p => mul_nonneg (mul_nonneg (hK p) (hf.2.1 p.1).1) (hf.2.1 p.2).1)) (by norm_num)
  change |sInf (E W)-sInf (E U)| ≤ c/2
  rw [abs_le]
  constructor
  · have h : sInf (E U)-c/2 ≤ sInf (E W) := by
      apply le_csInf (hn W)
      rintro q ⟨f,hf,rfl⟩
      have h1 := (abs_le.mp (cut_energy_continuity μ W U hW hU hbW hbU f hf.1 hf.2.1 c hc)).1
      have h2 := csInf_le (hb U (fun p => (hbU p).1))
        (show kernelEnergy μ U f ∈ E U from ⟨f,hf,rfl⟩)
      linarith only [h1,h2]
    linarith only [h]
  · have h : sInf (E W)-c/2 ≤ sInf (E U) := by
      apply le_csInf (hn U)
      rintro q ⟨f,hf,rfl⟩
      have h1 := (abs_le.mp (cut_energy_continuity μ W U hW hU hbW hbU f hf.1 hf.2.1 c hc)).2
      have h2 := csInf_le (hb W (fun p => (hbW p).1))
        (show kernelEnergy μ W f ∈ E W from ⟨f,hf,rfl⟩)
      linarith only [h1,h2]
    linarith only [h]

end
end Erdos128Strip
