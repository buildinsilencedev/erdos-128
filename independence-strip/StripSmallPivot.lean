import StripGreedy

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume
def qSet (W : GraphonI) (S : Set I) : ℝ :=
  kernelEnergy μ W.toAEEqFun (S.indicator (fun _ => (1 : ℝ)))
def cut (W : GraphonI) (S T : Set I) : ℝ :=
  ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)
def row (W : GraphonI) (x y : I) : ℝ := positiveIndicator W.toAEEqFun (x,y)
def near (W : GraphonI) (D : Set I) (x : I) : Set I :=
  D ∩ {y | 0 < W.toAEEqFun (x,y)}

theorem meas_near (W : GraphonI) {D : Set I} (hD : MeasurableSet D) (v : I) :
    MeasurableSet (near W D v) :=
  hD.inter (measurableSet_lt measurable_const
    (W.toAEEqFun.measurable.comp (measurable_const.prodMk measurable_id)))

theorem anchorDegree_near (W : GraphonI) (D : Set I) (v : I) :
    anchorDegree W D v = μ.real (near W D v) := by
  have hN : MeasurableSet {x : I | 0 < W.toAEEqFun (v,x)} :=
    measurableSet_lt measurable_const (W.toAEEqFun.measurable.comp (measurable_const.prodMk measurable_id))
  unfold anchorDegree near
  change (∫ x, ({x : I | 0 < W.toAEEqFun (v,x)}).indicator (fun _ => (1:ℝ)) x ∂μ.restrict D) = _
  rw [integral_indicator_const _ hN]
  simp [measureReal_def, Measure.restrict_apply hN, inter_comm]

theorem anchorDegree_bdd (W : GraphonI) (D : Set I) (x : I) :
    0 ≤ anchorDegree W D x ∧ anchorDegree W D x ≤ 1 := by
  rw [anchorDegree_near]
  exact ⟨measureReal_nonneg, by simpa using measureReal_mono (μ := μ) (subset_univ (near W D x))⟩

theorem meas_row (W : GraphonI) : Measurable (fun p : I × I => row W p.1 p.2) :=
  measurable_positiveIndicator W.toAEEqFun.measurable

theorem row_symm (W : GraphonI) : ∀ᵐ p ∂(μ.prod μ), row W p.1 p.2 = row W p.2 p.1 := by
  filter_upwards [W.toSymmKernel.symm_ae] with p hp
  change W.toAEEqFun (p.2,p.1) = W.toAEEqFun (p.1,p.2) at hp
  simp [row, positiveIndicator, hp]

theorem row_eq (W : GraphonI)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1) :
    ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = row W p.1 p.2 := by
  filter_upwards [hbin] with p hp
  rcases hp with hp | hp <;> change _ = positiveIndicator W.toAEEqFun p <;>
    rw [hp] <;> simp [positiveIndicator, hp]

theorem cut_as_row_moment (W : GraphonI)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (B D : Set I) (v : I) :
    cut W (near W D v) B =
      ∫ y in D, row W v y * anchorDegree W B y ∂μ := by
  let E := near W D v
  have hea : ∀ᵐ p ∂((μ.restrict E).prod (μ.restrict B)),
      W.toAEEqFun p = row W p.1 p.2 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae (row_eq W hbin)
  unfold cut
  rw [← Measure.prod_restrict, integral_congr_ae hea]
  have hi : Integrable (fun p : I × I => row W p.1 p.2) ((μ.restrict E).prod (μ.restrict B)) := by
    apply Integrable.of_bound (meas_row W).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖positiveIndicator W.toAEEqFun p‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (positiveIndicator_bounds W.toAEEqFun p).1]
      exact (positiveIndicator_bounds W.toAEEqFun p).2
  rw [integral_prod _ hi]
  have hS : MeasurableSet {y : I | 0 < W.toAEEqFun (v,y)} :=
    measurableSet_lt measurable_const (W.toAEEqFun.measurable.comp
      (measurable_const.prodMk measurable_id))
  change (∫ y in E, anchorDegree W B y ∂μ) = _
  have hme : μ.restrict E = (μ.restrict D).restrict {y : I | 0 < W.toAEEqFun (v,y)} := by
    rw [Measure.restrict_restrict hS, inter_comm]
    rfl
  rw [hme, ← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases h : 0 < W.toAEEqFun (v,x) <;> simp [row, positiveIndicator, h]

theorem cutMoments (W : GraphonI) (B D : Set I) (f : I → ℝ)
    (hf : Measurable f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∫ x in B, (∫ y in D, row W x y * f y ∂μ) ∂μ) =
      ∫ y in D, anchorDegree W B y * f y ∂μ := by
  let ν := (μ.restrict B).prod (μ.restrict D)
  have hmeas := (meas_row W).mul (hf.comp measurable_snd)
  have hi : Integrable (fun p : I × I => row W p.1 p.2 * f p.2) ν := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖positiveIndicator W.toAEEqFun p * f p.2‖ ≤ 1
      have hb := positiveIndicator_bounds W.toAEEqFun p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (hfb _).1)]
      exact mul_le_one₀ hb.2 (hfb _).1 (hfb _).2
  have hs : ∀ᵐ p ∂ν, row W p.1 p.2 * f p.2 = row W p.2 p.1 * f p.2 := by
    dsimp [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_of_ae (row_symm W)] with p hp using by rw [hp]
  have hi' := hi.congr hs
  rw [integral_integral hi, integral_congr_ae hs, integral_prod_symm _ hi']
  apply integral_congr_ae
  exact Eventually.of_forall fun y => integral_mul_const (f y) _

theorem cutMoments_integrable (W : GraphonI) (B D : Set I) (f : I → ℝ)
    (hf : Measurable f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun x => ∫ y in D, row W x y * f y ∂μ) (μ.restrict B) := by
  have hmeas := (meas_row W).mul (hf.comp measurable_snd)
  have hi : Integrable (fun p : I × I => row W p.1 p.2 * f p.2) ((μ.restrict B).prod (μ.restrict D)) := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖positiveIndicator W.toAEEqFun p * f p.2‖ ≤ 1
      have hb := positiveIndicator_bounds W.toAEEqFun p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (hfb _).1)]
      exact mul_le_one₀ hb.2 (hfb _).1 (hfb _).2
  exact hi.integral_prod_left

theorem cut_upper (W : GraphonI) (E F : Set I) :
    cut W E F ≤ μ.real E * μ.real F := by
  unfold cut
  refine (integral_mono_ae (rect_int W E F) (integrable_const (1 : ℝ))
    (ae_restrict_of_ae W.ae_le_one)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, measureReal_prod_prod]

theorem grow_cost (W : GraphonI) (U F : Set I)
    (hU : MeasurableSet U) (hF : MeasurableSet F) (t : ℝ) :
    kernelEnergy μ W.toAEEqFun
      (fun x => U.indicator (fun _ => (1 : ℝ)) x + t * F.indicator (fun _ => (1 : ℝ)) x) =
      qSet W U + t * cut W F U + t^2 * qSet W F := by
  let K (S T : Set I) := (S ×ˢ T).indicator W.toAEEqFun
  have hK (S T : Set I) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      Integrable (K S T) (μ.prod μ) := (SymmKernel.graphon_integrable W).indicator (hS.prod hT)
  let g (x : I) := U.indicator (fun _ => (1 : ℝ)) x + t * F.indicator (fun _ => (1 : ℝ)) x
  have hpt (p : I × I) :
      W.toAEEqFun p * g p.1 * g p.2 =
        K U U p + t * K U F p + t * K F U p + t^2 * K F F p := by
    by_cases h₁ : p.1 ∈ U <;> by_cases h₂ : p.2 ∈ U <;>
      by_cases h₃ : p.1 ∈ F <;> by_cases h₄ : p.2 ∈ F <;>
      simp [g,K,h₁,h₂,h₃,h₄,Set.mem_prod] <;> ring
  unfold kernelEnergy
  change (∫ p, W.toAEEqFun p * g p.1 * g p.2 ∂(μ.prod μ)) / 2 = _
  simp_rw [hpt]
  have hi₁ := hK U U hU hU
  have hi₂ := (hK U F hU hF).const_mul t
  have hi₃ := (hK F U hF hU).const_mul t
  have hi₄ := (hK F F hF hF).const_mul (t^2)
  have hI₁ : Integrable (fun p => K U U p + t * K U F p) (μ.prod μ) := hi₁.add hi₂
  have hI₂ : Integrable (fun p => K U U p + t * K U F p + t * K F U p) (μ.prod μ) := hI₁.add hi₃
  rw [integral_add hI₂ hi₄, integral_add hI₁ hi₃, integral_add hi₁ hi₂]
  simp only [integral_const_mul, K, integral_indicator (hU.prod hU),
    integral_indicator (hU.prod hF), integral_indicator (hF.prod hU),
    integral_indicator (hF.prod hF)]
  unfold qSet cut
  rw [sq_cost W U hU, sq_cost W F hF, rect_symm W U F]
  ring

theorem cut_union_right (W : GraphonI) (F U E : Set I)
    (hE : MeasurableSet E) (hdis : Disjoint U E) :
    cut W F (U ∪ E) = cut W F U + cut W F E := by
  unfold cut
  have hi (T : Set I) : Integrable W.toAEEqFun ((μ.restrict F).prod (μ.restrict T)) := by
    rw [Measure.prod_restrict]; exact rect_int W F T
  simp only [← Measure.prod_restrict]
  rw [Measure.restrict_union hdis hE, Measure.prod_add, integral_add_measure (hi U) (hi E)]

theorem halfInf_le_energy (W : GraphonI) {f : I → ℝ} (hf : kernelHalf μ f) :
    halfInf μ W.toAEEqFun ≤ kernelEnergy μ W.toAEEqFun f := by
  unfold halfInf
  have hmem : kernelEnergy μ W.toAEEqFun f ∈
      {q : ℝ | ∃ g, kernelHalf μ g ∧ kernelEnergy μ W.toAEEqFun g = q} := ⟨f,hf,rfl⟩
  refine csInf_le ⟨0,?_⟩ hmem
  rintro _ ⟨g,hg,rfl⟩
  exact div_nonneg (integral_nonneg_of_ae (by
    filter_upwards [W.ae_nonneg] with p hp using
      mul_nonneg (mul_nonneg hp (hg.2.1 _).1) (hg.2.1 _).1)) (by norm_num)

/-- Pointwise upper bound from filling the pivot neighbors and spreading
the remaining quota uniformly over the rest of the reservoir. -/
private theorem small_pivot_score (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (B D : Set I) (hB : MeasurableSet B) (hD : MeasurableSet D) (hd : Disjoint B D)
    (hb : μ.real B < 1/2) (hmD : μ.real D = 3/5 - μ.real B)
    (hprice : ∀ x ∈ D, anchorDegree W B x ≤ μ.real B/2) :
    ∀ᵐ v ∂μ, anchorDegree W D v ≤ 1/2-μ.real B →
      halfInf μ W.toAEEqFun ≤ qSet W B + (1/2-μ.real B)/4 +
        cut W (near W D v) B - μ.real B * anchorDegree W D v / 2 -
        (anchorDegree W D v)^2/2 := by
  filter_upwards [ae_neighbors_independent W ht] with v hv hsmall
  let b := μ.real B
  let E := near W D v
  let F := D \ E
  let r := μ.real E
  let m := 1/2-b
  let l := m-r
  let t := l / μ.real F
  have hE := meas_near W hD v
  have hF := hD.diff hE
  have hED : E ⊆ D := inter_subset_left
  have hBE : Disjoint B E := hd.mono_right hED
  have hBF : Disjoint B F := hd.mono_right sdiff_subset
  have hEF : Disjoint E F := disjoint_sdiff_right
  have hUF : Disjoint (B ∪ E) F := disjoint_union_left.mpr ⟨hBF,hEF⟩
  have hr : anchorDegree W D v = r := anchorDegree_near W D v
  rw [hr] at hsmall ⊢
  have hE0 := hv E hE fun x hx => hx.2
  have hEQ : qSet W E = 0 := by
    unfold qSet
    rw [sq_cost W E hE, integral_congr_ae hE0]; simp
  have hmF : μ.real F = 3/5-b-r := by
    have hme : μ.real D = μ.real E + μ.real F := by
      rw [← measureReal_union₀ hF.nullMeasurableSet hEF.aedisjoint, union_sdiff_cancel hED]
    linarith
  have hl : 0 ≤ l := sub_nonneg.mpr hsmall
  have hFl : 0 < μ.real F := by dsimp [l,m] at hl; linarith
  have ht0 : 0 ≤ t := div_nonneg hl hFl.le
  have ht1 : t ≤ 1 := (div_le_one hFl).2 (by dsimp [l,m]; linarith)
  have htl : t * μ.real F = l := div_mul_cancel₀ _ hFl.ne'
  let U := B ∪ E
  let f (x : I) := U.indicator (fun _ => (1 : ℝ)) x + t * F.indicator (fun _ => (1 : ℝ)) x
  have hU : MeasurableSet U := hB.union hE
  have hf : kernelHalf μ f := by
    have hi₁ := (integrable_const (1 : ℝ)).indicator (μ := μ) hU
    have hi₂ := (integrable_const (1 : ℝ)).indicator (μ := μ) hF
    refine ⟨(measurable_const.indicator hU).add (measurable_const.mul (measurable_const.indicator hF)),?_,?_⟩
    · intro x
      by_cases hx : x ∈ U
      · have hnot := Set.disjoint_left.mp hUF hx
        simp [f,hx,hnot]
      · by_cases hxF : x ∈ F <;> simp [f,hx,hxF,ht0,ht1]
    · unfold f
      rw [integral_add hi₁ (hi₂.const_mul t), integral_const_mul, integral_indicator_const _ hU,
        integral_indicator_const _ hF]
      simp only [smul_eq_mul,mul_one]
      rw [htl, measureReal_union₀ hE.nullMeasurableSet hBE.aedisjoint]
      dsimp [b,r,l,m]; ring
  have h₀ := halfInf_le_energy W hf
  change halfInf μ W.toAEEqFun ≤ kernelEnergy μ W.toAEEqFun f at h₀
  unfold f at h₀
  rw [grow_cost W U F hU hF t, cut_union_right W F B E hE hBE] at h₀
  have hUQ : qSet W U = qSet W B + cut W E B := by
    have hh : qSet W U = qSet W B + cut W E B + qSet W E := sq_cost_union W hB hE hBE
    rwa [hEQ, add_zero] at hh
  rw [hUQ] at h₀
  have hFB : cut W F B ≤ b/2 * μ.real F :=
    cross_cost_upper W hF _ fun x hx => hprice x hx.1
  have hFE := cut_upper W F E
  have hFQ := square_cost_upper W F hF
  have hFC : t * (cut W F B + cut W F E) ≤ (b/2+r)*l := by
    calc
      _ ≤ t * (b/2 * μ.real F + μ.real F * r) :=
        mul_le_mul_of_nonneg_left (add_le_add hFB hFE) ht0
      _ = _ := by rw [← htl]; ring
  have hFQC : t^2 * qSet W F ≤ l^2/2 := by
    calc
      _ ≤ t^2 * ((μ.real F)^2/2) := mul_le_mul_of_nonneg_left hFQ (sq_nonneg _)
      _ = _ := by rw [← htl]; ring
  have heq : (b/2+r)*l+l^2/2 = m/4-b*r/2-r^2/2 := by dsimp [l,m]; ring
  change halfInf μ W.toAEEqFun ≤ qSet W B + m/4 + cut W E B - b*r/2-r^2/2
  linarith only [h₀,hFC,hFQC,heq]

theorem probability_bounded_integrable {f : I → ℝ} (R : Set I)
    (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f (μ.restrict R) := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hb p).1]; exact (hb p).2

/-- The small-neighborhood branch, with strict slack after positive growth.
The score is measurable even though the proof uses individual pivot witnesses. -/
theorem strict_small_neighborhood_pivot (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (B D : Set I) (hB : MeasurableSet B) (hD : MeasurableSet D) (hd : Disjoint B D)
    (hb : 2/5 < μ.real B) (hb' : μ.real B < 1/2)
    (hcost : qSet W B ≤ (μ.real B-2/5)/10)
    (hmD : μ.real D = 3/5 - μ.real B)
    (hprice : ∀ x ∈ D, 1/10 ≤ anchorDegree W B x ∧ anchorDegree W B x ≤ μ.real B/2)
    (hsmall : ∀ᵐ v ∂μ.restrict B, anchorDegree W D v ≤ 1/2-μ.real B) :
    halfInf μ W.toAEEqFun < 1/50 := by
  by_contra! hβ
  let b := μ.real B
  let d := μ.real D
  let m := 1/2-b
  let r := anchorDegree W D
  let z := anchorDegree W B
  let k (v : I) := ∫ y in D, row W v y * z y ∂μ
  let q := (∫ v in B, r v ∂μ) / b
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hq : b*q = ∫ v in B, r v ∂μ := by
    dsimp [q]
    rw [mul_comm, div_mul_cancel₀ _ hb0.ne']
  have hr : Integrable r (μ.restrict B) :=
    probability_bounded_integrable B (measurable_anchorDegree W D) (anchorDegree_bdd W D)
  have hz : Integrable z (μ.restrict D) :=
    probability_bounded_integrable D (measurable_anchorDegree W B) (anchorDegree_bdd W B)
  have hr2 : Integrable (fun v => r v ^ 2) (μ.restrict B) := by
    apply probability_bounded_integrable B ((measurable_anchorDegree W D).pow_const _)
    intro v
    have h := anchorDegree_bdd W D v
    exact ⟨sq_nonneg _, by change r v^2 ≤ 1; nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩
  have hz2 : Integrable (fun v => z v ^ 2) (μ.restrict D) := by
    apply probability_bounded_integrable D ((measurable_anchorDegree W B).pow_const _)
    intro v
    have h := anchorDegree_bdd W B v
    exact ⟨sq_nonneg _, by change z v^2 ≤ 1; nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩
  have hk : Integrable k (μ.restrict B) :=
    cutMoments_integrable W B D z (measurable_anchorDegree W B) (anchorDegree_bdd W B)
  have hsum : (∫ y in D, z y ∂μ) = b*q := by
    rw [hq]
    have h := cutMoments W B D (fun _ => (1 : ℝ)) measurable_const (by norm_num)
    simpa [r,z,anchorDegree,row] using h.symm
  have hk2 : (∫ v in B, k v ∂μ) = ∫ y in D, z y^2 ∂μ := by
    rw [cutMoments W B D z (measurable_anchorDegree W B) (anchorDegree_bdd W B)]
    simp [z,pow_two]
  have hqm : q ≤ m := by
    have hg := integral_mono_ae hr (integrable_const m) hsmall
    rw [← hq, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hg
    exact le_of_mul_le_mul_left hg hb0
  have hkBound : (∫ v in B, k v ∂μ) ≤ (1/10+b/2)*(b*q)-d*(1/10*(b/2)) := by
    rw [hk2]
    have hzle : ∀ᵐ x ∂μ.restrict D, z x ^ 2 ≤ (1/10+b/2)*z x-1/10*(b/2) := by
      rw [ae_restrict_iff' hD]
      exact Eventually.of_forall fun x hx => by
        have hh := hprice x hx
        have hh' : (1:ℝ)/10 ≤ z x ∧ z x ≤ b/2 := hh
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh'.1) (sub_nonneg.mpr hh'.2)]
    have h := integral_mono_ae hz2 ((hz.const_mul _).sub (integrable_const _)) hzle
    change (∫ x in D, z x^2 ∂μ) ≤ ∫ x in D, (1/10+b/2)*z x-1/10*(b/2) ∂μ at h
    rw [integral_sub (hz.const_mul _) (integrable_const _), integral_const_mul, hsum,
      integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
    exact h
  have hvar : b*q^2 ≤ ∫ v in B, r v^2 ∂μ := by
    have hi : Integrable (fun v => r v^2 - (2*q)*r v + q^2) (μ.restrict B) :=
      (hr2.sub (hr.const_mul _)).add (integrable_const _)
    have hp : 0 ≤ ∫ v in B, r v^2 - (2*q)*r v + q^2 ∂μ :=
      integral_nonneg fun v => by
        change 0 ≤ r v ^ 2 - (2*q)*r v + q^2
        nlinarith only [sq_nonneg (r v-q)]
    have hj : Integrable (fun v => r v^2 - (2*q)*r v) (μ.restrict B) := hr2.sub (hr.const_mul _)
    rw [integral_add hj (integrable_const _),
      integral_sub hr2 (hr.const_mul _), integral_const_mul, ← hq,
      integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hp
    dsimp [b] at *
    nlinarith only [hp]
  let score (v : I) := qSet W B + m/4 + k v - (b/2)*r v - (r v)^2/2
  have hs : ∀ᵐ v ∂μ.restrict B, 1/50 ≤ score v := by
    filter_upwards [ae_restrict_of_ae (small_pivot_score W ht B D hB hD hd hb' hmD
      (fun x hx => (hprice x hx).2)), hsmall] with v hp hsmallv
    have hh := hβ.trans (hp hsmallv)
    rw [cut_as_row_moment W hbin] at hh
    dsimp [score,r,m,b,k,z]
    linarith only [hh]
  have his : Integrable score (μ.restrict B) :=
    (((integrable_const _).add hk).sub (hr.const_mul _)).sub (hr2.div_const _)
  have has := integral_mono_ae (integrable_const (1/50 : ℝ)) his hs
  unfold score at has
  have h₁ : Integrable (fun v => qSet W B + m/4 + k v) (μ.restrict B) := (integrable_const _).add hk
  have h₂ : Integrable (fun v => qSet W B + m/4 + k v - (b/2)*r v) (μ.restrict B) := h₁.sub (hr.const_mul _)
  rw [integral_sub h₂ (hr2.div_const _),
    integral_sub h₁ (hr.const_mul _),
    integral_add (integrable_const _) hk, integral_const_mul, integral_div,
    ← hq] at has
  simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at has
  simp only [integral_div] at has
  have hg := mul_le_mul_of_nonneg_left hcost hb0.le
  let g := b-2/5
  let y := m-q
  have hgp : 0 < g := sub_pos.mpr hb
  have hyn : 0 ≤ y := sub_nonneg.mpr hqm
  have hpos : 0 < b*(g/10+g^2/2+g*y+y^2/2) := by positivity
  have heq : b*(g/10+m/4+q/10-q^2/2-d/20) =
      b/50-b*(g/10+g^2/2+g*y+y^2/2) := by
    dsimp [g,m,y,d,b] at *
    rw [hmD]
    ring
  dsimp [g,d,m,b] at *
  nlinarith only [has, hkBound, hvar, hg, hpos, heq]

theorem independent_mass_le (W : GraphonI) (H : Set I) (hH : MeasurableSet H)
    (hz : qSet W H = 0) : μ.real H ≤ independenceRatio W := by
  unfold independenceRatio
  refine le_csSup ⟨1,?_⟩ ⟨H,hH,hz,rfl⟩
  rintro _ ⟨S,hS,hzero,rfl⟩
  simpa using (measureReal_mono (μ := μ) (subset_univ S))

private theorem terminal_reservoir (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (ha : independenceRatio W = 2/5) (B : Set I) (hB : MeasurableSet B) (hb : μ.real B < 1/2)
    (hfloor : ∀ᵐ x ∂μ, x ∉ B → 1/10 ≤ anchorDegree W B x) :
    ∃ D : Set I, MeasurableSet D ∧ Disjoint B D ∧ μ.real D = 3/5 - μ.real B ∧
      ∀ x ∈ D, 1/10 ≤ anchorDegree W B x ∧ anchorDegree W B x ≤ μ.real B/2 := by
  let H := Bᶜ ∩ {x | μ.real B/2 < anchorDegree W B x}
  have hH : MeasurableSet H := hB.compl.inter (measurableSet_lt measurable_const (measurable_anchorDegree W B))
  have hH0 : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (H ×ˢ H)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (hH.prod hH)]
    filter_upwards [edge_anchorDegree_le_and_complementary W ht B,W.ae_nonneg] with p hp hn hm
    by_contra hh
    have hx : μ.real B/2 < anchorDegree W B p.1 := hm.1.2
    have hy : μ.real B/2 < anchorDegree W B p.2 := hm.2.2
    have hl := (hp (lt_of_le_of_ne hn (Ne.symm hh))).1
    linarith
  have hQ : qSet W H = 0 := by
    unfold qSet
    rw [sq_cost W H hH, integral_congr_ae hH0]
    simp
  have hα := independent_mass_le W H hH hQ
  rw [ha] at hα
  let S := Bᶜ ∩ {x | anchorDegree W B x < 1/10}
  have hS : MeasurableSet S := hB.compl.inter (measurableSet_lt (measurable_anchorDegree W B) measurable_const)
  have hS0 : μ S = 0 := by
    rw [ae_iff] at hfloor
    have hEq : {x : I | ¬ (x ∉ B → 1/10 ≤ anchorDegree W B x)} = S := by
      ext x; simp [S, not_le]
    rwa [hEq] at hfloor
  let R := (Bᶜ \ H) \ S
  have hR : MeasurableSet R := (hB.compl.diff hH).diff hS
  have hRm : μ.real R ≥ 3/5 - μ.real B := by
    change 3/5-μ.real B ≤ μ.real ((Bᶜ \ H) \ S)
    rw [measureReal_sdiff_null ((measureReal_eq_zero_iff (measure_ne_top μ S)).2 hS0),
      measureReal_sdiff (show H ⊆ Bᶜ from inter_subset_left) hH]
    have hh := measureReal_add_measureReal_compl (μ := μ) hB
    simp at hh
    linarith
  have hdm : 0 ≤ 3/5 - μ.real B := by linarith
  obtain ⟨D,hD,hDR,hμD⟩ := Graphon.exists_measurable_subset_of_measure hR
    (by simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ R)] using ENNReal.ofReal_le_ofReal hRm)
  have hmD : μ.real D = 3/5 - μ.real B := by
    rw [measureReal_def,hμD]
    exact ENNReal.toReal_ofReal hdm
  refine ⟨D,hD,Set.disjoint_left.mpr (fun _ hx hxd => (hDR hxd).1.1 hx),hmD,?_⟩
  intro x hx
  have hout : x ∉ B := (hDR hx).1.1
  exact ⟨le_of_not_gt (fun hl => (hDR hx).2 ⟨hout,hl⟩),
    le_of_not_gt (fun hu => (hDR hx).1.2 ⟨hout,hu⟩)⟩

/-- The first outside-degree floor for a binary boundary graphon.
The anchor is any measurable independent set attaining mass two fifths. -/
theorem outside_anchorDegree_floor (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (ha : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : kernelEnergy μ W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) = 0) :
    ∀ᵐ x ∂μ, x ∉ A → 1/10 ≤ anchorDegree W A x := by
  by_contra h
  let S := Aᶜ ∩ {x | anchorDegree W A x < 1/10}
  have hb : 0 < μ.real S := by
    by_contra! hn
    have hz := (measureReal_eq_zero_iff (measure_ne_top μ S)).1 (le_antisymm hn measureReal_nonneg)
    apply h
    rw [ae_iff]
    have he : {x : I | ¬ (x ∉ A → 1/10 ≤ anchorDegree W A x)} = S := by
      ext x; simp [S,not_le]
    rwa [he]
  obtain ⟨E,hE,hd,hEp,hEu,_,hQ⟩ := cheap_initial_enlargement W A hA hza hb
  have hm₀ : μ.real (A ∪ E) = 2/5 + μ.real E := by
    rw [measureReal_union₀ hE.nullMeasurableSet hd.aedisjoint,hmA]
  obtain ⟨B,hB,hsub,hceil,hcost,hterm⟩ :=
    greedy_terminal W (A ∪ E) (hA.union hE) (by rw [hm₀]; linarith)
  have hgrow : 2/5 < μ.real B := by
    have hh := measureReal_mono (μ := μ) hsub
    rw [hm₀] at hh
    linarith
  have hQB : qSet W B ≤ (μ.real B-2/5)/10 := by
    change qSet W B ≤ qSet W (A ∪ E) + (μ.real B - μ.real (A ∪ E))/10 at hcost
    rw [hm₀] at hcost
    have hQ' : qSet W (A ∪ E) ≤ μ.real E/10-(μ.real E)^2/2 := hQ
    nlinarith only [hcost,hQ',sq_nonneg (μ.real E)]
  have hb' : μ.real B < 1/2 := by
    by_contra! hn
    have he := le_antisymm hceil hn
    have hf : kernelHalf μ (B.indicator (fun _ => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hB,?_ ,?_⟩
      · intro x; by_cases hx : x ∈ B <;> simp [hx]
      · simpa [integral_indicator_const _ hB] using he
    have hq := halfInf_le_energy W hf
    change halfInf μ W.toAEEqFun ≤ qSet W B at hq
    linarith only [hβ,hq,hQB,he]
  obtain ⟨D,hD,hBD,hmD,hprice⟩ := terminal_reservoir W ht ha B hB hb' (hterm hb')
  have hsmall : ∀ᵐ v ∂μ.restrict B, anchorDegree W D v ≤ 1/2-μ.real B := by
    filter_upwards [ae_restrict_of_ae (strict_large_neighborhood_pivot W ht B D hB hD hBD
      hgrow hb' hQB (fun x hx => (hprice x hx).2))] with v hv
    rw [anchorDegree_near]
    by_contra! hgt
    exact (not_lt_of_ge hβ.ge) (hv hgt.le)
  have hh := strict_small_neighborhood_pivot W ht hbin B D hB hD hBD hgrow hb'
    hQB hmD hprice hsmall
  exact (not_lt_of_ge hβ.ge) hh

/-- The same outside-degree floor for the actual binary graphon degree integral. -/
theorem outside_degree_floor (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (ha : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : kernelEnergy μ W.toAEEqFun (A.indicator (fun _ => (1 : ℝ))) = 0) :
    ∀ᵐ x ∂μ, x ∉ A → 1/10 ≤ ∫ y in A, W.toAEEqFun (x,y) ∂μ := by
  filter_upwards [outside_anchorDegree_floor W ht hbin ha hβ A hA hmA hza,
    Measure.ae_ae_of_ae_prod (row_eq W hbin)] with x hx he hnot
  have hh := integral_congr_ae (ae_restrict_of_ae (s := A) he)
  change (∫ y in A, W.toAEEqFun (x,y) ∂μ) = anchorDegree W A x at hh
  rw [hh]
  exact hx hnot

/-- For every measurable maximum independent anchor, the outside
degree is at least one tenth almost everywhere on its complement. -/
theorem binary_boundary_outside_degree_floor (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (ha : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0) :
    ∀ᵐ x ∂μ.restrict Aᶜ, 1/10 ≤ ∫ y in A, W.toAEEqFun (x,y) ∂μ := by
  have hz : qSet W A = 0 := by
    unfold qSet
    rw [sq_cost W A hA, integral_congr_ae hza]
    simp
  rw [ae_restrict_iff' hA.compl]
  exact outside_degree_floor W ht hbin ha hβ A hA hmA hz

end Erdos128StripCompactness
