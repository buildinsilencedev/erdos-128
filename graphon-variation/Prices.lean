import Variation
import Mathlib.MeasureTheory.Function.EssSup

open MeasureTheory Filter Topology Set
open Erdos128Strip
open scoped ENNReal

namespace Erdos128Variation

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def sellPrice (W : X × X → ℝ) (f : X → ℝ) : ℝ :=
  essSup (degree μ W f) (μ.restrict {x | 0 < f x})

def buyPrice (W : X × X → ℝ) (f : X → ℝ) : ℝ :=
  essInf (degree μ W f) (μ.restrict {x | f x < 1})

private theorem positive_occupation {f : X → ℝ} (hf : Profile f) (hm : 0 < ∫ x, f x ∂μ) :
    0 < μ {x | 0 < f x} := by
  have hs : Function.support f = {x | 0 < f x} := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (hf.2 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  rw [← hs]
  exact (integral_pos_iff_support_of_nonneg (fun x => (hf.2 x).1) (profile_integrable μ hf)).1 hm

theorem sell_band_room {W : X × X → ℝ} (hW : Profile W)
    {f : X → ℝ} (hf : kernelHalf μ f) {c : ℝ} (hc : c < sellPrice μ W f) :
    0 < ∫ x in {x | c < degree μ W f x}, f x ∂μ := by
  let S : Set X := {x | 0 < f x}
  let A : Set X := {x | c < degree μ W f x}
  have hfp : Profile f := ⟨hf.1,hf.2.1⟩
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf.1
  have hpos : 0 < μ S := positive_occupation μ hfp (by rw [hf.2.2]; norm_num)
  letI : NeZero (μ.restrict S) := ⟨by
    intro h
    have hh := congrArg (fun (ν : Measure X) => ν Set.univ) h
    simpa [Measure.restrict_apply MeasurableSet.univ, ne_of_gt hpos] using hh⟩
  have hdb := (degree_profile μ hW hfp).2
  letI : (ae (μ.restrict S)).NeBot := by infer_instance
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (hfp.2 x).1)
    (profile_integrable μ hfp).integrableOn).2
  by_contra! hz
  have he : Function.support f = S := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (hfp.2 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  rw [he] at hz
  have hae : (fun x => degree μ W f x) ≤ᵐ[μ.restrict S] fun _ => c := by
    apply (ae_restrict_iff' hS).2
    rw [ae_iff]
    have heq : {x | ¬(x ∈ S → degree μ W f x ≤ c)} = S ∩ A := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, not_imp, not_le]
      rfl
    rw [heq]
    exact le_antisymm hz bot_le
  have hco : IsCoboundedUnder (· ≤ ·) (ae (μ.restrict S)) (degree μ W f) :=
    isCoboundedUnder_le_of_le _ (fun x => (hdb x).1)
  exact hc.not_ge (essSup_le_of_ae_le c hae hco)

theorem buy_band_room {W : X × X → ℝ} (hW : Profile W)
    {f : X → ℝ} (hf : kernelHalf μ f) {c : ℝ} (hc : buyPrice μ W f < c) :
    0 < ∫ x in {x | degree μ W f x < c}, 1-f x ∂μ := by
  let S : Set X := {x | f x < 1}
  let hfp : Profile f := ⟨hf.1,hf.2.1⟩
  have hbar := profile_complement hfp
  have hmass : 0 < ∫ x, 1-f x ∂μ := by
    rw [integral_sub (integrable_const (1:ℝ)) (profile_integrable μ hfp), hf.2.2]
    norm_num
  have hS : MeasurableSet S := measurableSet_lt hf.1 measurable_const
  have hpos : 0 < μ S := by
    simpa only [sub_pos] using positive_occupation μ hbar hmass
  letI : NeZero (μ.restrict S) := ⟨by
    intro h
    have hh := congrArg (fun (ν : Measure X) => ν Set.univ) h
    simpa [Measure.restrict_apply MeasurableSet.univ, ne_of_gt hpos] using hh⟩
  letI : (ae (μ.restrict S)).NeBot := by infer_instance
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (hbar.2 x).1)
    (profile_integrable μ hbar).integrableOn).2
  by_contra! hz
  have he : Function.support (fun x => 1-f x) = S := by
    ext x
    exact ⟨fun h => sub_pos.mp (lt_of_le_of_ne (hbar.2 x).1 (Ne.symm h)),
      fun h => ne_of_gt (sub_pos.mpr h)⟩
  rw [he] at hz
  have hae : (fun _ => c) ≤ᵐ[μ.restrict S] degree μ W f := by
    apply (ae_restrict_iff' hS).2
    rw [ae_iff]
    have heq : {x | ¬(x ∈ S → c ≤ degree μ W f x)} = S ∩ {x | degree μ W f x < c} := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, not_imp, not_le]
    rw [heq]
    exact le_antisymm hz bot_le
  have hco : IsCoboundedUnder (· ≥ ·) (ae (μ.restrict S)) (degree μ W f) :=
    isCoboundedUnder_le_of_le (α := ℝᵒᵈ) _ (fun x => (degree_profile μ hW hfp).2 x |>.2)
  exact hc.not_ge (le_essInf_of_ae_le c hae hco)

theorem band_prices_legal {W : X × X → ℝ} (hW : Profile W) {f : X → ℝ} (hf : Profile f)
    {p : ℝ} (hp : p ∈ Icc (sellPrice μ W f) (buyPrice μ W f)) :
    LegalPrice μ W f p := by
  have hd := degree_profile μ hW hf
  constructor
  · have H : ∀ᵐ x ∂μ.restrict {x | 0 < f x}, degree μ W f x ≤ sellPrice μ W f :=
      ae_le_essSup (f := degree μ W f) (by
        refine ⟨1, ?_⟩
        change ∀ᶠ x in ae (μ.restrict {x | 0 < f x}), degree μ W f x ≤ 1
        exact Eventually.of_forall fun x => (hd.2 x).2)
    filter_upwards [(ae_restrict_iff' (measurableSet_lt measurable_const hf.1)).1 H] with x hx h
    exact (hx h).trans hp.1
  · have H : ∀ᵐ x ∂μ.restrict {x | f x < 1}, buyPrice μ W f ≤ degree μ W f x :=
      ae_essInf_le (f := degree μ W f) (by
        refine ⟨0, ?_⟩
        change ∀ᶠ x in ae (μ.restrict {x | f x < 1}), 0 ≤ degree μ W f x
        exact Eventually.of_forall fun x => (hd.2 x).1)
    filter_upwards [(ae_restrict_iff' (measurableSet_lt hf.1 measurable_const)).1 H] with x hx h
    exact hp.2.trans (hx h)

private theorem degree_mono_profile {W : X × X → ℝ} (hW : Profile W)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) (hfg : ∀ x, f x ≤ g x) (x : X) :
    degree μ W f x ≤ degree μ W g x := by
  unfold degree
  apply integral_mono
    (profile_integrable μ ((hW.comp (measurable_const.prodMk measurable_id)).mul hf))
    (profile_integrable μ ((hW.comp (measurable_const.prodMk measurable_id)).mul hg))
  intro y
  exact mul_le_mul_of_nonneg_left (hfg y) (hW.2 _).1

private theorem degree_cost_bounds {W : X × X → ℝ} (hW : Profile W)
    {f r : X → ℝ} (hf : Profile f) (hr : Profile r)
    {S : Set X} (hs : ∀ x ∉ S, r x = 0)
    {b : ℝ} :
    ((∀ x ∈ S, degree μ W f x ≤ b) →
      (∫ x, r x * degree μ W f x ∂μ) ≤ b * ∫ x, r x ∂μ) ∧
    ((∀ x ∈ S, b ≤ degree μ W f x) →
      b * (∫ x, r x ∂μ) ≤ ∫ x, r x * degree μ W f x ∂μ) := by
  have hd := profile_integrable μ (hr.mul (degree_profile μ hW hf))
  have hi := (profile_integrable μ hr).const_mul b
  constructor
  · intro h
    rw [← integral_const_mul]
    apply integral_mono hd hi
    intro x
    by_cases hx : x ∈ S
    · simp only
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (h x hx) (hr.2 x).1
    · simp [hs x hx]
  · intro h
    rw [← integral_const_mul]
    apply integral_mono hi hd
    intro x
    by_cases hx : x ∈ S
    · simp only
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (h x hx) (hr.2 x).1
    · simp [hs x hx]

theorem optimal_threshold_order {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x))
    {f : X → ℝ} (hf : kernelHalf μ f) (hopt : kernelEnergy μ W f = halfInf μ W) :
    sellPrice μ W f ≤ buyPrice μ W f := by
  by_contra! h
  let a := sellPrice μ W f
  let b := buyPrice μ W f
  let hfp : Profile f := ⟨hf.1,hf.2.1⟩
  let c := (2*a+b)/3
  let d := (a+2*b)/3
  have hc : c < a := by dsimp [c,a,b]; linarith
  have hd : b < d := by dsimp [d,a,b]; linarith
  have hgap : 0 < c-d := by dsimp [c,d,a,b]; linarith
  let S := {x | c < degree μ W f x}
  let T := {x | degree μ W f x < d}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (degree_profile μ hW hfp).1
  have hT : MeasurableSet T := measurableSet_lt (degree_profile μ hW hfp).1 measurable_const
  have hSm : 0 < ∫ x in S, f x ∂μ := sell_band_room μ hW hf hc
  have hTm : 0 < ∫ x in T, 1-f x ∂μ := buy_band_room μ hW hf hd
  let r := min (c-d) (min (∫ x in S, f x ∂μ) (∫ x in T, 1-f x ∂μ))/2
  have hr : 0 < r := div_pos (lt_min hgap (lt_min hSm hTm)) (by norm_num)
  have hrg : r < c-d := by
    dsimp [r]
    linarith only [min_le_left (c-d) (min (∫ x in S, f x ∂μ) (∫ x in T, 1-f x ∂μ)), hgap]
  have hrsmall : r ≤ min (∫ x in S, f x ∂μ) (∫ x in T, 1-f x ∂μ) := by
    dsimp [r]
    linarith only [min_le_right (c-d) (min (∫ x in S, f x ∂μ) (∫ x in T, 1-f x ∂μ)),
      lt_min hSm hTm]
  obtain ⟨u,hu,huf,hus,hum⟩ := select_on μ hfp hS hr.le (hrsmall.trans (min_le_left _ _))
  obtain ⟨v,hv,hvf,hvs,hvm⟩ := select_on μ (profile_complement hfp) hT
    hr.le (hrsmall.trans (min_le_right _ _))
  let g := fun x => f x-u x
  have hg : Profile g := profile_sub hfp hu huf
  have hq : Profile (fun x => g x+v x) := profile_add hg hv (fun x =>
    (hvf x).trans (by dsimp [g]; linarith [(hu.2 x).1]))
  have hhalf : kernelHalf μ (fun x => g x+v x) := by
    refine ⟨hq.1,hq.2,?_⟩
    rw [integral_add (profile_integrable μ hg) (profile_integrable μ hv)]
    dsimp [g]
    rw [integral_sub (profile_integrable μ hfp) (profile_integrable μ hu), hum, hvm, hf.2.2]
    ring
  have h₁ := (degree_cost_bounds μ hW hfp hu hus (b := c)).2 (fun _ hx => hx.le)
  have h₂ := (degree_cost_bounds μ hW hg hv hvs (b := d)).1 (fun x hx =>
    (degree_mono_profile μ hW hg hfp (fun y => sub_le_self _ (hu.2 y).1) x).trans hx.le)
  have hul := energy_move_remainder μ hW hu
  have hvl := energy_move_remainder μ hW hv
  rw [hum] at h₁ hul
  rw [hvm] at h₂ hvl
  have hmin := half_value_le μ hW hhalf
  rw [energy_add_profile μ hW hsym hg hv] at hmin
  have hgcost : kernelEnergy μ W g = _ := energy_remove_profile μ hW hsym hfp hu huf
  rw [hgcost, hopt] at hmin
  have H : 0 ≤ r*(d-c+r) := by nlinarith only [hmin,h₁,h₂,hul,hvl]
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hr (by linarith only [hrg]))

/-- An upper recovery profile for either sign of the old mass imbalance. -/
theorem fixed_half_recovery {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) {f : X → ℝ} (hf : kernelHalf μ f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ δ : ℝ, |δ| < r →
      ∃ g, Profile g ∧ (∫ x, g x ∂μ) = 1/2+δ ∧ (∫ x, |g x-f x| ∂μ) = |δ| ∧
        kernelEnergy μ W g ≤ kernelEnergy μ W f +
          max (sellPrice μ W f*δ) (buyPrice μ W f*δ) + ε*|δ| + δ^2/2 := by
  let a := sellPrice μ W f
  let b := buyPrice μ W f
  have hfp : Profile f := ⟨hf.1,hf.2.1⟩
  let S := {x | a-ε < degree μ W f x}
  let T := {x | degree μ W f x < b+ε}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (degree_profile μ hW hfp).1
  have hT : MeasurableSet T := measurableSet_lt (degree_profile μ hW hfp).1 measurable_const
  have hSm : 0 < ∫ x in S, f x ∂μ := sell_band_room μ hW hf (sub_lt_self _ hε)
  have hTm : 0 < ∫ x in T, 1-f x ∂μ := buy_band_room μ hW hf (lt_add_of_pos_right _ hε)
  refine ⟨_, lt_min hSm hTm, fun δ hδ => ?_⟩
  by_cases hsign : 0 ≤ δ
  · obtain ⟨v,hv,hvf,hvs,hvm⟩ := select_on μ (profile_complement hfp) hT hsign
      (by rw [abs_of_nonneg hsign] at hδ; exact hδ.le.trans (min_le_right _ _))
    refine ⟨fun x => f x+v x, profile_add hfp hv hvf, ?_, ?_, ?_⟩
    · rw [integral_add (profile_integrable μ hfp) (profile_integrable μ hv), hf.2.2, hvm]
    · have H (x : X) : |(f x+v x)-f x| = v x := by
        rw [add_sub_cancel_left, abs_of_nonneg (hv.2 x).1]
      simp_rw [H, hvm, abs_of_nonneg hsign]
    · rw [energy_add_profile μ hW hsym hfp hv, abs_of_nonneg hsign]
      have hq := (degree_cost_bounds μ hW hfp hv hvs (b := b+ε)).1 (fun _ hx => hx.le)
      have hr := energy_move_remainder μ hW hv
      rw [hvm] at hq hr
      nlinarith only [hq,hr,le_max_right (a*δ) (b*δ)]
  · have hsign' : δ<0 := lt_of_not_ge hsign
    obtain ⟨u,hu,huf,hus,hum⟩ := select_on μ hfp hS (neg_nonneg.mpr hsign'.le)
      (by rw [abs_of_neg hsign'] at hδ; exact hδ.le.trans (min_le_left _ _))
    refine ⟨fun x => f x-u x, profile_sub hfp hu huf, ?_, ?_, ?_⟩
    · rw [integral_sub (profile_integrable μ hfp) (profile_integrable μ hu), hf.2.2, hum, sub_neg_eq_add]
    · have H (x : X) : |(f x-u x)-f x| = u x := by
        have h : (f x-u x)-f x = -(u x) := by ring
        rw [h, abs_neg, abs_of_nonneg (hu.2 x).1]
      simp_rw [H, hum, abs_of_neg hsign']
    · rw [energy_remove_profile μ hW hsym hfp hu huf, abs_of_neg hsign']
      have hq := (degree_cost_bounds μ hW hfp hu hus (b := a-ε)).2 (fun _ hx => hx.le)
      have hr := energy_move_remainder μ hW hu
      rw [hum] at hq hr
      nlinarith only [hq, hr, le_max_left (a*δ) (b*δ)]

end
end Erdos128Variation
