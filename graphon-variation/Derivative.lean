import Insertion
import Saddle
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set Topology MeasureTheory Erdos128Strip
open scoped BigOperators

namespace Erdos128Variation
noncomputable section

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]

def oldQuota (u : I → ℝ) : ℝ := 1/2 - ∑ i, u i

def neighborhoodMass (N : I → Set X) (f : X → ℝ) (i : I) : ℝ :=
  ∫ x in N i, f x ∂μ

def insertionSlope (W : X × X → ℝ) (N : I → Set X) (pi : I → ℝ) (t : ℝ) : ℝ :=
  (halfInf (insertionMeasure μ t pi) (insertionKernel W N) - halfInf μ W)/t

def halfPrice (W : X × X → ℝ) (N : I → Set X) (pi : I → ℝ) (f : X → ℝ) : ℝ :=
  sSup (priceScore pi (neighborhoodMass μ N f) ''
    Icc (sellPrice μ W f) (buyPrice μ W f))

private theorem price_max_value {W : X × X → ℝ} {N : I → Set X} {pi : I → ℝ}
    {f : X → ℝ} {p : ℝ} (hp : p ∈ Icc (sellPrice μ W f) (buyPrice μ W f))
    (hm : ∀ r ∈ Icc (sellPrice μ W f) (buyPrice μ W f),
      priceScore pi (neighborhoodMass μ N f) r ≤ priceScore pi (neighborhoodMass μ N f) p) :
    halfPrice μ W N pi f = priceScore pi (neighborhoodMass μ N f) p :=
  IsGreatest.csSup_eq ⟨⟨p,hp,rfl⟩, by rintro _ ⟨r,hr,rfl⟩; exact hm r hr⟩

private theorem valid_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht h1
  exact ⟨ht,h1⟩

private theorem right_to_zero : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  nhdsWithin_le_nhds

private def correction (t k : ℝ) := t*k/(1-t)

private def trialSlope (B p t k c e r : ℝ) :=
  (t-2)*B+(1-t)*(p*k+c+e*|k|)+r*t*k^2/2

private theorem trial_identity (B p t k c e r : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ((1-t)^2 * (B+p*correction t k + e*|correction t k| +
      r*(correction t k)^2/2) + t*(1-t)*c - B)/t =
        trialSlope B p t k c e r := by
  have ht₀ := ht.1.ne'
  have ht₁ := (sub_pos.mpr ht.2).ne'
  unfold correction trialSlope
  rw [abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)]
  field_simp
  ring

private theorem trial_tendsto {l : Filter ℝ} (ht : Tendsto (id : ℝ → ℝ) l (𝓝 0))
    (B p e r : ℝ) {k c : ℝ → ℝ} {K C : ℝ}
    (hk : Tendsto k l (𝓝 K)) (hc : Tendsto c l (𝓝 C)) :
    Tendsto (fun t => trialSlope B p t (k t) (c t) e r) l
      (𝓝 (-2*B + p*K+C+e*|K|)) := by
  have h := ((ht.sub (tendsto_const_nhds (x := (2:ℝ)))).mul
      (tendsto_const_nhds (x := B))).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul
      ((((tendsto_const_nhds (x := p)).mul hk).add hc).add
        ((tendsto_const_nhds (x := e)).mul hk.abs)))
  have h' := ((((tendsto_const_nhds (x := r)).mul ht).mul (hk.pow 2)).div_const 2)
  convert h.add h' using 1 <;> first | rfl | ring

private theorem neighborhoodMass_diff_le (N : I → Set X)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) (i : I) :
    |neighborhoodMass μ N f i-neighborhoodMass μ N g i| ≤ ∫ x, |f x-g x| ∂μ := by
  have hfg := (profile_integrable μ hf).sub (profile_integrable μ hg)
  unfold neighborhoodMass
  rw [← integral_sub (profile_integrable μ hf).integrableOn (profile_integrable μ hg).integrableOn]
  have h := norm_integral_le_integral_norm (μ := μ.restrict (N i)) (fun x => f x-g x)
  simp only [Real.norm_eq_abs] at h
  exact h.trans (setIntegral_le_integral hfg.abs (Eventually.of_forall (fun x => abs_nonneg _)))

private theorem box_cross_diff (N : I → Set X)
    {f g : X → ℝ} (hf : Profile f) (hg : Profile g) {pi u : I → ℝ}
    (hs : ∑ i, pi i = 1) (hu : ∀ i, u i ∈ Icc 0 (pi i))
    {d : ℝ} (hd : (∫ x, |f x-g x| ∂μ) = d) :
    (∑ i, u i*neighborhoodMass μ N f i) ≤
      (∑ i, u i*neighborhoodMass μ N g i) + d := by
  have hd₀ : 0 ≤ d := hd ▸ integral_nonneg (fun _ => abs_nonneg _)
  have h (i : I) : u i*neighborhoodMass μ N f i ≤
      u i*neighborhoodMass μ N g i + pi i*d := by
    have hh := (le_abs_self _).trans (neighborhoodMass_diff_le μ N hf hg i)
    rw [hd] at hh
    calc
      _ ≤ u i*(neighborhoodMass μ N g i+d) :=
        mul_le_mul_of_nonneg_left (by linarith only [hh]) (hu i).1
      _ ≤ _ := by rw [mul_add]; gcongr; exact (hu i).2
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

private theorem upperSlope {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1)
    {f : X → ℝ} (hf : kernelHalf μ f) (hopt : kernelEnergy μ W f = halfInf μ W)
    {v : ℝ} (hv : halfPrice μ W N pi f - 2*halfInf μ W < v) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), insertionSlope μ W N pi t < v := by
  let B := halfInf μ W
  let z := neighborhoodMass μ N f
  obtain ⟨p, hp, u, hu, heq, hAff, hmax⟩ := attained_price_box pi z hpi
    (optimal_threshold_order μ hW hsym hf hopt)
  let a := sellPrice μ W f
  let b := buyPrice μ W f
  let k := oldQuota u
  let c := ∑ i, u i*z i
  let r := if 0 ≤ k then b else a
  have hr : r ∈ Icc a b := by
    have h := hp.1.trans hp.2
    dsimp [r]
    split <;> exact ⟨by first | exact h | rfl, by first | exact h | rfl⟩
  have hF := price_max_value μ hp hmax
  have hPay : r*k+c ≤ halfPrice μ W N pi f := by
    rw [hF]
    exact hAff r hr
  let ε := (v-(halfPrice μ W N pi f-2*B))/(2*(1+|k|))
  have hε : 0 < ε := div_pos (sub_pos.mpr hv) (by positivity)
  have hGap : -2*B+r*k+c+ε*|k| < v := by
    have hpos : 0 < 2*(1+|k|) := by positivity
    have he : ε*(2*(1+|k|)) = v-(halfPrice μ W N pi f-2*B) := by
      dsimp [ε]; field_simp
    nlinarith only [hPay, he, hε, mul_nonneg hε.le (abs_nonneg k)]
  obtain ⟨room, hrm, hrec⟩ := fixed_half_recovery μ hW hsym hf ε hε
  have hδ : Tendsto (fun t => correction t k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold correction
    convert (right_to_zero.mul (tendsto_const_nhds (x := k))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub right_to_zero)
      (by norm_num : (1:ℝ)-0 ≠ 0) using 1 <;> first | rfl | norm_num
  have hlim := trial_tendsto right_to_zero B r ε 1
    (tendsto_const_nhds (x := k)) ((tendsto_const_nhds (x := c)).add hδ.abs)
  simp only [abs_zero, add_zero] at hlim
  filter_upwards [valid_small, (tendsto_order.1 hδ.abs).2 room (by simpa using hrm),
    (tendsto_order.1 hlim).2 v hGap] with t ht hroom hlt
  let δ := correction t k
  obtain ⟨g,hg,hgm,hd,hgQ⟩ := hrec δ hroom
  obtain ⟨G,hG,hGm,hGold,hGnew⟩ := insertion_realize_half μ t pi u ⟨ht.1.le,ht.2⟩ hpi hu hg hgm
  have hOld : G ∘ Sum.inl = g := funext hGold
  letI := insertion_probability μ t pi ⟨ht.1.le,ht.2.le⟩ hpi hs
  have hcost := half_value_le (insertionMeasure μ t pi) (insertion_kernel_profile hW N hN)
    (show kernelHalf (insertionMeasure μ t pi) G from ⟨hG.1,hG.2,hGm⟩)
  rw [insertion_energy μ t pi ⟨ht.1.le,ht.2.le⟩ hpi hs hW N hN hG, hOld] at hcost
  simp_rw [hGnew, hGold] at hcost
  change halfInf (insertionMeasure μ t pi) (insertionKernel W N) ≤
    (1-t)^2*kernelEnergy μ W g + t*(1-t)*∑ i, u i*neighborhoodMass μ N g i at hcost
  have hmaxmul : max (a*δ) (b*δ) = r*δ := by
    have hab := hp.1.trans hp.2
    by_cases hk : 0 ≤ k
    · have hδ₀ : 0 ≤ δ := div_nonneg (mul_nonneg ht.1.le hk) (sub_nonneg.mpr ht.2.le)
      rw [show r = b by simp [r, hk]]
      exact max_eq_right (mul_le_mul_of_nonneg_right hab hδ₀)
    · have hδ₀ : δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le (le_of_not_ge hk)) (sub_nonneg.mpr ht.2.le)
      rw [show r = a by simp [r, hk]]
      exact max_eq_left (mul_le_mul_of_nonpos_right hab hδ₀)
  change kernelEnergy μ W g ≤ kernelEnergy μ W f + max (a*δ) (b*δ) + ε*|δ| + δ^2/2 at hgQ
  rw [hopt, hmaxmul] at hgQ
  have hcross := box_cross_diff μ N hg ⟨hf.1,hf.2.1⟩ hs hu hd
  have hupper : insertionSlope μ W N pi t ≤ trialSlope B r t k (c+|δ|) ε 1 := by
    rw [← trial_identity B r t k (c+|δ|) ε 1 ht]
    unfold insertionSlope
    apply (div_le_div_iff_of_pos_right ht.1).mpr
    have hnon : 0 ≤ t*(1-t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
    have hq := mul_le_mul_of_nonneg_left hgQ (sq_nonneg (1-t))
    have hq' := mul_le_mul_of_nonneg_left hcross hnon
    dsimp [B, δ] at *
    linarith only [hcost, hq, hq']
  exact hupper.trans_lt hlt

private theorem occupied_restrict_neZero {f : X → ℝ} (hf : Profile f)
    (hm : 0 < ∫ x, f x ∂μ) : NeZero (μ.restrict {x | 0 < f x}) := by
  have hs : Function.support f = {x | 0 < f x} := by
    ext x
    exact ⟨fun h => lt_of_le_of_ne (hf.2 x).1 (Ne.symm h), fun h => ne_of_gt h⟩
  have hpos : 0 < μ {x | 0 < f x} := by
    rw [← hs]
    exact (integral_pos_iff_support_of_nonneg (fun x => (hf.2 x).1) (profile_integrable μ hf)).1 hm
  constructor
  intro h
  have he := congrArg (fun (ν : Measure X) => ν univ) h
  simpa [Measure.restrict_apply MeasurableSet.univ, ne_of_gt hpos] using he

/-- For a half the essential-extremum interval is exactly the set of admissible prices. -/
theorem legal_price_iff {W : X × X → ℝ} (hW : Profile W) {f : X → ℝ}
    (hf : kernelHalf μ f) (p : ℝ) :
    LegalPrice μ W f p ↔ p ∈ Icc (sellPrice μ W f) (buyPrice μ W f) := by
  have hfp : Profile f := ⟨hf.1,hf.2.1⟩
  refine ⟨fun h => ⟨?_,?_⟩, band_prices_legal μ hW hfp⟩
  · letI := occupied_restrict_neZero μ hfp (by rw [hf.2.2]; norm_num)
    have hcost := (ae_restrict_iff' (measurableSet_lt measurable_const hf.1)).2 h.1
    have hb : IsCoboundedUnder (· ≤ ·) (ae (μ.restrict {x | 0 < f x})) (degree μ W f) :=
      isCoboundedUnder_le_of_le (α := ℝ) _ (fun x => ((degree_profile μ hW hfp).2 x).1)
    exact essSup_le_of_ae_le p hcost hb
  · have hc := profile_complement hfp
    have hm : 0 < ∫ x, 1-f x ∂μ := by
      rw [integral_sub (integrable_const _) (profile_integrable μ hfp), hf.2.2]
      norm_num
    have hs : {x | f x < 1} = {x | 0 < 1-f x} := by
      ext x
      exact (sub_pos (a := 1) (b := f x)).symm
    letI : NeZero (μ.restrict {x | f x < 1}) :=
      hs.symm ▸ occupied_restrict_neZero μ hc hm
    have hcost := (ae_restrict_iff' (measurableSet_lt hf.1 measurable_const)).2 h.2
    have hb : IsCoboundedUnder (· ≥ ·) (ae (μ.restrict {x | f x < 1})) (degree μ W f) :=
      isCoboundedUnder_le_of_le (α := ℝᵒᵈ) _ (fun x => ((degree_profile μ hW hfp).2 x).2)
    exact le_essInf_of_ae_le p hcost hb

theorem half_price_attained {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X)
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) {f : X → ℝ}
    (hf : kernelHalf μ f) (hopt : kernelEnergy μ W f = halfInf μ W) :
    ∃ p ∈ Icc (sellPrice μ W f) (buyPrice μ W f),
      halfPrice μ W N pi f = priceScore pi (neighborhoodMass μ N f) p ∧
        ∀ r ∈ Icc (sellPrice μ W f) (buyPrice μ W f),
          priceScore pi (neighborhoodMass μ N f) r ≤ priceScore pi (neighborhoodMass μ N f) p := by
  obtain ⟨p, hp, _, _, _, _, hm⟩ := attained_price_box pi (neighborhoodMass μ N f) hpi
    (optimal_threshold_order μ hW hsym hf hopt)
  exact ⟨p,hp,price_max_value μ hp hm,hm⟩

/-- Every finer nontrivial right filter has a further joint cluster filter whose
actual enlarged optimizers yield an old minimizer and its limiting slope. -/
private theorem slope_cluster {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1)
    (l₀ : Filter ℝ) [l₀.NeBot] (hl₀ : l₀ ≤ 𝓝[>] (0:ℝ)) :
    ∃ (l : Filter ℝ) (_ : l.NeBot) (g : X → ℝ), l ≤ l₀ ∧ kernelHalf μ g ∧
      kernelEnergy μ W g = halfInf μ W ∧
      Tendsto (insertionSlope μ W N pi) l (𝓝 (halfPrice μ W N pi g - 2*halfInf μ W)) := by
  classical
  let B := halfInf μ W
  let ν (t : ℝ) := insertionMeasure μ t pi
  let K := insertionKernel W N
  let β (t : ℝ) := halfInf (ν t) K
  have hK := insertion_kernel_profile hW N hN
  have heach (t : ℝ) : ∃ F : X ⊕ I → ℝ, Profile F ∧
      (t ∈ Ioo (0:ℝ) 1 → kernelHalf (ν t) F ∧ kernelEnergy (ν t) K F = β t) := by
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · letI := insertion_probability μ t pi ⟨h.1.le,h.2.le⟩ hpi hs
      obtain ⟨F,hF,hopt⟩ := half_value_attained (ν t) K hK
      exact ⟨F, ⟨hF.1,hF.2.1⟩, fun _ => ⟨hF,hopt⟩⟩
    · exact ⟨fun _ => 0, ⟨measurable_const,fun _ => by norm_num⟩,fun hh => (h hh).elim⟩
  choose F hF hFopt using heach
  let x (t : ℝ) : X → ℝ := F t ∘ Sum.inl
  let u (t : ℝ) (i : I) : ℝ := pi i*F t (Sum.inr i)
  have hx (t : ℝ) : Profile (x t) := (hF t).comp measurable_inl
  have hu (t : ℝ) (i : I) : u t i ∈ Icc 0 (pi i) :=
    ⟨mul_nonneg (hpi i) ((hF t).2 _).1, mul_le_of_le_one_right (hpi i) ((hF t).2 _).2⟩
  obtain ⟨l₁, hl₁, g, h₁₀, hg, htest₁⟩ := weak_profile_cluster μ l₀ x hx
  letI := hl₁
  let box : Set (I → ℝ) := {x | ∀ i, x i ∈ Icc 0 (pi i)}
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmap : Filter.map u l₁ ≤ 𝓟 box := by
    rw [le_principal_iff]
    change ∀ᶠ t in l₁, u t ∈ box
    exact Eventually.of_forall hu
  obtain ⟨u₀, hu₀, hcl⟩ := hbox.exists_mapClusterPt hmap
  obtain ⟨U, hU, hu_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  let l : Filter ℝ := U
  have hl : l.NeBot := inferInstance
  have h₀ : l ≤ l₀ := hU.trans h₁₀
  letI := hl
  have hright : l ≤ 𝓝[>] (0:ℝ) := h₀.trans hl₀
  have ht := right_to_zero.mono_left hright
  have hsmall := valid_small.filter_mono hright
  have htest (S : Set X) (hm : MeasurableSet S) := (htest₁ S hm).mono_left hU
  let k (t : ℝ) := oldQuota (u t)
  let k₀ := oldQuota u₀
  let c (t : ℝ) := ∑ i, u t i*neighborhoodMass μ N (x t) i
  let c₀ := ∑ i, u₀ i*neighborhoodMass μ N g i
  have hut (i : I) : Tendsto (fun t => u t i) l (𝓝 (u₀ i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hu_lim
  have hk : Tendsto k l (𝓝 k₀) := by
    exact (tendsto_const_nhds (x := (1/2:ℝ))).sub (tendsto_finsetSum _ (fun i _ => hut i))
  have hc : Tendsto c l (𝓝 c₀) :=
    tendsto_finsetSum _ (fun i _ => (hut i).mul (htest (N i) (hN i)))
  have hδ : Tendsto (fun t => correction t (k t)) l (𝓝 0) := by
    unfold correction
    convert (ht.mul hk).div ((tendsto_const_nhds (x := (1:ℝ))).sub ht)
      (by norm_num : (1:ℝ)-0 ≠ 0) using 1 <;> first | rfl | norm_num
  have hmass : (fun t => (∫ y, x t y ∂μ)-1/2) =ᶠ[l] fun t => correction t (k t) := by
    filter_upwards [hsmall] with t ht'
    exact insertion_mass_balance μ t pi ⟨ht'.1.le,ht'.2⟩ hpi (hF t) ((hFopt t ht').1.2.2)
  have hlimMass := (htest univ MeasurableSet.univ).sub_const (1/2:ℝ)
  simp only [setIntegral_univ] at hlimMass
  have hh := tendsto_nhds_unique hlimMass (hδ.congr' hmass.symm)
  have hhalf : kernelHalf μ g := ⟨hg.1,hg.2, sub_eq_zero.mp hh⟩
  have henergy : β =ᶠ[l] fun t => (1-t)^2*kernelEnergy μ W (x t)+t*(1-t)*c t := by
    filter_upwards [hsmall] with t ht'
    rw [← (hFopt t ht').2, insertion_energy μ t pi ⟨ht'.1.le,ht'.2.le⟩ hpi hs hW N hN (hF t)]
    rfl
  have hQ := kernel_energy_tendsto μ x g hx hg htest W hW
  have hβ : Tendsto β l (𝓝 (kernelEnergy μ W g)) := by
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub ht
    have h₂ := ((h₁.pow 2).mul hQ).add ((ht.mul h₁).mul hc)
    simp only [sub_zero, one_pow, one_mul, zero_mul, add_zero] at h₂
    exact h₂.congr' henergy.symm
  obtain ⟨f,hf,hfopt⟩ := half_value_attained μ W hW
  let M := halfPrice μ W N pi f - 2*B + 1
  have hM := (upperSlope μ hW hsym N hN pi hpi hs hf hfopt
    (lt_add_one (halfPrice μ W N pi f - 2*B))).filter_mono hright
  have hbound : ∀ᶠ t in l, β t ≤ B+t*M := by
    filter_upwards [hM,hsmall] with t hm hvalid
    have hh : (β t-B)/t < M := hm
    linarith only [(div_lt_iff₀ hvalid.1).mp hh]
  have hlimBound : Tendsto (fun t => B+t*M) l (𝓝 B) := by
    simpa only [id_eq,zero_mul,add_zero] using (tendsto_const_nhds (x := B)).add (ht.mul_const M)
  have hop : kernelEnergy μ W g = B :=
    le_antisymm (le_of_tendsto_of_tendsto hβ hlimBound hbound) (half_value_le μ hW hhalf)
  obtain ⟨p,hp,hval,_⟩ := half_price_attained μ hW hsym N pi hpi hhalf hop
  have hprice := band_prices_legal μ hW hg hp
  let V := halfPrice μ W N pi g - 2*B
  refine ⟨l,hl,g,h₀,hhalf,hop,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro v hv
    have hpay : V ≤ -2*B+p*k₀+c₀ := by
      have hh := priceScore_le_affine pi (neighborhoodMass μ N g) u₀ p (show ∀ i, u₀ i ∈ Icc 0 (pi i) from hu₀)
      rw [← hval] at hh
      change halfPrice μ W N pi g ≤ p*k₀+c₀ at hh
      dsimp [V]; linarith only [hh]
    let ε := (V-v)/(2*(1+|k₀|))
    have hε : 0 < ε := div_pos (sub_pos.mpr hv) (by positivity)
    have hGap : v < -2*B+p*k₀+c₀+(-ε)*|k₀| := by
      have he : ε*(2*(1+|k₀|)) = V-v := by dsimp [ε]; field_simp
      nlinarith only [hpay, he, hε, mul_nonneg hε.le (abs_nonneg k₀)]
    have htrial := trial_tendsto ht B p (-ε) (-1) hk hc
    have hlow := moving_profiles_lower μ x g hx hhalf htest hW hsym p hprice ε hε
    filter_upwards [hsmall,henergy,hmass,hlow,(tendsto_order.1 htrial).1 v hGap]
      with t ht' hE hmass' hL hlt
    have hL' : B+p*correction t (k t) ≤
        kernelEnergy μ W (x t)+ε*|correction t (k t)|+(correction t (k t))^2/2 := by
      simpa only [hmass'] using hL
    have hS : trialSlope B p t (k t) (c t) (-ε) (-1) ≤ insertionSlope μ W N pi t := by
      rw [← trial_identity B p t (k t) (c t) (-ε) (-1) ht']
      change _ ≤ (β t - B)/t
      apply (div_le_div_iff_of_pos_right ht'.1).mpr
      rw [hE]
      have hL'' := mul_le_mul_of_nonneg_left hL' (sq_nonneg (1-t))
      linarith only [hL'']
    exact hlt.trans_le hS
  · intro v hv
    exact (upperSlope μ hW hsym N hN pi hpi hs hhalf hop hv).filter_mono hright

/-- The graph-changing right first variation, with the outer minimum attained.
The inner maximum is attained at every genuine minimizing half by
`half_price_attained`. No atomlessness or uniqueness of a minimizing half is required. -/
theorem graphon_right_first_variation {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) :
    ∃ g : X → ℝ, kernelHalf μ g ∧ kernelEnergy μ W g = halfInf μ W ∧
      (∀ f : X → ℝ, kernelHalf μ f → kernelEnergy μ W f = halfInf μ W →
        halfPrice μ W N pi g ≤ halfPrice μ W N pi f) ∧
      Tendsto (insertionSlope μ W N pi) (𝓝[>] (0:ℝ))
        (𝓝 (halfPrice μ W N pi g - 2*halfInf μ W)) := by
  let R := 𝓝[>] (0:ℝ)
  let B := halfInf μ W
  have min_of_cluster {l : Filter ℝ} [l.NeBot] (hl : l ≤ R) {g : X → ℝ}
      (hg : Tendsto (insertionSlope μ W N pi) l (𝓝 (halfPrice μ W N pi g - 2*B)))
      {f : X → ℝ} (hf : kernelHalf μ f) (hfopt : kernelEnergy μ W f = B) :
      halfPrice μ W N pi g ≤ halfPrice μ W N pi f := by
    by_contra! h
    let v := ((halfPrice μ W N pi g - 2*B)+(halfPrice μ W N pi f - 2*B))/2
    have huv : halfPrice μ W N pi f - 2*B < v := by dsimp [v]; linarith only [h]
    have hlv : v < halfPrice μ W N pi g - 2*B := by dsimp [v]; linarith only [h]
    have hu := (upperSlope μ hW hsym N hN pi hpi hs hf hfopt huv).filter_mono hl
    have hv := (tendsto_order.1 hg).1 v hlv
    obtain ⟨_,h₁,h₂⟩ := (hu.and hv).exists
    exact (not_lt_of_ge h₁.le h₂)
  obtain ⟨l,hl,g,hsub,hg,hgopt,hgLim⟩ :=
    slope_cluster μ hW hsym N hN pi hpi hs R le_rfl
  letI := hl
  have hgMin := fun f hf hfopt => min_of_cluster hsub hgLim (f := f) hf hfopt
  refine ⟨g,hg,hgopt,hgMin,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro v hv
    by_contra! hn
    let S := {t | insertionSlope μ W N pi t ≤ v}
    let R' := R ⊓ 𝓟 S
    have hfreq : ∃ᶠ t in R, t ∈ S := hn
    haveI : R'.NeBot := frequently_mem_iff_neBot.mp hfreq
    obtain ⟨l',hl',g',hsub',hg',hgopt',hgLim'⟩ :=
      slope_cluster μ hW hsym N hN pi hpi hs R' inf_le_left
    letI := hl'
    have hle : halfPrice μ W N pi g' ≤ halfPrice μ W N pi g :=
      min_of_cluster (hsub'.trans inf_le_left) hgLim' hg hgopt
    have heq := le_antisymm hle (hgMin g' hg' hgopt')
    have hv' : v < halfPrice μ W N pi g' - 2*B := by rw [heq]; exact hv
    have hhigh := (tendsto_order.1 hgLim').1 v hv'
    have hlow : ∀ᶠ t in l', t ∈ S := le_principal_iff.mp (hsub'.trans inf_le_right)
    obtain ⟨_,h₁,h₂⟩ := (hhigh.and hlow).exists
    exact (not_lt_of_ge h₂ h₁)
  · intro v hv
    exact upperSlope μ hW hsym N hN pi hpi hs hg hgopt hv


/-- The value at zero is exactly the unperturbed value. -/
theorem insertion_value_zero {W : X × X → ℝ} (hW : Profile W)
    (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) :
    halfInf (insertionMeasure μ 0 pi) (insertionKernel W N) = halfInf μ W := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h0' : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  letI := insertion_probability μ 0 pi h0 hpi hs
  have hK := insertion_kernel_profile hW N hN
  obtain ⟨f,hf,hfopt⟩ := half_value_attained μ W hW
  obtain ⟨F,hF,hFm,hFold,_⟩ := insertion_realize_half μ 0 pi (fun _ => 0) h0' hpi
    (fun i => ⟨le_rfl,hpi i⟩) ⟨hf.1,hf.2.1⟩ (by simpa using hf.2.2)
  obtain ⟨G,hG,hGopt⟩ := half_value_attained (insertionMeasure μ 0 pi) _ hK
  have hFq := insertion_energy μ 0 pi h0 hpi hs hW N hN hF
  have hGq := insertion_energy μ 0 pi h0 hpi hs hW N hN ⟨hG.1,hG.2.1⟩
  simp only [sub_zero, one_pow, one_mul, zero_mul, add_zero] at hFq hGq
  have hFe : F ∘ Sum.inl = f := funext hFold
  have hg : kernelHalf μ (G ∘ Sum.inl) := by
    have hp : Profile (G ∘ Sum.inl) := (show Profile G from ⟨hG.1,hG.2.1⟩).comp measurable_inl
    have hm := insertion_mass_balance μ 0 pi h0' hpi ⟨hG.1,hG.2.1⟩ hG.2.2
    simp only [zero_mul, zero_div] at hm
    exact ⟨hp.1,hp.2,sub_eq_zero.mp hm⟩
  apply le_antisymm
  · rw [← hfopt, ← hFe, ← hFq]
    exact half_value_le _ hK ⟨hF.1,hF.2,hFm⟩
  · rw [← hGopt, hGq]
    exact half_value_le μ hW hg

/-- The same first variation in Mathlib's derivative API, with a genuine old
minimizer attaining the outer minimum. -/
theorem graphon_has_right_derivative {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) :
    ∃ g : X → ℝ, kernelHalf μ g ∧ kernelEnergy μ W g = halfInf μ W ∧
      (∀ f : X → ℝ, kernelHalf μ f → kernelEnergy μ W f = halfInf μ W →
        halfPrice μ W N pi g ≤ halfPrice μ W N pi f) ∧
      HasDerivWithinAt (fun t => halfInf (insertionMeasure μ t pi) (insertionKernel W N))
        (halfPrice μ W N pi g - 2*halfInf μ W) (Ioi 0) 0 := by
  obtain ⟨g,hg,hgopt,hgmin,hlim⟩ := graphon_right_first_variation μ hW hsym N hN pi hpi hs
  refine ⟨g,hg,hgopt,hgmin,(hasDerivWithinAt_iff_tendsto_slope'
    (show (0:ℝ) ∉ Ioi 0 by simp)).2 ?_⟩
  have hz := insertion_value_zero μ hW N hN pi hpi hs
  convert hlim using 1
  funext t
  simp [slope, hz, insertionSlope, div_eq_inv_mul]

/-- The derivative and admissibility of the graph perturbation, for a
triangle-free kernel and independent measurable insertion neighborhoods. -/
theorem triangle_free_insertion_right_derivative {W : X × X → ℝ} (hW : Profile W)
    (hsym : ∀ x y, W (x,y)=W (y,x)) (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    (hOld : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, W (x,y)*W (y,z)*W (z,x) = 0)
    (hIndependent : ∀ i, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ N i → y ∈ N i → W (x,y) = 0)
    (pi : I → ℝ) (hpi : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) :
    (∀ t ∈ Icc (0:ℝ) 1,
      IsProbabilityMeasure (insertionMeasure μ t pi) ∧ Profile (insertionKernel W N) ∧
        (∀ a b, insertionKernel W N (a,b) = insertionKernel W N (b,a)) ∧
        (∀ᵐ a ∂insertionMeasure μ t pi, ∀ᵐ b ∂insertionMeasure μ t pi,
          ∀ᵐ c ∂insertionMeasure μ t pi,
            insertionKernel W N (a,b)*insertionKernel W N (b,c)*
              insertionKernel W N (c,a) = 0)) ∧
    ∃ g : X → ℝ, kernelHalf μ g ∧ kernelEnergy μ W g = halfInf μ W ∧
      (∀ f : X → ℝ, kernelHalf μ f → kernelEnergy μ W f = halfInf μ W →
        halfPrice μ W N pi g ≤ halfPrice μ W N pi f) ∧
      HasDerivWithinAt (fun t => halfInf (insertionMeasure μ t pi) (insertionKernel W N))
        (halfPrice μ W N pi g - 2*halfInf μ W) (Ioi 0) 0 := by
  refine ⟨fun t ht => ⟨insertion_probability μ t pi ht hpi hs, insertion_kernel_profile hW N hN,
    insertion_kernel_symmetric hsym N, insertion_triangle_free μ t pi hsym N hOld hIndependent⟩, ?_⟩
  exact graphon_has_right_derivative μ hW hsym N hN pi hpi hs


end
end Erdos128Variation
