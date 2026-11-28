import StripExterior

open MeasureTheory Filter Set
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume

private theorem cut_eq_integral_anchorDegree (W : GraphonI)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (E A : Set I) : cut W E A = ∫ x in E, anchorDegree W A x ∂μ := by
  let ν := (μ.restrict E).prod (μ.restrict A)
  have hr : ∀ᵐ p ∂ν, W.toAEEqFun p = row W p.1 p.2 := by
    rw [show ν = (μ.prod μ).restrict (E ×ˢ A) from Measure.prod_restrict E A]
    exact ae_restrict_of_ae (row_eq W hb)
  have hi : Integrable (fun p : I × I => row W p.1 p.2) ν := by
    apply Integrable.of_bound (meas_row W).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖positiveIndicator W.toAEEqFun p‖ ≤ 1
      have h := positiveIndicator_bounds W.toAEEqFun p
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
  unfold cut
  rw [← Measure.prod_restrict, integral_congr_ae hr]
  exact integral_prod _ hi

private theorem reserve_anchorPrice (W : GraphonI) (A : Set I) {x : I}
    (hx : x ∈ lowAnchor W A ∪ middleAnchor W A) : anchorDegree W A x ≤ 1/5 := by
  rcases hx with h | h
  · exact (show anchorDegree W A x < 1/5 from h.2).le
  · exact (show anchorDegree W A x = 1/5 from h.2).le

private theorem integral_deficit_pos (W : GraphonI) (A E : Set I)
    (hL : MeasurableSet (lowAnchor W A)) (hE : MeasurableSet E)
    (hsub : E ⊆ lowAnchor W A ∪ middleAnchor W A)
    (hp : 0 < μ.real (E ∩ lowAnchor W A)) :
    0 < ∫ x in E, 1/5-anchorDegree W A x ∂μ := by
  have hz : Integrable (anchorDegree W A) (μ.restrict E) :=
    probability_bounded_integrable E (measurable_anchorDegree W A) (anchorDegree_bdd W A)
  have hi : Integrable (fun x => 1/5-anchorDegree W A x) (μ.restrict E) :=
    (integrable_const _).sub hz
  have hn : ∀ᵐ x ∂μ.restrict E, 0 ≤ 1/5-anchorDegree W A x := by
    rw [ae_restrict_iff' hE]
    exact Eventually.of_forall fun _ hx => sub_nonneg.mpr (reserve_anchorPrice W A (hsub hx))
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
  have hd : lowAnchor W A ⊆ Function.support (fun x => 1/5-anchorDegree W A x) :=
    fun _ hx => (sub_pos.mpr hx.2).ne'
  have hpos : 0 < (μ.restrict E) (lowAnchor W A) := by
    rw [Measure.restrict_apply hL,inter_comm]
    exact (pos_iff_ne_zero.2 (fun h => hp.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).2 h)))
  exact hpos.trans_le (measure_mono hd)

private theorem half_grow_indicator (U F : Set I) (hU : MeasurableSet U)
    (hF : MeasurableSet F) (hd : Disjoint U F) (t : ℝ) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 1)
    (hm : μ.real U + t * μ.real F = 1/2) :
    kernelHalf μ (fun x => U.indicator (fun _ => (1 : ℝ)) x +
      t * F.indicator (fun _ => (1 : ℝ)) x) := by
  refine ⟨(measurable_const.indicator hU).add (measurable_const.mul (measurable_const.indicator hF)),?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · simp [hx,Set.disjoint_left.mp hd hx]
    · by_cases hi : x ∈ F <;> simp [hx,hi,ht₁,ht₂]
  · have hi₁ := (integrable_const (1 : ℝ)).indicator (μ := μ) hU
    have hi₂ := (integrable_const (1 : ℝ)).indicator (μ := μ) hF
    rw [integral_add hi₁ (hi₂.const_mul t), integral_const_mul, integral_indicator_const _ hU,
      integral_indicator_const _ hF]
    simpa only [smul_eq_mul,mul_one] using hm

/-- A pivot seeing enough low and middle neighbors with positive low
incidence produces a strict half, by a constant fraction of its neighborhood. -/
theorem ae_no_cheap_low_pivot (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hβ : 1/50 ≤ halfInf μ W.toAEEqFun)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0) :
    ∀ᵐ v ∂μ.restrict A, 0 < anchorDegree W (lowAnchor W A) v →
      anchorDegree W (lowAnchor W A ∪ middleAnchor W A) v < 1/10 := by
  let L := lowAnchor W A
  let K := L ∪ middleAnchor W A
  have hL := measurable_lowAnchor W A hA
  have hK := hL.union (measurable_middleAnchor W A hA)
  filter_upwards [ae_restrict_of_ae (ae_neighbors_independent W ht)] with v hv hl
  by_contra! hn
  let E := near W K v
  have hE := meas_near W hK v
  have hEM : μ.real E = anchorDegree W K v := (anchorDegree_near W K v).symm
  have hcap : (1:ℝ)/10 ≤ μ.real E := by rw [hEM]; exact hn
  have hp : 0 < μ.real E := (by norm_num : (0:ℝ) < 1/10).trans_le hcap
  let t : ℝ := (1/10) / μ.real E
  have ht : 0 < t := div_pos (by norm_num) hp
  have ht₁ : t ≤ 1 := (div_le_one hp).2 hcap
  have htt : t * μ.real E = 1/10 := div_mul_cancel₀ _ hp.ne'
  have hEA : Disjoint A E := by
    apply Set.disjoint_left.mpr
    intro x hx he
    exact he.1.elim (fun h => h.1 hx) (fun h => h.1 hx)
  have hEQ : qSet W E = 0 := by
    have he := hv E hE fun x hx => hx.2
    unfold qSet
    rw [sq_cost W E hE,integral_congr_ae he]
    simp
  have hEL : E ∩ L = near W L v := by
    ext x
    change ((x ∈ L ∨ x ∈ middleAnchor W A) ∧ 0 < W.toAEEqFun (v,x)) ∧ x ∈ L ↔ _
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Or.inl h.1,h.2⟩,h.1⟩⟩
  have hpos : 0 < μ.real (E ∩ L) := by
    rw [hEL,← anchorDegree_near]
    exact hl
  have hd := integral_deficit_pos W A E hL hE inter_subset_left hpos
  have hcut : cut W E A < μ.real E/5 := by
    rw [cut_eq_integral_anchorDegree W hbin]
    have hi := probability_bounded_integrable E (measurable_anchorDegree W A) (anchorDegree_bdd W A)
    rw [integral_sub (integrable_const _) hi] at hd
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hd
    linarith only [hd]
  have hf := half_grow_indicator A E hA hE hEA t ht.le ht₁ (by rw [hmA,htt]; norm_num)
  have h₀ := halfInf_le_energy W hf
  rw [grow_cost W A E hA hE t,hza,hEQ] at h₀
  have h₁ := mul_lt_mul_of_pos_left hcut ht
  have heq : t * (μ.real E/5) = 1/50 := by rw [← mul_div_assoc,htt]; norm_num
  linarith only [hβ,h₀,h₁,heq]


private theorem anchorDegree_first_moment (W : GraphonI) (A D : Set I) :
    (∫ v in A, anchorDegree W D v ∂μ) = ∫ x in D, anchorDegree W A x ∂μ := by
  have h := cutMoments W A D (fun _ => (1 : ℝ)) measurable_const (by norm_num)
  simpa [anchorDegree,row] using h

/-- A positive low class of mass at most one tenth is impossible. -/
theorem lowAnchor_null_of_small (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0)
    (hsmall : μ.real (lowAnchor W A) ≤ 1/10) : μ (lowAnchor W A) = 0 := by
  let L := lowAnchor W A
  have hL := measurable_lowAnchor W A hA
  have hz : ∀ᵐ v ∂μ.restrict A, anchorDegree W L v = 0 := by
    filter_upwards [ae_middle_neighbor_mass_lower W ht hα A hA hmA,
      ae_no_cheap_low_pivot W ht hbin hβ.ge A hA hmA hza] with v hm hn
    apply le_antisymm _ (anchorDegree_bdd W L v).1
    by_contra! hl
    have hb := anchorDegree_mono W (subset_union_right (s := L) (t := middleAnchor W A)) v
    linarith only [hm,hn hl,hb,hsmall]
  have hl : ∀ᵐ x ∂μ.restrict L, 1/10 ≤ anchorDegree W A x := by
    rw [ae_restrict_iff' hL]
    filter_upwards [outside_anchorDegree_floor W ht hbin hα hβ A hA hmA hza] with x hx hl
    exact hx hl.1
  have hi := integral_mono_ae (integrable_const (1/10))
    (probability_bounded_integrable L (measurable_anchorDegree W A) (anchorDegree_bdd W A)) hl
  rw [← anchorDegree_first_moment W A L, integral_congr_ae hz, integral_zero] at hi
  simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hi
  exact (measureReal_eq_zero_iff (measure_ne_top μ L)).1 (by
    linarith only [hi,measureReal_nonneg (μ := μ) (s := L)])


private theorem highAnchor_mass_le (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hα : independenceRatio W = 2/5)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) :
    μ.real (highAnchor W A) ≤ 2/5 := by
  let C := highAnchor W A
  have hC := measurable_highAnchor W A hA
  have hM := measurable_middleAnchor W A hA
  obtain ⟨_,_,hz,_⟩ := exterior_profile_constraints W ht A hA hmA
  change W.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ (C ∪ middleAnchor W A))] 0 at hz
  rw [EventuallyEq, ae_restrict_iff' (hC.prod (hC.union hM))] at hz
  have hz' : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ C)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (hC.prod hC)]
    filter_upwards [hz] with p hp hh
    exact hp ⟨hh.1, Or.inl hh.2⟩
  have hQ : qSet W C = 0 := by
    unfold qSet
    rw [sq_cost W C hC, integral_congr_ae hz']
    simp
  simpa only [hα] using independent_mass_le W C hC hQ

theorem carve {R : Set I} (hR : MeasurableSet R) {m : ℝ}
    (hm : 0 ≤ m) (hcap : m ≤ μ.real R) :
    ∃ D ⊆ R, MeasurableSet D ∧ μ.real D = m := by
  obtain ⟨D,hD,hDR,hμD⟩ := Graphon.exists_measurable_subset_of_measure hR
    (by simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ R)] using
      ENNReal.ofReal_le_ofReal hcap)
  exact ⟨D,hDR,hD,by rw [measureReal_def,hμD,ENNReal.toReal_ofReal hm]⟩

private theorem reserve_exists (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hα : independenceRatio W = 2/5)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hbig : 1/10 < μ.real (lowAnchor W A)) :
    ∃ D ⊆ lowAnchor W A ∪ middleAnchor W A, MeasurableSet D ∧ μ.real D = 1/5 ∧
      0 < μ.real (D ∩ lowAnchor W A) ∧ μ.real (D ∩ middleAnchor W A) ≤ 1/10 := by
  let L := lowAnchor W A
  let M := middleAnchor W A
  let K := L ∪ M
  let C := highAnchor W A
  have hL := measurable_lowAnchor W A hA
  have hK := hL.union (measurable_middleAnchor W A hA)
  have hKC : K = Aᶜ \ C := by
    ext x
    change (x ∉ A ∧ anchorDegree W A x < 1/5) ∨
      (x ∉ A ∧ anchorDegree W A x = 1/5) ↔
      x ∉ A ∧ ¬(x ∉ A ∧ 1/5 < anchorDegree W A x)
    constructor
    · rintro (⟨ha,h⟩ | ⟨ha,h⟩) <;> exact ⟨ha,fun hc => by linarith [hc.2]⟩
    · rintro ⟨ha,h⟩
      rcases lt_or_eq_of_le (le_of_not_gt (fun hc => h ⟨ha,hc⟩)) with h' | h'
      · exact Or.inl ⟨ha,h'⟩
      · exact Or.inr ⟨ha,h'⟩
  have hcap : 1/5 ≤ μ.real K := by
    rw [hKC, measureReal_sdiff (show C ⊆ Aᶜ from inter_subset_left) (measurable_highAnchor W A hA)]
    have hc := measureReal_add_measureReal_compl (μ := μ) hA
    simp at hc
    linarith [highAnchor_mass_le W ht hα A hA hmA]
  let m : ℝ := min (1/5) (μ.real L)
  have hm : 1/10 < m := lt_min (by norm_num) hbig
  have hm' : m ≤ 1/5 := min_le_left _ _
  obtain ⟨E,hEL,hE,he⟩ := carve hL (by linarith only [hm] : 0 ≤ m) (min_le_right _ _)
  have hEK : E ⊆ K := hEL.trans subset_union_left
  obtain ⟨F,hFsub,hF,hf⟩ := carve (hK.diff hE) (sub_nonneg.mpr hm')
    (by rw [measureReal_sdiff hEK hE, he]; linarith only [hcap])
  have hef : Disjoint E F := Set.disjoint_left.mpr fun _ hx hy => (hFsub hy).2 hx
  refine ⟨E ∪ F, union_subset hEK (hFsub.trans sdiff_subset), hE.union hF, ?_, ?_, ?_⟩
  · rw [measureReal_union₀ hF.nullMeasurableSet hef.aedisjoint, he,hf]
    ring
  · have h := measureReal_mono (μ := μ)
      (show E ⊆ (E ∪ F) ∩ L from fun _ hx => ⟨Or.inl hx,hEL hx⟩)
    linarith only [h, he, hm]
  · have h := measureReal_mono (μ := μ)
      (show (E ∪ F) ∩ M ⊆ F from fun x hx => hx.1.elim
        (fun hy => False.elim ((ne_of_lt (hEL hy).2) hx.2.2)) id)
    linarith only [h,hf,hm]

private theorem ae_reserve_cap (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hβ : 1/50 ≤ halfInf μ W.toAEEqFun)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0)
    (D : Set I) (hsub : D ⊆ lowAnchor W A ∪ middleAnchor W A)
    (hDM : μ.real (D ∩ middleAnchor W A) ≤ 1/10) :
    ∀ᵐ v ∂μ.restrict A, anchorDegree W D v ≤ 1/10 := by
  filter_upwards [ae_no_cheap_low_pivot W ht hbin hβ A hA hmA hza] with v hv
  by_cases hl : 0 < anchorDegree W (lowAnchor W A) v
  · exact (anchorDegree_mono W hsub v).trans (hv hl).le
  · have hz : μ.real (near W (lowAnchor W A) v) = 0 := by
      rw [← anchorDegree_near]
      exact le_antisymm (le_of_not_gt hl) (anchorDegree_bdd W _ v).1
    rw [anchorDegree_near W D v]
    calc
      _ ≤ μ.real (near W (lowAnchor W A) v ∪ (D ∩ middleAnchor W A)) :=
        measureReal_mono (fun _ hx => (hsub hx.1).elim (fun hy => Or.inl ⟨hy,hx.2⟩)
          (fun hy => Or.inr ⟨hx.1,hy⟩))
      _ ≤ _ := (measureReal_union_le _ _).trans (by simpa only [hz,zero_add] using hDM)


private theorem ae_refill_bound (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A D : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0)
    (hD : MeasurableSet D) (hmD : μ.real D = 1/5)
    (hsub : D ⊆ lowAnchor W A ∪ middleAnchor W A)
    (hcap : ∀ᵐ v ∂μ.restrict A, anchorDegree W D v ≤ 1/10) :
    ∀ᵐ v ∂μ.restrict A, halfInf μ W.toAEEqFun ≤
      cut W (near W D v) A +
        (1/5 + anchorDegree W D v) * (1/10 - anchorDegree W D v) +
        (1/10 - anchorDegree W D v)^2 / 2 := by
  filter_upwards [hcap, ae_restrict_of_ae (ae_neighbors_independent W ht)] with v hv hn
  let E := near W D v
  let F := D \ E
  let U := A ∪ E
  let r := anchorDegree W D v
  let m : ℝ := 1/10 - r
  have hE := meas_near W hD v
  have hF := hD.diff hE
  have hAF : Disjoint A F :=
    Set.disjoint_left.mpr fun _ hx hy => (hsub hy.1).elim (fun h => h.1 hx) (fun h => h.1 hx)
  have hAE : Disjoint A E :=
    Set.disjoint_left.mpr fun _ hx hy => (hsub hy.1).elim (fun h => h.1 hx) (fun h => h.1 hx)
  have hEF : Disjoint E F := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hUF : Disjoint U F := disjoint_union_left.mpr ⟨hAF,hEF⟩
  have hU := hA.union hE
  have hr : μ.real E = r := (anchorDegree_near W D v).symm
  have hmF : μ.real F = 1/5 - r := by
    change μ.real (D \ E) = _
    rw [measureReal_sdiff (show E ⊆ D from inter_subset_left) hE, hmD, hr]
  have hpF : 0 < μ.real F := by linarith only [hmF,hv]
  let t : ℝ := m / μ.real F
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv) hpF.le
  have ht₁ : t ≤ 1 := (div_le_one hpF).2 (by dsimp [m]; linarith only [hmF])
  have htt : t * μ.real F = m := div_mul_cancel₀ _ hpF.ne'
  have hf := half_grow_indicator U F hU hF hUF t ht₀ ht₁ (by
    change μ.real (A ∪ E) + t * μ.real F = _
    rw [measureReal_union₀ hE.nullMeasurableSet hAE.aedisjoint, hmA, hr, htt]
    dsimp [m]; ring)
  have hEQ : qSet W E = 0 := by
    unfold qSet
    rw [sq_cost W E hE, integral_congr_ae (hn E hE fun _ hx => hx.2)]
    simp
  have hUQ : qSet W U = cut W E A := by
    change qSet W (A ∪ E) = _
    have hh : qSet W (A ∪ E) = qSet W A + cut W E A + qSet W E := sq_cost_union W hA hE hAE
    rwa [hza,hEQ,zero_add,add_zero] at hh
  have hb := halfInf_le_energy W hf
  rw [grow_cost W U F hU hF t, hUQ, cut_union_right W F A E hE hAE] at hb
  have hFA : cut W F A ≤ 1/5 * μ.real F :=
    cross_cost_upper W hF _ fun x hx => reserve_anchorPrice W A (hsub hx.1)
  have hFE := cut_upper W F E
  have hFQ := square_cost_upper W F hF
  have hFC : t * (cut W F A + cut W F E) ≤ (1/5+r)*m := by
    calc
      _ ≤ t * (1/5 * μ.real F + μ.real F * μ.real E) :=
        mul_le_mul_of_nonneg_left (add_le_add hFA hFE) ht₀
      _ = _ := by rw [hr, ← htt]; ring
  have hQQ : t^2 * qSet W F ≤ m^2/2 := by
    calc
      _ ≤ t^2 * (μ.real F ^ 2/2) := mul_le_mul_of_nonneg_left hFQ (sq_nonneg t)
      _ = _ := by rw [← htt]; ring
  change halfInf μ W.toAEEqFun ≤ cut W E A + (1/5 + r)*m + m^2/2
  linarith only [hb,hFC,hQQ]


/-- The large-low-class branch uses a common reserve and exact fractional refill
for each pivot. Its integrated quadratic saving is strict. -/
theorem lowAnchor_not_large (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0) :
    μ.real (lowAnchor W A) ≤ 1/10 := by
  by_contra! hbig
  obtain ⟨D,hsub,hD,hmD,hDL,hDM⟩ := reserve_exists W ht hα A hA hmA hbig
  have hcap := ae_reserve_cap W ht hbin hβ.ge A hA hmA hza D hsub hDM
  let z := anchorDegree W A
  let r := anchorDegree W D
  let m : I → ℝ := fun v => 1/10-r v
  let c : I → ℝ := fun v => ∫ y in D, row W v y * z y ∂μ
  have hiR := probability_bounded_integrable A (measurable_anchorDegree W D) (anchorDegree_bdd W D)
  have hiZ := probability_bounded_integrable D (measurable_anchorDegree W A) (anchorDegree_bdd W A)
  have hiM : Integrable m (μ.restrict A) := (integrable_const _).sub hiR
  have hiC : Integrable c (μ.restrict A) :=
    cutMoments_integrable W A D z (measurable_anchorDegree W A) (anchorDegree_bdd W A)
  have hiMM : Integrable (fun v => m v ^ 2) (μ.restrict A) := by
    apply probability_bounded_integrable A
      ((measurable_const.sub (measurable_anchorDegree W D)).pow_const 2)
    intro v
    have hb := anchorDegree_bdd W D v
    change 0 ≤ (1/10-r v)^2 ∧ (1/10-r v)^2 ≤ 1
    exact ⟨sq_nonneg _, by
      nlinarith only [hb.1,hb.2,mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]⟩
  have hfirst : (∫ v in A, r v ∂μ) = ∫ y in D, z y ∂μ := anchorDegree_first_moment W A D
  have hsecond : (∫ v in A, c v ∂μ) = ∫ y in D, z y * z y ∂μ :=
    cutMoments W A D z (measurable_anchorDegree W A) (anchorDegree_bdd W A)
  have hmI : (∫ v in A, m v ∂μ) = (1/5 : ℝ) * μ.real D - ∫ y in D, z y ∂μ := by
    unfold m
    rw [integral_sub (integrable_const _) hiR, hfirst]
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    rw [hmA,hmD]
    ring
  have hmpos : 0 < ∫ v in A, m v ∂μ := by
    have hp := integral_deficit_pos W A D (measurable_lowAnchor W A hA) hD hsub hDL
    rw [integral_sub (integrable_const _) hiZ] at hp
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hp
    rw [hmI]
    linarith only [hp]
  have hsqpos : 0 < ∫ v in A, m v ^ 2 ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => sq_nonneg (m v)) hiMM).2
    have h := (integral_pos_iff_support_of_nonneg_ae (hcap.mono fun _ hv => sub_nonneg.mpr hv) hiM).1 hmpos
    exact h.trans_le (measure_mono fun _ hv => pow_ne_zero _ hv)
  have hprice : (∫ y in D, z y * z y ∂μ) ≤
      (3/10 : ℝ) * (∫ y in D, z y ∂μ) - (1/50 : ℝ) * μ.real D := by
    have hbounds : ∀ᵐ y ∂μ.restrict D, 1/10 ≤ z y ∧ z y ≤ 1/5 := by
      rw [ae_restrict_iff' hD]
      filter_upwards [outside_anchorDegree_floor W ht hbin hα hβ A hA hmA hza] with y hy hyD
      refine ⟨hy ((hsub hyD).elim (fun h => h.1) (fun h => h.1)),reserve_anchorPrice W A (hsub hyD)⟩
    have hiZZ : Integrable (fun v => z v * z v) (μ.restrict D) :=
      probability_bounded_integrable D ((measurable_anchorDegree W A).mul (measurable_anchorDegree W A))
        (fun v => ⟨mul_nonneg (anchorDegree_bdd W A v).1 (anchorDegree_bdd W A v).1,
          mul_le_one₀ (anchorDegree_bdd W A v).2 (anchorDegree_bdd W A v).1 (anchorDegree_bdd W A v).2⟩)
    have hh := integral_mono_ae hiZZ ((hiZ.const_mul (3/10)).sub (integrable_const (1/50)))
      (hbounds.mono fun y hy => show z y * z y ≤ 3/10 * z y - 1/50 from by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)])
    change (∫ y in D, z y * z y ∂μ) ≤ ∫ y in D, (3/10 : ℝ) * z y - 1/50 ∂μ at hh
    rw [integral_sub (hiZ.const_mul (3/10)) (integrable_const _), integral_const_mul] at hh
    simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      mul_comm (μ.real D) (1/50 : ℝ)] using hh
  have hcompare : ∀ᵐ v ∂μ.restrict A, r v/5 - c v + m v^2/2 ≤ m v/10 := by
    filter_upwards [ae_refill_bound W ht A D hA hmA hza hD hmD hsub hcap] with v hv
    rw [hβ,cut_as_row_moment W hbin] at hv
    change (1:ℝ)/50 ≤ c v + (1/5 + r v) * (1/10-r v) + (1/10-r v)^2/2 at hv
    dsimp [m]
    nlinarith only [hv]
  have hsum := integral_mono_ae (((hiR.div_const 5).sub hiC).add (hiMM.div_const 2))
    (hiM.div_const 10) hcompare
  change (∫ v in A, (r v/5 - c v) + m v^2/2 ∂μ) ≤ ∫ v in A, m v/10 ∂μ at hsum
  have hadd := integral_add ((hiR.div_const 5).sub hiC) (hiMM.div_const 2)
  change (∫ v in A, r v/5 - c v + m v^2/2 ∂μ) =
    (∫ v in A, r v/5 - c v ∂μ) + (∫ v in A, m v^2/2 ∂μ) at hadd
  have hminus := integral_sub (hiR.div_const 5) hiC
  change (∫ v in A, r v/5 - c v ∂μ) =
    (∫ v in A, r v/5 ∂μ) - (∫ v in A, c v ∂μ) at hminus
  rw [hadd,hminus,integral_div,integral_div,integral_div,hfirst,hsecond,hmI] at hsum
  linarith only [hsum,hprice,hsqpos]

/-- Every measurable independent anchor of mass two fifths at the binary
triangle-free boundary has outside degree into the anchor at least one fifth a.e. -/
theorem binary_boundary_one_fifth_floor (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5) (hza : qSet W A = 0) :
    ∀ᵐ x ∂μ.restrict Aᶜ, 1/5 ≤ ∫ y in A, W.toAEEqFun (x,y) ∂μ := by
  have hL := lowAnchor_null_of_small W ht hbin hα hβ A hA hmA hza
    (lowAnchor_not_large W ht hbin hα hβ A hA hmA hza)
  have hnot : ∀ᵐ x ∂μ, x ∉ lowAnchor W A := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hL
  have heq := Measure.ae_ae_of_ae_prod (row_eq W hbin)
  rw [ae_restrict_iff' hA.compl]
  filter_upwards [hnot, heq] with x hx he hxA
  change x ∉ A at hxA
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  exact le_of_not_gt fun hl => hx ⟨hxA,hl⟩


/-- Independent-anchor form of the one-fifth floor. -/
theorem binary_boundary_independent_anchor_one_fifth_floor (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hbin : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50)
    (A : Set I) (hA : MeasurableSet A) (hmA : μ.real A = 2/5)
    (hza : W.toAEEqFun =ᵐ[(μ.prod μ).restrict (A ×ˢ A)] 0) :
    ∀ᵐ x ∂μ.restrict Aᶜ, 1/5 ≤ ∫ y in A, W.toAEEqFun (x,y) ∂μ := by
  apply binary_boundary_one_fifth_floor W ht hbin hα hβ A hA hmA
  unfold qSet
  rw [sq_cost W A hA, integral_congr_ae hza]
  simp

end Erdos128StripCompactness
