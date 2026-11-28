import StripEqualitySupport

open MeasureTheory Filter Set
open scoped unitInterval BigOperators Sym2

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip

theorem meas_preserving_three :
    ∃ (e : (Fin 3 → I) ≃ᵐ I × (I × I)),
      (∀ x, e x = (x 0, x 1, x 2)) ∧
      MeasurePreserving e (Measure.pi (fun _ : Fin 3 => (volume : Measure I)))
        ((volume : Measure I).prod (volume.prod volume)) := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => I) 0
  let e₂ := (MeasurableEquiv.refl I).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => I))
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · intro x
    rfl
  · exact ((MeasurePreserving.id (volume : Measure I)).prod
        (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure I)))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure I)) 0)

/-- Zero triangle density, stated on the ordered triple product measure. -/
theorem triangle_product_zero (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) :
    ∀ᵐ p ∂((volume : Measure I).prod (volume.prod volume)),
      W.toAEEqFun (p.1,p.2.1) * W.toAEEqFun (p.1,p.2.2) *
        W.toAEEqFun (p.2.1,p.2.2) = 0 := by
  let T : SimpleGraph (Fin 3) := ⊤
  let μ := Measure.pi (fun _ : Fin 3 => (volume : Measure I))
  have hW := (integral_eq_zero_iff_of_nonneg_ae
    (Graphon.homDensityIntegrand_nonneg_ae T W)
    (Graphon.homDensityIntegrand_integrable T W)).1 ht
  have hs (i j : Fin 3) (hij : i ≠ j) : ∀ᵐ x ∂μ,
      W.toAEEqFun (x j, x i) = W.toAEEqFun (x i, x j) :=
    Graphon.ae_pairMap_of_prod i j hij W.toSymmKernel.symm_ae
  have h₀ : ∀ᵐ x ∂μ, W.toAEEqFun (x 0,x 1) * W.toAEEqFun (x 0,x 2) *
      W.toAEEqFun (x 1,x 2) = 0 := by
    filter_upwards [hW, hs 0 1 (by decide), hs 0 2 (by decide), hs 1 2 (by decide)] with x h hx hy hz
    change (∏ f ∈ T.edgeFinset, W.toAEEqFun (x (Quot.out f).1, x (Quot.out f).2)) = 0 at h
    obtain ⟨f,hf,hf0⟩ := Finset.prod_eq_zero_iff.mp h
    have hfne := Graphon.edge_out_ne (SimpleGraph.mem_edgeFinset.mp hf)
    generalize ha : (Quot.out f).1 = i at hf0 hfne
    generalize hb : (Quot.out f).2 = j at hf0 hfne
    fin_cases i <;> fin_cases j
    · exact (hfne rfl).elim
    · change W.toAEEqFun (x 0,x 1) = 0 at hf0
      rw [hf0, zero_mul, zero_mul]
    · change W.toAEEqFun (x 0,x 2) = 0 at hf0
      rw [hf0, mul_zero, zero_mul]
    · change W.toAEEqFun (x 1,x 0) = 0 at hf0
      rw [hx] at hf0
      rw [hf0, zero_mul, zero_mul]
    · exact (hfne rfl).elim
    · change W.toAEEqFun (x 1,x 2) = 0 at hf0
      rw [hf0, mul_zero]
    · change W.toAEEqFun (x 2,x 0) = 0 at hf0
      rw [hy] at hf0
      rw [hf0, mul_zero, zero_mul]
    · change W.toAEEqFun (x 2,x 1) = 0 at hf0
      rw [hz] at hf0
      rw [hf0, mul_zero]
    · exact (hfne rfl).elim
  obtain ⟨e,he,hmp⟩ := meas_preserving_three
  have h := (hmp.symm e).quasiMeasurePreserving.ae h₀
  filter_upwards [h] with p hp
  have eq := he (e.symm p)
  rw [e.apply_symm_apply] at eq
  have h0 : p.1 = e.symm p 0 := congrArg Prod.fst eq
  have h1 : p.2.1 = e.symm p 1 := congrArg (fun q : I × (I×I) => q.2.1) eq
  have h2 : p.2.2 = e.symm p 2 := congrArg (fun q : I × (I×I) => q.2.2) eq
  rw [h0,h1,h2]
  exact hp

/-- For almost every edge, its endpoints have disjoint positive neighborhoods
up to a null set. This formulation avoids a choice of representatives. -/
theorem edge_profiles_disjoint (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) :
    ∀ᵐ p ∂((volume : Measure I).prod volume), 0 < W.toAEEqFun p →
      ∀ᵐ z ∂(volume : Measure I),
        W.toAEEqFun (p.1,z) = 0 ∨ W.toAEEqFun (p.2,z) = 0 := by
  have h := (measurePreserving_prodAssoc (volume : Measure I) volume volume).quasiMeasurePreserving.ae
    (triangle_product_zero W ht)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with p hp hedge
  filter_upwards [hp] with z hz
  change W.toAEEqFun p * W.toAEEqFun (p.1,z) * W.toAEEqFun (p.2,z) = 0 at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left hedge.ne')
  · exact Or.inr h

/-- Degree in the positive-support neighborhood restricted to the anchor. -/
def anchorDegree (W : GraphonI) (A : Set I) (x : I) : ℝ :=
  ∫ z in A, positiveIndicator W.toAEEqFun (x,z) ∂(volume : Measure I)

theorem measurable_anchorDegree (W : GraphonI) (A : Set I) :
    Measurable (anchorDegree W A) :=
  (measurable_positiveIndicator W.toAEEqFun.measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem profile_integrable (W : GraphonI) (A : Set I) (x : I) :
    Integrable (fun z => positiveIndicator W.toAEEqFun (x,z))
      ((volume : Measure I).restrict A) := by
  apply Integrable.of_bound ((measurable_positiveIndicator W.toAEEqFun.measurable).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    change ‖positiveIndicator W.toAEEqFun (x,z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (positiveIndicator_bounds W.toAEEqFun (x,z)).1]
    exact (positiveIndicator_bounds W.toAEEqFun (x,z)).2

/-- Edge endpoint profiles have total anchor degree at most the anchor mass.
At equality the profiles themselves are complementary a.e. on the anchor. -/
theorem edge_anchorDegree_le_and_complementary (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0) (A : Set I) :
    ∀ᵐ p ∂((volume : Measure I).prod volume), 0 < W.toAEEqFun p →
      anchorDegree W A p.1 + anchorDegree W A p.2 ≤ (volume : Measure I).real A ∧
      (anchorDegree W A p.1 + anchorDegree W A p.2 = (volume : Measure I).real A →
        ∀ᵐ z ∂((volume : Measure I).restrict A),
          positiveIndicator W.toAEEqFun (p.1,z) + positiveIndicator W.toAEEqFun (p.2,z) = 1) := by
  filter_upwards [edge_profiles_disjoint W ht] with p hp he
  let μ := (volume : Measure I).restrict A
  let s : I → ℝ := fun z =>
    positiveIndicator W.toAEEqFun (p.1,z) + positiveIndicator W.toAEEqFun (p.2,z)
  have hsi : Integrable s μ := (profile_integrable W A p.1).add (profile_integrable W A p.2)
  have hs : ∀ᵐ z ∂μ, s z ≤ 1 := by
    filter_upwards [ae_restrict_of_ae (hp he)] with z hz
    rcases hz with h | h
    · simpa [s, positiveIndicator, h] using (positiveIndicator_bounds W.toAEEqFun (p.2,z)).2
    · simpa [s, positiveIndicator, h] using (positiveIndicator_bounds W.toAEEqFun (p.1,z)).2
  have hd : (∫ z, s z ∂μ) = anchorDegree W A p.1 + anchorDegree W A p.2 :=
    integral_add (profile_integrable W A p.1) (profile_integrable W A p.2)
  have hμ : (∫ _ : I, (1 : ℝ) ∂μ) = (volume : Measure I).real A := by simp [μ]
  constructor
  · rw [← hd, ← hμ]
    exact integral_mono_ae hsi (integrable_const _) hs
  · intro heq
    have h₀ : (∫ z, 1 - s z ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hsi, hμ, hd, heq, sub_self]
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (hs.mono fun z hz => sub_nonneg.mpr hz) ((integrable_const (1 : ℝ)).sub hsi)).1 h₀
    filter_upwards [hz] with z hz
    exact (sub_eq_zero.mp hz).symm

/-- The exterior degree classes are measurable; high/high and high/middle
edges vanish, and middle/middle edges have complementary anchor profiles. -/
theorem exterior_profile_constraints (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (A : Set I) (hA : MeasurableSet A) (hma : (volume : Measure I).real A = 2/5) :
    let C := Aᶜ ∩ {x | 1/5 < anchorDegree W A x}
    let M := Aᶜ ∩ {x | anchorDegree W A x = 1/5}
    MeasurableSet C ∧ MeasurableSet M ∧
      W.toAEEqFun =ᵐ[((volume : Measure I).prod volume).restrict (C ×ˢ (C ∪ M))] 0 ∧
      ∀ᵐ p ∂((volume : Measure I).prod volume).restrict (M ×ˢ M),
        0 < W.toAEEqFun p → ∀ᵐ z ∂((volume : Measure I).restrict A),
          positiveIndicator W.toAEEqFun (p.1,z) + positiveIndicator W.toAEEqFun (p.2,z) = 1 := by
  let C := Aᶜ ∩ {x | 1/5 < anchorDegree W A x}
  let M := Aᶜ ∩ {x | anchorDegree W A x = 1/5}
  have hC : MeasurableSet C := hA.compl.inter (measurableSet_lt measurable_const (measurable_anchorDegree W A))
  have hM : MeasurableSet M := hA.compl.inter (measurableSet_eq_fun (measurable_anchorDegree W A) measurable_const)
  refine ⟨hC, hM, ?_, ?_⟩
  · rw [EventuallyEq, ae_restrict_iff' (hC.prod (hC.union hM))]
    filter_upwards [edge_anchorDegree_le_and_complementary W ht A, W.ae_mem_Icc] with p hp hb hmem
    by_contra hne
    have h := (hp (lt_of_le_of_ne hb.1 (Ne.symm hne))).1
    have h₁ : 1/5 < anchorDegree W A p.1 := hmem.1.2
    have h₂ : 1/5 ≤ anchorDegree W A p.2 :=
      hmem.2.elim (fun hc => (show 1/5 < anchorDegree W A p.2 from hc.2).le) (fun hm => hm.2.ge)
    linarith
  · rw [ae_restrict_iff' (hM.prod hM)]
    filter_upwards [edge_anchorDegree_le_and_complementary W ht A] with p hp hmem hedge
    have h₁ : anchorDegree W A p.1 = 1/5 := hmem.1.2
    have h₂ : anchorDegree W A p.2 = 1/5 := hmem.2.2
    exact (hp hedge).2 (by linarith)

end Erdos128StripCompactness
