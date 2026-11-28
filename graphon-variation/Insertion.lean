import Variation

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace Erdos128Variation

noncomputable section

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]

def insertionMeasure (t : ℝ) (pi : I → ℝ) : Measure (X ⊕ I) :=
  ENNReal.ofReal (1-t) • μ.map Sum.inl +
    ∑ i, ENNReal.ofReal (t*pi i) • Measure.dirac (Sum.inr i)

def insertionKernel (W : X × X → ℝ) (N : I → Set X) : (X ⊕ I) × (X ⊕ I) → ℝ
  | (Sum.inl x, Sum.inl y) => W (x,y)
  | (Sum.inl x, Sum.inr i) => (N i).indicator (1 : X → ℝ) x
  | (Sum.inr i, Sum.inl y) => (N i).indicator (1 : X → ℝ) y
  | (Sum.inr _, Sum.inr _) => 0

theorem insertion_probability (t : ℝ) (pi : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) :
    IsProbabilityMeasure (insertionMeasure μ t pi) := by
  constructor
  unfold insertionMeasure
  simp only [Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ, measure_univ,
    smul_eq_mul, mul_one, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ,
    indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg ht.1 (hp i)), ← Finset.mul_sum, hs,
    mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

theorem integral_insertion (t : ℝ) (pi : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) {f : X ⊕ I → ℝ} (hf : Profile f) :
    (∫ a, f a ∂insertionMeasure μ t pi) =
      (1-t)*(∫ x, f (Sum.inl x) ∂μ) + ∑ i, t*pi i*f (Sum.inr i) := by
  have hi (ν : Measure (X ⊕ I)) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.1.aestronglyMeasurable 1 (Eventually.of_forall fun x =>
      by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1] using (hf.2 x).2)
  let M := ENNReal.ofReal (1-t) • μ.map (Sum.inl : X → X ⊕ I)
  let A (i : I) := ENNReal.ofReal (t*pi i) • Measure.dirac (Sum.inr i : X ⊕ I)
  have hm : Integrable f M := by
    dsimp [M]
    exact (hi (μ.map (Sum.inl : X → X ⊕ I))).smul_measure ENNReal.ofReal_ne_top
  have ha (i : I) : Integrable f (A i) :=
    (hi (Measure.dirac (Sum.inr i : X ⊕ I))).smul_measure ENNReal.ofReal_ne_top
  change (∫ a, f a ∂(M + ∑ i, A i)) = _
  rw [integral_add_measure hm (integrable_finsetSum_measure.2 (fun i _ => ha i)),
    integral_finsetSum_measure (fun i _ => ha i)]
  congr 1
  · dsimp [M]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul,
      integral_map_of_stronglyMeasurable measurable_inl hf.1.stronglyMeasurable]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp [A]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg ht.1 (hp i)), smul_eq_mul,
      integral_dirac' _ _ hf.1.stronglyMeasurable]

theorem insertion_kernel_profile {W : X × X → ℝ} (hW : Profile W)
    (N : I → Set X) (hN : ∀ i, MeasurableSet (N i)) :
    Profile (insertionKernel W N) := by
  have hinc : Measurable (fun p : I × X => (N p.1).indicator (1 : X → ℝ) p.2) := by
    classical
    have hset : MeasurableSet {p : I × X | p.2 ∈ N p.1} := by
      have he : {p : I × X | p.2 ∈ N p.1} = ⋃ i : I, ({i} : Set I) ×ˢ N i := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨p.1,rfl,h⟩, fun ⟨i, hi, h⟩ => hi ▸ h⟩
      rw [he]
      exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hN i))
    convert (measurable_const (a := (1:ℝ))).indicator hset using 1
    funext p
    by_cases hp : p.2 ∈ N p.1 <;> simp [hp]
  constructor
  · -- Split a pair of sums into its four measurable branches.
    have hleft : Measurable (fun p : X × (X ⊕ I) =>
        match p.2 with
        | Sum.inl y => W (p.1,y)
        | Sum.inr i => (N i).indicator (1 : X → ℝ) p.1) := by
      let e := MeasurableEquiv.prodSumDistrib X X I
      convert (hW.1.sumElim (hinc.comp measurable_swap)).comp e.measurable using 1
      funext p
      rcases p with ⟨x,y⟩
      cases y <;> rfl
    have hright : Measurable (fun p : I × (X ⊕ I) =>
        match p.2 with
        | Sum.inl y => (N p.1).indicator (1 : X → ℝ) y
        | Sum.inr _ => 0) := by
      let e := MeasurableEquiv.prodSumDistrib I X I
      convert (hinc.sumElim (measurable_const (a := (0:ℝ)))).comp e.measurable using 1
      funext p
      rcases p with ⟨x,y⟩
      cases y <;> rfl
    let e := MeasurableEquiv.sumProdDistrib X I (X ⊕ I)
    convert (hleft.sumElim hright).comp e.measurable using 1
    funext p
    rcases p with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  · rintro ⟨x,y⟩
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hW.2 _
      | inr j => by_cases hj : x ∈ N j <;> simp [insertionKernel, hj]
    | inr i =>
      cases y with
      | inl y => by_cases hi : y ∈ N i <;> simp [insertionKernel, hi]
      | inr _ => simp [insertionKernel]

theorem insertion_kernel_symmetric {W : X × X → ℝ}
    (hW : ∀ x y, W (x,y) = W (y,x)) (N : I → Set X) :
    ∀ x y, insertionKernel W N (x,y) = insertionKernel W N (y,x) := by
  intro x y
  cases x <;> cases y <;> simp [insertionKernel, hW]

private theorem ae_insertion {P : X ⊕ I → Prop} (t : ℝ) (pi : I → ℝ)
    (hOld : ∀ᵐ x ∂μ, P (Sum.inl x)) (hNew : ∀ i, P (Sum.inr i)) :
    ∀ᵐ x ∂insertionMeasure μ t pi, P x := by
  rw [insertionMeasure, ae_add_measure_iff, ae_finsetSum_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ?_ _
    have he : MeasurableEmbedding (Sum.inl : X → X ⊕ I) :=
      ⟨Sum.inl_injective, measurable_inl, fun s hs => hs.inl_image⟩
    exact he.ae_map_iff.2 hOld
  · intro i _
    refine Measure.ae_smul_measure ?_ _
    have hm : MeasurableSet ({Sum.inr i} : Set (X ⊕ I)) := by
      simpa using (measurableSet_singleton i).inr_image (α := X)
    have hi : ∀ᵐ x ∂Measure.dirac (Sum.inr i : X ⊕ I), x = Sum.inr i :=
      (ae_dirac_iff hm).2 rfl
    filter_upwards [hi] with x hx
    exact hx.symm ▸ hNew i

theorem insertion_triangle_free (t : ℝ) (pi : I → ℝ)
    {W : X × X → ℝ} (hs : ∀ x y, W (x,y) = W (y,x)) (N : I → Set X)
    (hOld : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, W (x,y)*W (y,z)*W (z,x) = 0)
    (hIndependent : ∀ i, ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ N i → y ∈ N i → W (x,y) = 0) :
    ∀ᵐ a ∂insertionMeasure μ t pi, ∀ᵐ b ∂insertionMeasure μ t pi,
      ∀ᵐ c ∂insertionMeasure μ t pi,
        insertionKernel W N (a,b)*insertionKernel W N (b,c)*
          insertionKernel W N (c,a) = 0 := by
  have hAll : ∀ᵐ x ∂μ, ∀ i, ∀ᵐ y ∂μ, x ∈ N i → y ∈ N i → W (x,y) = 0 :=
    eventually_all.2 hIndependent
  apply ae_insertion μ t pi
  · filter_upwards [hOld, hAll] with x hx hi
    apply ae_insertion μ t pi
    · filter_upwards [hx, eventually_all.2 hi] with y hy hiy
      apply ae_insertion μ t pi
      · exact hy
      · intro i
        by_cases h₁ : x ∈ N i <;> by_cases h₂ : y ∈ N i <;>
          simp [insertionKernel, h₁, h₂, hiy i]
    · intro i
      apply ae_insertion μ t pi
      · filter_upwards [hi i] with z hz
        by_cases h₁ : x ∈ N i <;> by_cases h₂ : z ∈ N i <;>
          simp [insertionKernel, h₁, h₂, hs z x, hz]
      · intro j
        simp [insertionKernel]
  · intro i
    apply ae_insertion μ t pi
    · filter_upwards [hIndependent i] with y hy
      apply ae_insertion μ t pi
      · filter_upwards [hy] with z hz
        by_cases h₁ : y ∈ N i <;> by_cases h₂ : z ∈ N i <;>
          simp [insertionKernel, h₁, h₂, hz]
      · intro j
        simp [insertionKernel]
    · intro j
      exact Eventually.of_forall fun c => by simp [insertionKernel]


open Erdos128Strip

theorem energy_degree_eq {W : X × X → ℝ} (hW : Profile W)
    {f : X → ℝ} (hf : Profile f) :
    kernelEnergy μ W f = (∫ x, f x * degree μ W f x ∂μ) / 2 := by
  change Bilinear μ W f f / 2 = _
  rw [bilinear_degree μ hW hf hf]

theorem insertion_degree_old (t : ℝ) (pi : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) {W : X × X → ℝ} (hW : Profile W)
    (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    {f : X ⊕ I → ℝ} (hf : Profile f) (x : X) :
    degree (insertionMeasure μ t pi) (insertionKernel W N) f (Sum.inl x) =
      (1-t)*degree μ W (f ∘ Sum.inl) x +
        ∑ i, (t*pi i * f (Sum.inr i)) * (N i).indicator (1 : X → ℝ) x := by
  unfold degree
  have H : Profile (fun y => insertionKernel W N (Sum.inl x,y)*f y) :=
    (((insertion_kernel_profile hW N hN).comp (measurable_const.prodMk measurable_id)).mul hf)
  rw [integral_insertion μ t pi ht hp H]
  simp only [insertionKernel, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem insertion_degree_new (t : ℝ) (pi : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) {W : X × X → ℝ} (hW : Profile W)
    (N : I → Set X) (hN : ∀ i, MeasurableSet (N i))
    {f : X ⊕ I → ℝ} (hf : Profile f) (i : I) :
    degree (insertionMeasure μ t pi) (insertionKernel W N) f (Sum.inr i) =
      (1-t)*(∫ x in N i, f (Sum.inl x) ∂μ) := by
  unfold degree
  have H : Profile (fun y => insertionKernel W N (Sum.inr i,y)*f y) :=
    (((insertion_kernel_profile hW N hN).comp (measurable_const.prodMk measurable_id)).mul hf)
  rw [integral_insertion μ t pi ht hp H]
  simp only [insertionKernel, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  rw [← integral_indicator (hN i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ N i <;> simp [hx]

theorem insertion_energy (t : ℝ) (pi : I → ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) (hs : ∑ i, pi i = 1) {W : X × X → ℝ} (hW : Profile W)
    (N : I → Set X) (hN : ∀ i, MeasurableSet (N i)) {f : X ⊕ I → ℝ} (hf : Profile f) :
    kernelEnergy (insertionMeasure μ t pi) (insertionKernel W N) f =
      (1-t)^2 * kernelEnergy μ W (f ∘ Sum.inl) +
      t*(1-t)*∑ i, (pi i * f (Sum.inr i)) * ∫ x in N i, f (Sum.inl x) ∂μ := by
  letI := insertion_probability μ t pi ht hp hs
  have he := insertion_kernel_profile hW N hN
  let d := degree (insertionMeasure μ t pi) (insertionKernel W N) f
  let g := f ∘ Sum.inl
  have hg : Profile g := hf.comp measurable_inl
  let a (x : X) := g x * degree μ W g x
  let b (i : I) (x : X) := (t*pi i*f (Sum.inr i)) * (N i).indicator g x
  have hai : Integrable a μ := profile_integrable μ (hg.mul (degree_profile μ hW hg))
  have hbi (i : I) : Integrable (b i) μ :=
    (profile_integrable μ (profile_indicator hg (hN i))).const_mul _
  have hib : Integrable (fun x => ∑ i, b i x) μ := integrable_finsetSum _
    (fun i _ => hbi i)
  have h₁ : (∫ x, f (Sum.inl x) * d (Sum.inl x) ∂μ) =
      (1-t)*(∫ x, a x ∂μ) + ∑ i, (t*pi i*f (Sum.inr i)) * ∫ x in N i, g x ∂μ := by
    calc
      _ = ∫ x, (1-t)*a x + ∑ i, b i x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change g x * degree (insertionMeasure μ t pi) (insertionKernel W N) f (Sum.inl x) = _
          rw [insertion_degree_old μ t pi ht hp hW N hN hf, mul_add, Finset.mul_sum]
          simp only [a, g, b]
          congr 1
          · ring
          · apply Finset.sum_congr rfl
            intro i _
            by_cases hi : x ∈ N i <;> simp [hi] <;> ring
      _ = _ := by
        rw [integral_add (hai.const_mul (1-t)) hib, integral_const_mul,
          integral_finsetSum _ (fun i _ => hbi i)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        rw [integral_const_mul, integral_indicator (hN i)]
  rw [energy_degree_eq _ he hf,
    integral_insertion μ t pi ht hp (hf.mul (degree_profile _ he hf))]
  change ((1-t)*(∫ x, f (Sum.inl x) * d (Sum.inl x) ∂μ) +
    ∑ i, t*pi i * (f (Sum.inr i)*d (Sum.inr i)))/2 = _
  rw [h₁]
  simp_rw [show ∀ i, d (Sum.inr i) = _ from fun i =>
    insertion_degree_new μ t pi ht hp hW N hN hf i]
  rw [energy_degree_eq μ hW hg]
  have ht₁ : (∑ i, (t*pi i*f (Sum.inr i)) * ∫ x in N i, g x ∂μ) =
      t * ∑ i, (pi i*f (Sum.inr i)) * ∫ x in N i, g x ∂μ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht₂ : (∑ i, t*pi i*(f (Sum.inr i)*((1-t)*∫ x in N i, g x ∂μ))) =
      t*(1-t)*∑ i, (pi i*f (Sum.inr i)) * ∫ x in N i, g x ∂μ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change ((1-t)*((1-t)*(∫ x, a x ∂μ) + _) + _)/2 =
    (1-t)^2*((∫ x, a x ∂μ)/2) + _
  rw [ht₁]
  change ((1-t)*((1-t)*(∫ x, a x ∂μ) + _) + (∑ i, t*pi i*(f (Sum.inr i)*((1-t)*∫ x in N i, g x ∂μ))))/2 = _
  rw [ht₂]
  dsimp [g]
  ring

theorem insertion_mass_balance (t : ℝ) (pi : I → ℝ) (ht : t ∈ Ico (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) {f : X ⊕ I → ℝ} (hf : Profile f)
    (hhalf : (∫ x, f x ∂insertionMeasure μ t pi) = 1/2) :
    (∫ x, f (Sum.inl x) ∂μ) - 1/2 =
      t*(1/2-∑ i, pi i*f (Sum.inr i))/(1-t) := by
  rw [integral_insertion μ t pi ⟨ht.1,ht.2.le⟩ hp hf] at hhalf
  have hn : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  apply (eq_div_iff hn).2
  have hsum : (∑ i, t*pi i*f (Sum.inr i)) = t*∑ i, pi i*f (Sum.inr i) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hsum] at hhalf
  linarith only [hhalf]


/-- Every feasible old profile and vector of new occupations is realized by a half
of the enlarged probability space, including zero-capacity new types. -/
theorem insertion_realize_half (t : ℝ) (pi u : I → ℝ) (ht : t ∈ Ico (0:ℝ) 1)
    (hp : ∀ i, 0 ≤ pi i) (hu : ∀ i, u i ∈ Icc 0 (pi i))
    {f : X → ℝ} (hf : Profile f)
    (hm : (∫ x, f x ∂μ) = 1/2 + t*(1/2-∑ i, u i)/(1-t)) :
    ∃ g : X ⊕ I → ℝ, Profile g ∧ (∫ x, g x ∂insertionMeasure μ t pi) = 1/2 ∧
      (∀ x, g (Sum.inl x) = f x) ∧ (∀ i, pi i * g (Sum.inr i) = u i) := by
  let r (i : I) := u i / pi i
  have hr : ∀ i, r i ∈ Icc 0 1 := by
    intro i
    by_cases h : pi i = 0
    · simp [r, h]
    · exact ⟨div_nonneg (hu i).1 (hp i), (div_le_one (lt_of_le_of_ne (hp i) (Ne.symm h))).2 (hu i).2⟩
  have hre : ∀ i, pi i * r i = u i := by
    intro i
    by_cases h : pi i = 0
    · have hz : u i = 0 := le_antisymm (h ▸ (hu i).2) (hu i).1
      simp [h, hz]
    · dsimp [r]
      field_simp
  let g : X ⊕ I → ℝ := Sum.elim f r
  have hg : Profile g := by
    refine ⟨hf.1.sumElim (Measurable.of_discrete), ?_⟩
    intro p
    cases p with
    | inl x => exact hf.2 x
    | inr i => exact hr i
  refine ⟨g, hg, ?_, fun _ => rfl, hre⟩
  rw [integral_insertion μ t pi ⟨ht.1,ht.2.le⟩ hp hg]
  change (1-t)*(∫ x, f x ∂μ) + ∑ i, t*pi i*r i = _
  simp_rw [mul_assoc, hre, ← Finset.mul_sum, hm]
  have hn : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  field_simp
  ring

end
end Erdos128Variation
