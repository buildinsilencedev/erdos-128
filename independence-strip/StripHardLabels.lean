import StripRigidity
import clebsch.FractionalTemplateAlignment

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
open Erdos128Research.Clebsch.FractionalTemplateAlignment
open Erdos128Research.Clebsch.RepresentativeEdit (bit unorderedEdits)

private abbrev μ : Measure I := volume

private theorem finite_partition_integral {X J : Type*} [MeasurableSpace X] [Fintype J]
    (ν : Measure X) (S : J → Set X) (hm : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hc : ∀ᵐ x ∂ν, x ∈ ⋃ i, S i) {f : X → ℝ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν) = ∑ i, ∫ x in S i, f x ∂ν := by
  have h : (⋃ i, S i) =ᵐ[ν] (univ : Set X) := hc.mono fun _ hx => propext (iff_true_intro hx)
  rw [← setIntegral_univ,← setIntegral_congr_set h]
  exact integral_iUnion_fintype hm hd (fun _ => hf.integrableOn)

private theorem finite_partition_mass {X J : Type*} [MeasurableSpace X] [Fintype J]
    (ν : Measure X) [IsFiniteMeasure ν] (S : J → Set X) (hm : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hc : ∀ᵐ x ∂ν, x ∈ ⋃ i, S i) :
    (∑ i, ν.real (S i)) = ν.real univ := by
  have h : (⋃ i, S i) =ᵐ[ν] (univ : Set X) := hc.mono fun _ hx => propext (iff_true_intro hx)
  exact (measureReal_iUnion_fintype hd hm).symm.trans (measureReal_congr h)

def orderedL1 (V U : GraphonI) : ℝ :=
  ∫ p, |V.toAEEqFun p - U.toAEEqFun p| ∂(μ.prod μ)

/-- Signing by template column uses at most two cut tests per column. -/
theorem orderedL1_le_two_columns {J : Type*} [Fintype J]
    {U : GraphonI} {adj : J → J → Bool} {m : ℝ}
    (B : BalancedBlocks U adj m) (V : GraphonI) :
    orderedL1 V U ≤ 2 * (Fintype.card J : ℝ) * Graphon.cutNormDiff V U := by
  classical
  let f (p : I × I) := V.toAEEqFun p - U.toAEEqFun p
  let d := Graphon.cutNormDiff V U
  let C (j : J) := (univ : Set I) ×ˢ B.cell j
  let S (j : J) := ⋃ i, if adj i j then B.cell i else ∅
  have hmS (j : J) : MeasurableSet (S j) := MeasurableSet.iUnion fun i => by
    by_cases h : adj i j <;> simp only [h,ite_eq_left,ite_eq_right,S]
    · exact B.measurable_cell i
    · exact MeasurableSet.empty
  have hcol (j : J) : ∀ᵐ p ∂(μ.prod μ).restrict (C j),
      U.toAEEqFun p = if p.1 ∈ S j then (1:ℝ) else 0 := by
    have hg : ∀ᵐ p ∂μ.prod μ, ∀ i : J, p ∈ B.cell i ×ˢ B.cell j →
        U.toAEEqFun p = if adj i j then (1:ℝ) else 0 := by
      apply ae_all_iff.mpr
      intro i
      exact (ae_restrict_iff' ((B.measurable_cell i).prod (B.measurable_cell j))).mp (B.block_value i j)
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem (MeasurableSet.univ.prod (B.measurable_cell j)),
      ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae B.cover)]
      with p hp hm hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have h : p.1 ∈ S j ↔ adj i j = true := by
      constructor
      · intro hs
        obtain ⟨k,hk⟩ := mem_iUnion.mp hs
        by_cases hk' : adj k j = true
        · rw [if_pos hk'] at hk
          have he : k = i := by
            by_contra hne
            exact Set.disjoint_left.mp (B.disjoint_cell hne) hk hi
          exact he ▸ hk'
        · rw [if_neg hk'] at hk
          exact hk.elim
      · intro h
        exact mem_iUnion.mpr ⟨i,by rwa [if_pos h]⟩
    rw [if_congr h rfl rfl]
    exact hp i ⟨hi,hm.2⟩
  have hIntegrable : Integrable f (μ.prod μ) :=
    (SymmKernel.graphon_integrable V).sub (SymmKernel.graphon_integrable U)
  have hc : ∀ᵐ p ∂μ.prod μ, p ∈ ⋃ j, C j := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae B.cover] with p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨j,mem_univ _,hj⟩
  have hmC (j : J) : MeasurableSet (C j) := MeasurableSet.univ.prod (B.measurable_cell j)
  have hdC : Pairwise (fun i j => Disjoint (C i) (C j)) := fun _ _ hn =>
    Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (B.disjoint_cell hn) hi.2 hj.2
  have column_bound (j : J) : (∫ p in C j, |f p| ∂μ.prod μ) ≤ 2*d := by
    let L := (S j)ᶜ ×ˢ B.cell j
    let R := S j ×ˢ B.cell j
    have hmL : MeasurableSet L := (hmS j).compl.prod (B.measurable_cell j)
    have hmR : MeasurableSet R := (hmS j).prod (B.measurable_cell j)
    have he : C j = L ∪ R := by
      ext p
      simp [C,L,R]
      tauto
    have hdis : Disjoint L R := Set.disjoint_left.mpr fun _ hp hq => hp.1 hq.1
    have ha : ∀ᵐ p ∂(μ.prod μ).restrict L, |f p| = f p := by
      have hl := ae_mono (Measure.restrict_mono_set _ (prod_mono (subset_univ (S j)ᶜ) subset_rfl)) (hcol j)
      filter_upwards [hl,ae_restrict_mem hmL,ae_restrict_of_ae V.ae_nonneg] with p hp hmp hv
      have hs : p.1 ∉ S j := hmp.1
      change U.toAEEqFun p = _ at hp
      rw [if_neg hs] at hp
      exact abs_of_nonneg (by dsimp [f]; rw [hp,sub_zero]; exact hv)
    have hb : ∀ᵐ p ∂(μ.prod μ).restrict R, |f p| = -f p := by
      have hr := ae_mono (Measure.restrict_mono_set _ (prod_mono (subset_univ (S j)) subset_rfl)) (hcol j)
      filter_upwards [hr,ae_restrict_mem hmR,ae_restrict_of_ae V.ae_le_one] with p hp hmp hv
      have hs : p.1 ∈ S j := hmp.1
      change U.toAEEqFun p = _ at hp
      rw [if_pos hs] at hp
      exact abs_of_nonpos (by dsimp [f]; rw [hp]; exact sub_nonpos.mpr hv)
    have hL : |∫ p in L, f p ∂μ.prod μ| ≤ d :=
      Graphon.abs_rectIntegralDiff_le V U (hmS j).compl (B.measurable_cell j)
    have hR : |∫ p in R, f p ∂μ.prod μ| ≤ d :=
      Graphon.abs_rectIntegralDiff_le V U (hmS j) (B.measurable_cell j)
    rw [he,setIntegral_union hdis hmR hIntegrable.abs.integrableOn hIntegrable.abs.integrableOn,
      integral_congr_ae ha,integral_congr_ae hb,integral_neg]
    linarith only [(abs_le.mp hL).2,(abs_le.mp hR).1]
  unfold orderedL1
  change (∫ p, |f p| ∂μ.prod μ) ≤ _
  rw [finite_partition_integral _ C hmC hdC hc hIntegrable.abs]
  calc
    _ ≤ ∑ _ : J, 2*d := Finset.sum_le_sum fun j _ => column_bound j
    _ = _ := by simp [d,nsmul_eq_mul]; ring


/-- Vertex-cell intersections give a fractional alignment with exact columns. -/
theorem aligned_fractional_labels {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {J : Type*} [Fintype J] [Nonempty J] (H : SimpleGraph J) [DecidableRel H.Adj]
    {U : GraphonI} {m : ℝ} (B : BalancedBlocks U (fun i j => decide (H.Adj i j)) m)
    (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ)
    : ∃ p : Fin n → J → ℝ,
      (∀ v i, 0 ≤ p v i) ∧ (∀ v, ∑ i, p v i = 1) ∧
      (∀ i, labelMass p i = (n : ℝ)*m) ∧
      alignmentLoss (bit G) (bit H) p =
        (n : ℝ)^2 * orderedL1 ((Graphon.ofSimpleGraph G).pullback e he) U := by
  classical
  let N : ℝ := n
  have hn : 0 < N := Nat.cast_pos.mpr (NeZero.pos n)
  let V := (Graphon.ofSimpleGraph G).pullback e he
  let lab (x : I) := Graphon.toVertex n (e x)
  let D (v : Fin n) := cell lab v
  have hDmeas (v : Fin n) : MeasurableSet (D v) :=
    (Graphon.measurable_toVertex.comp e.measurable) (measurableSet_singleton _)
  have hDcover (x : I) : x ∈ ⋃ v, D v := mem_iUnion.mpr ⟨lab x,rfl⟩
  have hDdis : Pairwise (fun v u => Disjoint (D v) (D u)) := by
    intro v u h
    exact Set.disjoint_left.mpr fun _ hv hu => h (hv.symm.trans hu)
  have hDmass (v : Fin n) : μ.real (D v) = 1/N := by
    have hme : μ (e ⁻¹' cell (Graphon.toVertex n) v) = μ (cell (Graphon.toVertex n) v) := by
      have hh := Measure.map_apply (μ := μ) e.measurable
        (show MeasurableSet (cell (Graphon.toVertex n) v) from
          Graphon.measurable_toVertex (measurableSet_singleton _))
      rw [he.map_eq] at hh
      exact hh.symm
    change (μ (e ⁻¹' cell (Graphon.toVertex n) v)).toReal = _
    rw [hme]
    exact toVertex_cell_measure v
  let O (v : Fin n) (i : J) := B.cell i ∩ D v
  let p (v : Fin n) (i : J) := N * μ.real (O v i)
  have hp (v : Fin n) (i : J) : 0 ≤ p v i := mul_nonneg hn.le measureReal_nonneg
  have hrow (v : Fin n) : ∑ i, p v i = 1 := by
    have hcover : ∀ᵐ x ∂μ.restrict (D v), x ∈ ⋃ i, B.cell i := ae_restrict_of_ae B.cover
    have hmass := finite_partition_mass (μ.restrict (D v)) B.cell B.measurable_cell
      B.disjoint_cell hcover
    simp only [measureReal_restrict_apply (B.measurable_cell _),measureReal_restrict_apply_univ] at hmass
    change (∑ i, μ.real (O v i)) = μ.real (D v) at hmass
    simp only [p,← Finset.mul_sum,hmass,hDmass,mul_one_div,div_self hn.ne']
  have hcols (i : J) : labelMass p i = N*m := by
    have hcover : ∀ᵐ x ∂μ.restrict (B.cell i), x ∈ ⋃ v, D v := Eventually.of_forall hDcover
    have hmass := finite_partition_mass (μ.restrict (B.cell i)) D hDmeas hDdis hcover
    simp_rw [measureReal_restrict_apply (hDmeas _),inter_comm (D _) (B.cell i)] at hmass
    simp only [measureReal_restrict_apply_univ,B.cell_mass] at hmass
    change (∑ v, μ.real (O v i)) = m at hmass
    unfold labelMass
    simp only [p,← Finset.mul_sum,hmass]
  have hstep : ∀ᵐ z ∂μ.prod μ, V.toAEEqFun z = bit G (lab z.1) (lab z.2) := by
    filter_upwards [Graphon.pullback_ae (Graphon.ofSimpleGraph G) e he,
      (he.prod he).quasiMeasurePreserving.ae (finite_step_rep G)] with z hz hrep
    change V.toAEEqFun z = _ at hz
    change (Graphon.ofSimpleGraph G).toAEEqFun (e z.1,e z.2) =
      stepKernel (Graphon.toVertex n) G (e z.1,e z.2) at hrep
    rw [hz,hrep]
    by_cases h : G.Adj (lab z.1) (lab z.2) <;> simp [stepKernel,bit,lab,h]
  let R (a : (Fin n × J) × (Fin n × J)) := O a.1.1 a.1.2 ×ˢ O a.2.1 a.2.2
  have hmO (v : Fin n) (i : J) : MeasurableSet (O v i) := (B.measurable_cell i).inter (hDmeas v)
  have hdO : Pairwise (fun a b : Fin n × J => Disjoint (O a.1 a.2) (O b.1 b.2)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply hab
    apply Prod.ext
    · by_contra h
      exact Set.disjoint_left.mp (hDdis h) ha.2 hb.2
    · by_contra h
      exact Set.disjoint_left.mp (B.disjoint_cell h) ha.1 hb.1
  have hmR (a : (Fin n × J) × (Fin n × J)) : MeasurableSet (R a) :=
    (hmO a.1.1 a.1.2).prod (hmO a.2.1 a.2.2)
  have hdR : Pairwise (fun a b => Disjoint (R a) (R b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply hab
    apply Prod.ext
    · by_contra h
      exact Set.disjoint_left.mp (hdO h) ha.1 hb.1
    · by_contra h
      exact Set.disjoint_left.mp (hdO h) ha.2 hb.2
  have hc : ∀ᵐ x ∂μ.prod μ, x ∈ ⋃ a, R a := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae B.cover,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae B.cover] with x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨((lab x.1,i),(lab x.2,j)),⟨hi,rfl⟩,⟨hj,rfl⟩⟩
  let err (a : (Fin n × J) × (Fin n × J)) :=
     |bit G a.1.1 a.2.1 - bit H a.1.2 a.2.2|
  have hsR (a : (Fin n × J) × (Fin n × J)) :
      (∫ z in R a, |V.toAEEqFun z - U.toAEEqFun z| ∂μ.prod μ) =
        μ.real (O a.1.1 a.1.2) * μ.real (O a.2.1 a.2.2) * err a := by
    have htarget : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (R a)] fun _ => bit H a.1.2 a.2.2 := by
      have hsub : R a ⊆ B.cell a.1.2 ×ˢ B.cell a.2.2 :=
        prod_mono inter_subset_left inter_subset_left
      have h := ae_mono (Measure.restrict_mono_set (μ.prod μ) hsub)
        (B.block_value a.1.2 a.2.2)
      filter_upwards [h] with z hz
      change U.toAEEqFun z = _
      by_cases hadj : H.Adj a.1.2 a.2.2 <;> simpa [bit,hadj] using hz
    have heq : ∀ᵐ z ∂(μ.prod μ).restrict (R a),
        |V.toAEEqFun z - U.toAEEqFun z| = err a := by
      filter_upwards [ae_restrict_of_ae hstep,htarget,ae_restrict_mem (hmR a)] with z hz ht hm
      have hx : lab z.1 = a.1.1 := hm.1.2
      have hy : lab z.2 = a.2.1 := hm.2.2
      rw [hz,ht,hx,hy]
    rw [integral_congr_ae heq]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    have h : (μ.prod μ).real (R a) = μ.real (O a.1.1 a.1.2) * μ.real (O a.2.1 a.2.2) := by
      rw [measureReal_def]
      change ((μ.prod μ) (O a.1.1 a.1.2 ×ˢ O a.2.1 a.2.2)).toReal = _
      rw [Measure.prod_prod,ENNReal.toReal_mul]
      rfl
    rw [h]
  have hMix : alignmentLoss (bit G) (bit H) p = N^2 * orderedL1 V U := by
    unfold orderedL1
    have hI : (∫ z : I × I, |V.toAEEqFun z - U.toAEEqFun z| ∂μ.prod μ) =
        ∑ a, ∫ z in R a, |V.toAEEqFun z - U.toAEEqFun z| ∂μ.prod μ :=
      finite_partition_integral _ R hmR hdR hc
        (show Integrable (fun z => |V.toAEEqFun z - U.toAEEqFun z|) (μ.prod μ) from
          ((SymmKernel.graphon_integrable V).sub (SymmKernel.graphon_integrable U)).abs)
    rw [hI]
    simp_rw [hsR]
    unfold alignmentLoss rowLoss
    simp only [Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [p,err]
    ring
  exact ⟨p,hp,hrow,hcols,hMix⟩

/-- From aligned cut distance to discrete labels. The hypotheses express
separation of distinct template rows in the balanced template measure. -/
theorem aligned_hard_labels {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {J : Type*} [Fintype J] [Nonempty J] (H : SimpleGraph J) [DecidableRel H.Adj]
    {U : GraphonI} {m : ℝ} (B : BalancedBlocks U (fun i j => decide (H.Adj i j)) m)
    (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ)
    (hsep : ∀ i j, i ≠ j →
      (2/5 : ℝ) ≤ m * ∑ k, |bit H i k - bit H j k|) :
    let V := (Graphon.ofSimpleGraph G).pullback e he
    let d := Graphon.cutNormDiff V U
    ∃ lab : Fin n → J,
      (∑ i, |hardMass lab i - (n : ℝ)*m|) ≤ 20 * (Fintype.card J : ℝ) * n * d ∧
      (unorderedEdits G (H.comap lab) : ℝ) ≤ 6 * (Fintype.card J : ℝ) * (n : ℝ)^2 * d := by
  let N : ℝ := n
  let V := (Graphon.ofSimpleGraph G).pullback e he
  have hn : 0 < N := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨p,hp,hrow,hcols,hMix⟩ := aligned_fractional_labels G H B e he
  have hsep' (i j : J) (hij : i ≠ j) :
      (2/5 : ℝ)*N ≤ templateDistance (bit H) p i j := by
    unfold templateDistance
    simp_rw [hcols,← Finset.mul_sum]
    have hb := mul_le_mul_of_nonneg_right (hsep i j hij) hn.le
    nlinarith only [hb]
  obtain ⟨label,hdev,hedit⟩ := exists_graph_alignment G H p hp hrow ((2/5)*N)
    (mul_pos (by norm_num) hn) hsep'
  refine ⟨label,?_,?_⟩
  · have h := orderedL1_le_two_columns B V
    simp only [hcols,hMix] at hdev
    have he' : 4 * (N^2 * orderedL1 V U) / ((2/5) * N) = 10*N*orderedL1 V U := by
      field_simp
      <;> ring
    rw [he'] at hdev
    change _ ≤ 20 * (Fintype.card J : ℝ) * N * Graphon.cutNormDiff V U
    nlinarith only [hdev,mul_le_mul_of_nonneg_left h (show 0 ≤ 10*N by positivity)]
  · have h := orderedL1_le_two_columns B V
    simp only [Fintype.card_fin,hMix] at hedit
    have he' : N^2 * orderedL1 V U / 2 + N * (N^2 * orderedL1 V U) / ((2/5) * N) =
        3*N^2*orderedL1 V U := by
      field_simp
      <;> ring
    change _ ≤ N^2 * orderedL1 V U / 2 + N * (N^2 * orderedL1 V U) / ((2/5) * N) at hedit
    rw [he'] at hedit
    change _ ≤ 6 * (Fintype.card J : ℝ) * N^2 * Graphon.cutNormDiff V U
    nlinarith only [hedit,mul_le_mul_of_nonneg_left h (show 0 ≤ 3*N^2 by positivity)]

end Erdos128StripCompactness
