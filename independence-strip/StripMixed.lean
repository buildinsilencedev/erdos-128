import StripQuotient
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open MeasureTheory Filter Set
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip
private abbrev μ : Measure I := volume
def scaledMass (S : Set I) : ℝ := 10 * μ.real S

theorem mass_nonneg (S : Set I) : 0 ≤ scaledMass S :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem mass_mono {S T : Set I} (h : S ⊆ T) : scaledMass S ≤ scaledMass T :=
  mul_le_mul_of_nonneg_left (measureReal_mono h) (by norm_num)

theorem mass_sdiff {S T : Set I} (h : T ⊆ S) (hT : MeasurableSet T) :
    scaledMass (S \ T) = scaledMass S - scaledMass T := by
  unfold scaledMass
  rw [measureReal_sdiff h hT]
  ring

theorem mass_union {S T : Set I} (hST : Disjoint S T) (hT : MeasurableSet T) :
    scaledMass (S ∪ T) = scaledMass S + scaledMass T := by
  unfold scaledMass
  rw [measureReal_union hST hT]
  ring

theorem mass_inter_add_sdiff (S : Set I) {T : Set I} (hT : MeasurableSet T) :
    scaledMass (S ∩ T) + scaledMass (S \ T) = scaledMass S := by
  unfold scaledMass
  rw [← mul_add, measureReal_inter_add_sdiff hT]

theorem carve_scaled {T : Set I} (hT : MeasurableSet T) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ scaledMass T) :
    ∃ F ⊆ T, MeasurableSet F ∧ scaledMass F = a := by
  obtain ⟨F,hFsub,hF,hFmass⟩ := carve hT (div_nonneg ha (by norm_num : (0:ℝ) ≤ 10))
    (show a/10 ≤ μ.real T by unfold scaledMass at ha'; linarith only [ha'])
  exact ⟨F,hFsub,hF,by unfold scaledMass; linarith only [hFmass]⟩

def zeros (f : BinaryAnchorRow) (A : Set I) : Set I := A ∩ {x | f.val x = 0}

theorem measurable_zeros (f : BinaryAnchorRow) {A : Set I} (hA : MeasurableSet A) :
    MeasurableSet (zeros f A) :=
  hA.inter (measurableSet_eq_fun f.measurable_val measurable_const)

theorem zeros_complement (f : BinaryAnchorRow) (A : Set I) :
    zeros f.complement A = A \ zeros f A := by
  ext x
  rcases f.binary_val x with hx | hx <;>
    simp [zeros,BinaryAnchorRow.complement,hx]

theorem row_integral_eq_mass (f : BinaryAnchorRow) {A B : Set I}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    (∫ z in B, f.val z ∂μ) = μ.real (B \ zeros f A) := by
  have hC := hB.diff (measurable_zeros f hA)
  have hind : (∫ x, (B \ zeros f A).indicator (fun _ => (1:ℝ)) x ∂μ) =
      μ.real (B \ zeros f A) := by
    simpa using integral_indicator_const (μ := μ) (1:ℝ) hC
  rw [← integral_indicator hB,← hind]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ B
    · have h := hBA hx
      rcases f.binary_val x with hf | hf <;> simp [zeros, hx, h, hf]
    · simp [hx]

theorem zeros_mass (f : BinaryAnchorRow) {A : Set I} (hA : MeasurableSet A)
    (hAm : μ.real A = 2/5) (hf : (∫ z in A, f.val z ∂μ) = 1/5) :
    scaledMass (zeros f A) = 2 := by
  have h := row_integral_eq_mass f hA hA subset_rfl
  rw [measureReal_sdiff (show zeros f A ⊆ A from inter_subset_left) (measurable_zeros f hA),
    hAm,hf] at h
  unfold scaledMass
  linarith only [h]

theorem row_cut_mass (f : BinaryAnchorRow) {A : Set I} (hA : MeasurableSet A)
    (hAm : μ.real A = 2/5) (hf : (∫ z in A, f.val z ∂μ) = 1/5) (b : Bool) :
    scaledMass (zeros (if b then f else f.complement) A) = 2 := by
  cases b
  · change scaledMass (zeros f.complement A) = 2
    rw [zeros_complement,mass_sdiff (show zeros f A ⊆ A from inter_subset_left)
      (measurable_zeros f hA),zeros_mass f hA hAm hf]
    unfold scaledMass
    rw [hAm]
    norm_num
  · exact zeros_mass f hA hAm hf

private theorem diagonal_mass {A X Y : Set I}
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (ha : scaledMass A = 4) (hx : scaledMass X = 2) (hy : scaledMass Y = 2) :
    scaledMass ((A \ X) ∩ (A \ Y)) = scaledMass (X ∩ Y) := by
  have hu := measureReal_union_add_inter (μ := μ) (s := X) hY
  have hc : (A \ X) ∩ (A \ Y) = A \ (X ∪ Y) := by ext x; simp; tauto
  rw [hc,mass_sdiff (union_subset hXA hYA) (hX.union hY),ha]
  unfold scaledMass at hx hy ⊢
  linarith only [hu,hx,hy]

/-- Capacity clipping in the half of the anchor where the more expensive
row is one. The other half is used in full. -/
private theorem pack_anchor {A X Y : Set I}
    (hA : MeasurableSet A) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (ha : scaledMass A = 4) (hx : scaledMass X = 2) (hy : scaledMass Y = 2)
    {l H : ℝ} (hl : 0 ≤ l) (hHL : l ≤ H)
    (hS : 2 < l+H) (hk : 1 ≤ scaledMass (X∩Y))
    (hind : (l+H) + scaledMass (X∩Y) ≤ 4) :
    ∃ B ⊆ A, MeasurableSet B ∧ scaledMass B = 5-(l+H) ∧
      l * scaledMass (B\X) + H * scaledMass (B\Y) < 2 := by
  let S := l+H
  let k := scaledMass (X∩Y)
  let d := 3-S
  let t := min d (2-k)
  let u := d-t
  have h₀ : 0 ≤ d := by dsimp [d,S,k] at *; linarith only [hind,hk]
  have hcap : 0 ≤ 2-k := by
    have hh := mass_mono (show X∩Y ⊆ X from inter_subset_left)
    rw [hx] at hh
    linarith only [hh]
  have ht : 0 ≤ t := le_min h₀ hcap
  have hu : 0 ≤ u := sub_nonneg.mpr (min_le_left _ _)
  have hu' : u ≤ k := by
    dsimp [u,t]
    by_cases h : d ≤ 2-k
    · rw [min_eq_left h,sub_self]
      linarith only [hk]
    · rw [min_eq_right (le_of_not_ge h)]
      dsimp [d,S]
      linarith only [hS]
  have hXY : scaledMass (X\Y) = 2-k := by
    have h := mass_inter_add_sdiff X hY
    rw [hx] at h
    change k + _ = _ at h
    linarith only [h]
  have hZ : scaledMass ((A\X)∩(A\Y)) = k :=
    diagonal_mass hX hY hXA hYA ha hx hy
  obtain ⟨D,hDsub,hD,hmD⟩ := carve_scaled (hX.diff hY) ht (hXY ▸ min_le_right d (2-k))
  obtain ⟨F,hFsub,hF,hmF⟩ := carve_scaled ((hA.diff hX).inter (hA.diff hY)) hu (hZ ▸ hu')
  let B := (Y ∪ D) ∪ F
  have hdYD : Disjoint Y D := Set.disjoint_left.mpr fun _ hy hd => (hDsub hd).2 hy
  have hdF : Disjoint (Y∪D) F := Set.disjoint_left.mpr fun _ h hF =>
    h.elim (fun hy => (hFsub hF).2.2 hy) (fun hd => (hFsub hF).1.2 (hDsub hd).1)
  have hB : MeasurableSet B := (hY.union hD).union hF
  have hBsub : B ⊆ A := union_subset (union_subset hYA (hDsub.trans (sdiff_subset.trans hXA)))
    (fun _ h => (hFsub h).1.1)
  have hbx : B\X = (Y\X) ∪ F := by
    ext x
    constructor
    · rintro ⟨(hy | hd) | hf,hn⟩
      · exact Or.inl ⟨hy,hn⟩
      · exact (hn (hDsub hd).1).elim
      · exact Or.inr hf
    · rintro (⟨hy,hn⟩ | hf)
      · exact ⟨Or.inl (Or.inl hy),hn⟩
      · exact ⟨Or.inr hf,(hFsub hf).1.2⟩
  have hby : B\Y = D ∪ F := by
    ext x
    constructor
    · rintro ⟨(hy | hd) | hf,hn⟩
      · exact (hn hy).elim
      · exact Or.inl hd
      · exact Or.inr hf
    · rintro (hd | hf)
      · exact ⟨Or.inl (Or.inr hd),(hDsub hd).2⟩
      · exact ⟨Or.inr hf,(hFsub hf).2.2⟩
  have hyx : scaledMass (Y\X) = 2-k := by
    have h := mass_inter_add_sdiff Y hX
    rw [hy,inter_comm Y X] at h
    change k + _ = _ at h
    linarith only [h]
  refine ⟨B,hBsub,hB,?_,?_⟩
  · change scaledMass ((Y ∪ D) ∪ F) = _
    rw [mass_union hdF hF,mass_union hdYD hD,hy,hmD,hmF]
    dsimp [u,d,S]
    ring
  rw [hbx,hby,mass_union
    (Set.disjoint_left.mpr fun _ hx hf => (hFsub hf).2.2 hx.1) hF,
    mass_union (Set.disjoint_left.mpr fun _ hd hf => (hFsub hf).1.2 (hDsub hd).1) hF,
    hyx,hmD,hmF]
  have hSS : 0 < (S-2)^2 := sq_pos_of_pos (by dsimp [S]; linarith only [hS])
  by_cases h : d ≤ 2-k
  · have hh : u = 0 := by dsimp [u,t]; rw [min_eq_left h,sub_self]
    rw [hh,add_zero,add_zero]
    have hh' : t = 3-S := min_eq_left h
    rw [hh']
    have hlk := mul_nonneg hl (show 0 ≤ k-1 by linarith only [hk])
    have hv := mul_nonneg (show 0 ≤ H-S/2 by dsimp [S]; linarith only [hHL])
      (show 0 ≤ S-2 by dsimp [S]; linarith only [hS])
    dsimp [S] at *
    nlinarith only [hlk,hv,hSS]
  · have hte : t = 2-k := min_eq_right (le_of_not_ge h)
    have hue : u = d-(2-k) := by dsimp [u]; rw [hte]
    rw [hte,hue]
    have he : l*(2-k+(d-(2-k))) + H*(2-k+(d-(2-k))) = S*(3-S) := by dsimp [S,d]; ring
    rw [he]
    have hp := mul_pos (show 0 < S-1 by dsimp [S]; linarith only [hS])
      (show 0 < S-2 by dsimp [S]; linarith only [hS])
    nlinarith only [hp]


def orientedRow (f : BinaryAnchorRow) (b : Bool) : BinaryAnchorRow :=
  if b then f else f.complement

theorem opposite_zero_sets (f : BinaryAnchorRow) (A : Set I) (b : Bool) :
    zeros (orientedRow f (!b)) A = A \ zeros (orientedRow f b) A := by
  cases b
  · change zeros f A = A \ zeros f.complement A
    rw [zeros_complement]
    ext x
    simp [zeros]
  · exact zeros_complement f A

namespace QuotientPairing

variable {W : GraphonI} {A : Set I}

private theorem pick_orientations (P : QuotientPairing W A) {i j : P.Index}
    (hs : 2 < P.meanMass i + P.meanMass j)
    (f g : BinaryAnchorRow)
    (hf : (∫ z in A, f.val z ∂μ) = 1/5) (hg : (∫ z in A, g.val z ∂μ) = 1/5) :
    ∃ b c : Bool, 1 ≤ scaledMass (zeros (orientedRow f b) A ∩ zeros (orientedRow g c) A) ∧
      2 < scaledMass (P.side (i,b)) + scaledMass (P.side (j,c)) := by
  let X (b : Bool) := zeros (orientedRow f b) A
  let Y (c : Bool) := zeros (orientedRow g c) A
  let k (b c : Bool) := scaledMass (X b ∩ Y c)
  let s (b c : Bool) := scaledMass (P.side (i,b)) + scaledMass (P.side (j,c))
  have hXA (b : Bool) : X b ⊆ A := inter_subset_left
  have hYA (c : Bool) : Y c ⊆ A := inter_subset_left
  have hY (c : Bool) := measurable_zeros (orientedRow g c) P.measurable
  have hmX (b : Bool) : scaledMass (X b) = 2 := row_cut_mass f P.measurable P.mass hf b
  have hmY (c : Bool) : scaledMass (Y c) = 2 := row_cut_mass g P.measurable P.mass hg c
  have ha : scaledMass A = 4 := by unfold scaledMass; rw [P.mass]; norm_num
  have hflip (b c : Bool) : k (!b) (!c) = k b c := by
    dsimp only [k,X,Y]
    rw [opposite_zero_sets,opposite_zero_sets]
    exact diagonal_mass (measurable_zeros (orientedRow f b) P.measurable) (hY c) (hXA b) (hYA c) ha (hmX b) (hmY c)
  have hk : k true true + k true false = 2 := by
    have he : X true \ Y true = X true ∩ Y false := by
      rw [show Y false = A \ Y true from opposite_zero_sets g A true]
      ext x
      exact ⟨fun h => ⟨h.1,hXA _ h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
    have h := mass_inter_add_sdiff (X true) (hY true)
    rw [he,hmX true] at h
    exact h
  have hsum (b c : Bool) : s b c + s (!b) (!c) = 2*(P.meanMass i + P.meanMass j) := by
    cases b <;> cases c <;>
      simp only [s, Bool.not_false, Bool.not_true, meanMass, largeMass, smallMass, scaledMass] <;> ring
  obtain ⟨c,hc⟩ : ∃ c : Bool, 1 ≤ k true c := by
    by_cases h : 1 ≤ k true true
    · exact ⟨true,h⟩
    · exact ⟨false,by linarith only [hk,lt_of_not_ge h]⟩
  by_cases h : s (!true) (!c) ≤ s true c
  · exact ⟨true,c,hc,by linarith only [h,hs,hsum true c]⟩
  · refine ⟨!true,!c,?_,by linarith only [lt_of_not_ge h,hs,hsum true c]⟩
    change 1 ≤ k (!true) (!c)
    rwa [hflip]

private theorem two_sides_energy (P : QuotientPairing W A)
    {i j : P.Index} (hij : i ≠ j) (b c : Bool)
    {f g : BinaryAnchorRow}
    (hf : (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (P.side (i,b) ×ˢ A)] (fun p : I × I => f.val p.2))
    (hg : (exteriorCompletion W A P.measurable).toAEEqFun =ᵐ[
      (μ.prod μ).restrict (P.side (j,c) ×ˢ A)] (fun p : I × I => g.val p.2))
    {B : Set I} (hB : MeasurableSet B) (hBA : B ⊆ A) :
    100 * qSet (exteriorCompletion W A P.measurable) (B ∪ (P.side (i,b) ∪ P.side (j,c))) =
      scaledMass (P.side (i,b)) * scaledMass (B \ zeros f A) +
      scaledMass (P.side (j,c)) * scaledMass (B \ zeros g A) := by
  let U := exteriorCompletion W A P.measurable
  let L := P.side (i,b)
  let H := P.side (j,c)
  let D := L ∪ H
  have hL : MeasurableSet L := P.measurable_side (i,b)
  have hH : MeasurableSet H := P.measurable_side (j,c)
  have hd : Disjoint L H := P.side_disjoint (fun h => hij (congrArg Prod.fst h))
  have hD : MeasurableSet D := hL.union hH
  have hDsub : D ⊆ Aᶜ := union_subset
    ((P.side_subset_exterior (i,b)).trans sdiff_subset)
    ((P.side_subset_exterior (j,c)).trans sdiff_subset)
  have hBD : Disjoint B D := Set.disjoint_left.mpr fun _ hx hy => hDsub hy (hBA hx)
  have h₀ := sq_cost_union U hB hD hBD
  change qSet U (B∪D) = qSet U B + cut U D B + qSet U D at h₀
  have h₁ : qSet U B = 0 := (graphon_indicator_energy_zero_iff U B hB).mpr
    (ae_mono (Measure.restrict_mono_set _ (prod_mono hBA hBA))
      (exteriorCompletion_anchor_independent W A P.measurable))
  have hprod (k : P.Index) :
      μ.real (P.side (k,true) ∩ D) * μ.real (P.side (k,false) ∩ D) = 0 := by
    have hEmpty (a : Bool) (hi : (k,a) ≠ (i,b)) (hj : (k,a) ≠ (j,c)) :
        P.side (k,a) ∩ D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hl | hh⟩
      · exact Set.disjoint_left.mp (P.side_disjoint hi) hx hl
      · exact Set.disjoint_left.mp (P.side_disjoint hj) hx hh
    by_cases hki : k = i
    · subst k
      have he := hEmpty (!b) (fun h => by cases b <;> simp_all) (fun h => hij (congrArg Prod.fst h))
      cases b <;> simp only [Bool.not_true,Bool.not_false] at he <;> rw [he,measureReal_empty] <;> ring
    · by_cases hkj : k = j
      · subst k
        have he := hEmpty (!c) (fun h => hki (congrArg Prod.fst h)) (fun h => by cases c <;> simp_all)
        cases c <;> simp only [Bool.not_true,Bool.not_false] at he <;> rw [he,measureReal_empty] <;> ring
      · rw [hEmpty true (fun h => hki (congrArg Prod.fst h)) (fun h => hkj (congrArg Prod.fst h)),
          measureReal_empty,zero_mul]
  have h₂ : qSet U D = 0 := by
    rw [P.exterior_energy D hD hDsub]
    simp only [hprod,tsum_zero]
  have hcut (S : Set I) (f : BinaryAnchorRow)
      (hr : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ A)] (fun p : I × I => f.val p.2)) :
      cut U S B = μ.real S * μ.real (B \ zeros f A) := by
    unfold cut
    have he : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ B)] (fun p : I × I => f.val p.2) :=
      ae_mono (Measure.restrict_mono_set _ (prod_mono subset_rfl hBA)) hr
    rw [integral_congr_ae he, ← Measure.prod_restrict, integral_fun_snd]
    simp [smul_eq_mul,row_integral_eq_mass f P.measurable hB hBA]
  have hsplit : cut U D B = cut U L B + cut U H B := by
    unfold cut
    change (∫ p in (L∪H) ×ˢ B, U.toAEEqFun p ∂μ.prod μ) = _
    rw [union_prod]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp hd hp.1 hq.1)
      (hH.prod hB) (rect_int U L B) (rect_int U H B)
  change 100 * qSet U (B∪D) = _
  rw [h₀,h₁,h₂,zero_add,add_zero,hsplit,hcut L f hf,hcut H g hg]
  unfold scaledMass
  change (100:ℝ) * (μ.real L * μ.real (B \ zeros f A) + μ.real H * μ.real (B \ zeros g A)) =
    (10 * μ.real L) * (10 * μ.real (B \ zeros f A)) +
    (10 * μ.real H) * (10 * μ.real (B \ zeros g A))
  ring


private theorem two_sides_mass (P : QuotientPairing W A) {i j : P.Index}
    (hij : i ≠ j) (b c : Bool) {B : Set I} (hBA : B ⊆ A) :
    scaledMass (B ∪ (P.side (i,b) ∪ P.side (j,c))) =
      scaledMass B + (scaledMass (P.side (i,b)) + scaledMass (P.side (j,c))) := by
  have hd := P.side_disjoint (i := (i,b)) (j := (j,c)) (fun h => hij (congrArg Prod.fst h))
  have hBd : Disjoint B (P.side (i,b) ∪ P.side (j,c)) := Set.disjoint_left.mpr fun x hx hy =>
    hy.elim (fun hi => (P.side_subset_exterior (i,b) hi).1 (hBA hx))
      (fun hj => (P.side_subset_exterior (j,c) hj).1 (hBA hx))
  rw [mass_union hBd ((P.measurable_side (i,b)).union (P.measurable_side (j,c))),
    mass_union hd (P.measurable_side (j,c))]

/-- A mixed half using only two exterior sides and the anchor. The theorem
does not impose any constraints on the number of unselected pairs. -/
theorem two_pair_sparse_half (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    {i j : P.Index} (hij : i ≠ j) (hs : 2 < P.meanMass i + P.meanMass j) :
    ∃ E : Set I, MeasurableSet E ∧ μ.real E = 1/2 ∧
      qSet (exteriorCompletion W A P.measurable) E < 1/50 := by
  let U := exteriorCompletion W A P.measurable
  obtain ⟨f,hfm,hft,hff⟩ := P.side_anchor_profile (i,true) hb
  obtain ⟨g,hgm,hgt,hgf⟩ := P.side_anchor_profile (j,true) hb
  obtain ⟨b,c,hk,hS⟩ := P.pick_orientations hs f g hfm hgm
  let X := zeros (orientedRow f b) A
  let Y := zeros (orientedRow g c) A
  let l := scaledMass (P.side (i,b))
  let H := scaledMass (P.side (j,c))
  have hf : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (P.side (i,b) ×ˢ A)]
      (fun p : I × I => (orientedRow f b).val p.2) := by cases b <;> assumption
  have hg : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (P.side (j,c) ×ˢ A)]
      (fun p : I × I => (orientedRow g c).val p.2) := by cases c <;> assumption
  have hX := measurable_zeros (orientedRow f b) P.measurable
  have hY := measurable_zeros (orientedRow g c) P.measurable
  have hXA : X ⊆ A := inter_subset_left
  have hYA : Y ⊆ A := inter_subset_left
  have hXm : scaledMass X = 2 := row_cut_mass f P.measurable P.mass hfm b
  have hYm : scaledMass Y = 2 := row_cut_mass g P.measurable P.mass hgm c
  have hA : scaledMass A = 4 := by unfold scaledMass; rw [P.mass]; norm_num
  let D := P.side (i,b) ∪ P.side (j,c)
  have hD : MeasurableSet D := (P.measurable_side (i,b)).union (P.measurable_side (j,c))
  have hind : l+H+scaledMass (X∩Y) ≤ 4 := by
    have hcost := P.two_sides_energy hij b c hf hg (hX.inter hY) (inter_subset_left.trans hXA)
    change 100 * qSet U ((X∩Y)∪D) =
      l * scaledMass ((X∩Y)\X) + H * scaledMass ((X∩Y)\Y) at hcost
    rw [sdiff_eq_empty.mpr inter_subset_left,sdiff_eq_empty.mpr inter_subset_right] at hcost
    have hz : scaledMass (∅ : Set I) = 0 := by simp [scaledMass]
    rw [hz,mul_zero,mul_zero,zero_add] at hcost
    have hh := independent_mass_le U ((X∩Y)∪D) ((hX.inter hY).union hD)
      (by linarith only [hcost])
    have hm := P.two_sides_mass hij b c (B := X∩Y) (inter_subset_left.trans hXA)
    change scaledMass ((X∩Y)∪D) = scaledMass (X∩Y)+(l+H) at hm
    change μ.real ((X∩Y)∪D) ≤ independenceRatio U at hh
    rw [hα] at hh
    unfold scaledMass at hm ⊢
    linarith only [hh,hm]
  have hfit : ∃ B ⊆ A, MeasurableSet B ∧ scaledMass B = 5-(l+H) ∧
      l * scaledMass (B\X) + H * scaledMass (B\Y) < 2 := by
    by_cases hle : l ≤ H
    · exact pack_anchor P.measurable hX hY hXA hYA hA hXm hYm (mass_nonneg _) hle hS hk hind
    · have he : ∃ B ⊆ A, MeasurableSet B ∧ scaledMass B = 5-(H+l) ∧
          H * scaledMass (B\Y) + l * scaledMass (B\X) < 2 :=
        pack_anchor P.measurable hY hX hYA hXA hA hYm hXm (mass_nonneg _)
          (le_of_not_ge hle) (by linarith only [hS]) (by rwa [inter_comm])
          (by rw [add_comm H l,inter_comm Y X]; exact hind)
      obtain ⟨B,hBA,hB,hm,hcost⟩ := he
      exact ⟨B,hBA,hB,by rwa [add_comm l H],by rwa [add_comm]⟩
  obtain ⟨B,hBA,hB,hBm,hBc⟩ := hfit
  refine ⟨B∪D,hB.union hD,?_,?_⟩
  · have hm := P.two_sides_mass hij b c hBA
    change scaledMass (B∪D) = scaledMass B+(l+H) at hm
    rw [hBm] at hm
    unfold scaledMass at hm
    linarith only [hm]
  · have hq := P.two_sides_energy hij b c hf hg hB hBA
    change 100 * qSet U (B∪D) =
      l * scaledMass (B\X) + H * scaledMass (B\Y) at hq
    linarith only [hBc,hq]

/-- At energy equality the two-pair alternative is impossible. -/
theorem pair_mean_sum_le_two (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50)
    {i j : P.Index} (hij : i ≠ j) : P.meanMass i + P.meanMass j ≤ 2 := by
  by_contra! hh
  obtain ⟨E,hE,hm,hcost⟩ := P.two_pair_sparse_half hb hα hij hh
  have hf : kernelHalf μ (E.indicator (fun _ => (1:ℝ))) := by
    refine ⟨measurable_const.indicator hE,?_,?_⟩
    · intro x
      by_cases hx : x ∈ E <;> simp [hx]
    · rw [integral_indicator_const _ hE]
      simp [hm]
  have h := halfInf_le_energy (exteriorCompletion W A P.measurable) hf
  rw [hβ] at h
  exact (not_lt_of_ge h) hcost

theorem remaining_mass_cases (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    (∃ i : P.Index, (∀ j : P.Index, j = i) ∧
      P.largeMass i = 2 ∧ P.smallMass i = 2 ∧ P.freeMass = 2) ∨
    (P.freeMass = 0 ∧ Nat.card P.Index = 3 ∧
      ∀ i, P.largeMass i = 1 ∧ P.smallMass i = 1) := by
  rcases P.mass_alternatives hb hα hβ with h | ⟨i,j,hij,hij'⟩ | h
  · exact Or.inl h
  · exact ((P.pair_mean_sum_le_two hb hα hβ hij.symm).not_gt hij').elim
  · exact Or.inr h


theorem ae_block_swap (U : GraphonI) {S T : Set I} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {r : ℝ}
    (h : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ T)] fun _ => r) :
    U.toAEEqFun =ᵐ[(μ.prod μ).restrict (T ×ˢ S)] fun _ => r := by
  rw [EventuallyEq, ae_restrict_iff' (hS.prod hT)] at h
  rw [EventuallyEq, ae_restrict_iff' (hT.prod hS)]
  filter_upwards [ae_prod_swap h,U.toSymmKernel.symm_ae] with p hp hsym hm
  exact hsym.symm.trans (hp ⟨hm.2,hm.1⟩)

/-- A balanced measurable pentagon partition, in cyclic order. -/
def BalancedPentagon (U : GraphonI) : Prop :=
  ∃ cells : Fin 5 → Set I,
    (∀ i, MeasurableSet (cells i)) ∧
    Pairwise (fun i j => Disjoint (cells i) (cells j)) ∧
    (∀ᵐ x ∂μ, x ∈ ⋃ i, cells i) ∧
    (∀ i, μ.real (cells i) = 1/5) ∧
    ∀ i j, U.toAEEqFun =ᵐ[(μ.prod μ).restrict (cells i ×ˢ cells j)]
      fun _ => if (SimpleGraph.cycleGraph 5).Adj i j then (1:ℝ) else 0

set_option maxHeartbeats 500000 in
/-- The one-pair alternative is the balanced measurable five-cycle. -/
theorem single_pair_pentagon (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (i : P.Index) (hi : ∀ j : P.Index, j = i) :
    BalancedPentagon (exteriorCompletion W A P.measurable) := by
  classical
  let U := exteriorCompletion W A P.measurable
  obtain ⟨f,hfm,hfr,hff⟩ := P.side_anchor_profile (i,true) hb
  let B₀ := zeros f A
  let B₁ := A \ B₀
  let C := exteriorZero W A
  let L := P.side (i,true)
  let H := P.side (i,false)
  let cells : Fin 5 → Set I := ![C,B₀,H,L,B₁]
  have hB₀ : MeasurableSet B₀ := measurable_zeros f P.measurable
  have hB₁ : MeasurableSet B₁ := P.measurable.diff hB₀
  have hC : MeasurableSet C := measurable_exteriorZero W A P.measurable
  have hL : MeasurableSet L := P.measurable_side (i,true)
  have hH : MeasurableSet H := P.measurable_side (i,false)
  have h0a : B₀ ⊆ A := inter_subset_left
  have h1a : B₁ ⊆ A := sdiff_subset
  have hCa : C ⊆ Aᶜ := inter_subset_left
  have hLa : L ⊆ Aᶜ \ C := P.side_subset_exterior (i,true)
  have hHa : H ⊆ Aᶜ \ C := P.side_subset_exterior (i,false)
  have h01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun _ ha hh => hh.2 ha
  have hLH : Disjoint L H := P.side_disjoint (fun h => (show true ≠ false by decide) (congrArg Prod.snd h))
  have hCL : Disjoint C L := Set.disjoint_left.mpr fun _ ha hh => (hLa hh).2 ha
  have hCH : Disjoint C H := Set.disjoint_left.mpr fun _ ha hh => (hHa hh).2 ha
  have hSep {S T : Set I} (hS : S ⊆ A) (hT : T ⊆ Aᶜ) : Disjoint S T :=
    Set.disjoint_left.mpr fun _ hs ht => hT ht (hS hs)
  have hCm : μ.real C = 1/5 := by
    have h := (P.single_pair_masses hb hα i hi).2.2
    unfold freeMass at h
    linarith only [h]
  have hLm : μ.real L = 1/5 := by
    have h := (P.single_pair_masses hb hα i hi).1
    unfold largeMass at h
    linarith only [h]
  have hHm : μ.real H = 1/5 := by
    have h := (P.single_pair_masses hb hα i hi).2.1
    unfold smallMass at h
    linarith only [h]
  have hB0m : μ.real B₀ = 1/5 := by
    have h := zeros_mass f P.measurable P.mass hfm
    unfold scaledMass at h
    linarith only [h]
  have hB1m : μ.real B₁ = 1/5 := by
    change μ.real (A\B₀) = _
    rw [measureReal_sdiff h0a hB₀,P.mass,hB0m]
    norm_num
  have hCover : ∀ᵐ x ∂μ, x ∈ ⋃ i, cells i := by
    filter_upwards [P.ae_union_side] with x hx
    by_cases ha : x ∈ A
    · by_cases hz : x ∈ B₀
      · exact mem_iUnion.mpr ⟨1,hz⟩
      · exact mem_iUnion.mpr ⟨4,ha,hz⟩
    · by_cases hc : x ∈ C
      · exact mem_iUnion.mpr ⟨0,hc⟩
      · have hh := (Iff.of_eq hx).mpr ⟨ha,hc⟩
        obtain ⟨⟨j,b⟩,hj⟩ := mem_iUnion.mp hh
        rw [hi j] at hj
        cases b
        · exact mem_iUnion.mpr ⟨2,hj⟩
        · exact mem_iUnion.mpr ⟨3,hj⟩
  refine ⟨cells,?_,?_,hCover,?_,?_⟩
  · intro j
    fin_cases j
    exacts [hC,hB₀,hH,hL,hB₁]
  · have h0L := hSep h0a (hLa.trans sdiff_subset)
    have h0H := hSep h0a (hHa.trans sdiff_subset)
    have h1L := hSep h1a (hLa.trans sdiff_subset)
    have h1H := hSep h1a (hHa.trans sdiff_subset)
    intro j k hn
    fin_cases j <;> fin_cases k
    exacts [
      (hn rfl).elim, (hSep h0a hCa).symm, hCH, hCL, (hSep h1a hCa).symm,
      hSep h0a hCa, (hn rfl).elim, h0H, h0L, h01,
      hCH.symm, h0H.symm, (hn rfl).elim, hLH.symm, h1H.symm,
      hCL.symm, h0L.symm, hLH, (hn rfl).elim, h1L.symm,
      hSep h1a hCa, h01.symm, h1H, h1L, (hn rfl).elim]
  · intro j
    fin_cases j
    exacts [hCm,hB0m,hHm,hLm,hB1m]
  have ext_eq : ∀ᵐ p ∂(μ.prod μ), p.1 ∉ A → p.2 ∉ A →
      (U.toAEEqFun p = if p ∈ (L ×ˢ H) ∪ (H ×ˢ L) then (1:ℝ) else 0) := by
    filter_upwards [P.ae_rectangles,exteriorCompletion_ae W A P.measurable] with p hp hu ha hb'
    have hm : p ∈ completedRectangles W A ↔ p ∈ (L×ˢH) ∪ (H×ˢL) := by
      rw [Iff.of_eq hp]
      constructor
      · intro he
        obtain ⟨⟨j,b⟩,hj⟩ := mem_iUnion.mp he
        rw [hi j] at hj
        cases b
        · exact Or.inr hj
        · exact Or.inl hj
      · intro he
        exact he.elim (fun he => mem_iUnion.mpr ⟨(i,true),he⟩)
          (fun he => mem_iUnion.mpr ⟨(i,false),he⟩)
    have hh : p ∈ completionEdges W A ↔ p ∈ (L×ˢH) ∪ (H×ˢL) := by
      exact ⟨fun h => hm.mp (exterior_completion_edge W A ha hb' h),fun h => Or.inl (hm.mpr h)⟩
    rw [hu]
    by_cases ht : p ∈ (L×ˢH) ∪ (H×ˢL)
    · rw [indicator_of_mem (hh.mpr ht),ite_eq_left ht]
    · rw [indicator_of_notMem (fun h => ht (hh.mp h)),ite_eq_right ht]
  have ext_block {S T : Set I} (hS : MeasurableSet S) (hT : MeasurableSet T)
      (hSa : S ⊆ Aᶜ) (hTa : T ⊆ Aᶜ) (v : ℝ)
      (he : ∀ p : I × I, p ∈ S ×ˢ T →
        (if p ∈ (L ×ˢ H) ∪ (H ×ˢ L) then (1:ℝ) else 0) = v) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ T)] fun _ => v := by
    filter_upwards [ae_restrict_of_ae ext_eq,ae_restrict_mem (hS.prod hT)] with p hp hm
    exact (hp (hSa hm.1) (hTa hm.2)).trans (he p hm)
  have ext_C {T : Set I} (hT : MeasurableSet T) (hTa : T ⊆ Aᶜ) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ T)] fun _ => 0 := by
    apply ext_block hC hT hCa hTa
    intro p h
    apply ite_eq_right
    intro hh
    exact hh.elim (fun hl => Set.disjoint_left.mp hCL h.1 hl.1)
      (fun hh => Set.disjoint_left.mp hCH h.1 hh.1)
  have ext_L : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (L ×ˢ L)] fun _ => 0 := by
    apply ext_block hL hL (hLa.trans sdiff_subset) (hLa.trans sdiff_subset)
    intro p h
    apply ite_eq_right
    intro hh
    exact hh.elim (fun hl => Set.disjoint_left.mp hLH h.2 hl.2)
      (fun hh => Set.disjoint_left.mp hLH h.1 hh.1)
  have ext_H : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (H ×ˢ H)] fun _ => 0 := by
    apply ext_block hH hH (hHa.trans sdiff_subset) (hHa.trans sdiff_subset)
    intro p h
    apply ite_eq_right
    intro hh
    exact hh.elim (fun hl => Set.disjoint_left.mp hLH hl.1 h.1)
      (fun hh => Set.disjoint_left.mp hLH hh.2 h.2)
  have ext_LH : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (L ×ˢ H)] fun _ => 1 :=
    ext_block hL hH (hLa.trans sdiff_subset) (hHa.trans sdiff_subset) 1
      (fun _ hm => ite_eq_left (Or.inl hm))
  have anchor_zero {S T : Set I} (hs : S ⊆ A) (ht : T ⊆ A) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ T)] fun _ => 0 :=
    ae_mono (Measure.restrict_mono_set _ (prod_mono hs ht))
      (exteriorCompletion_anchor_independent W A P.measurable)
  have attach {T : Set I} (hs : T ⊆ A) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (C ×ˢ T)] fun _ => 1 :=
    ae_mono (Measure.restrict_mono_set _ (prod_mono subset_rfl hs))
      (exteriorCompletion_full_attachment W A P.measurable)
  have hpBit {S T : Set I} (hS : MeasurableSet S) (hT : MeasurableSet T) (hTa : T ⊆ A)
      {g : BinaryAnchorRow} {v : ℝ}
      (hg : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ A)] fun p : I × I => g.val p.2)
      (hv : ∀ x ∈ T, g.val x = v) :
      U.toAEEqFun =ᵐ[(μ.prod μ).restrict (S ×ˢ T)] fun _ => v := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ (prod_mono subset_rfl hTa)) hg,
      ae_restrict_mem (hS.prod hT)] with p hp hm
    exact hp.trans (hv p.2 hm.2)
  have bf₀ : ∀ x ∈ B₀, f.val x = 0 := fun _ h => h.2
  have bf₁ : ∀ x ∈ B₁, f.val x = 1 := fun x h =>
    (f.binary_val x).resolve_left fun he => h.2 ⟨h.1,he⟩
  have lb0 := hpBit hL hB₀ h0a hfr bf₀
  have lb1 := hpBit hL hB₁ h1a hfr bf₁
  have hb0 : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (H ×ˢ B₀)] fun _ => 1 :=
    hpBit hH hB₀ h0a hff (fun x hx => by simp [BinaryAnchorRow.complement,bf₀ x hx])
  have hb1 : U.toAEEqFun =ᵐ[(μ.prod μ).restrict (H ×ˢ B₁)] fun _ => 0 :=
    hpBit hH hB₁ h1a hff (fun x hx => by simp [BinaryAnchorRow.complement,bf₁ x hx])
  have hCL0 := ext_C hL (hLa.trans sdiff_subset)
  have hCH0 := ext_C hH (hHa.trans sdiff_subset)
  intro j k
  fin_cases j <;> fin_cases k
  exacts [
    ext_C hC hCa, attach h0a, hCH0, hCL0, attach h1a,
    ae_block_swap U hC hB₀ (attach h0a), anchor_zero h0a h0a,
      ae_block_swap U hH hB₀ hb0, ae_block_swap U hL hB₀ lb0, anchor_zero h0a h1a,
    ae_block_swap U hC hH hCH0, hb0, ext_H, ae_block_swap U hL hH ext_LH, hb1,
    ae_block_swap U hC hL hCL0, lb0, ext_LH, ext_L, lb1,
    ae_block_swap U hC hB₁ (attach h1a), anchor_zero h1a h0a,
      ae_block_swap U hH hB₁ hb1, ae_block_swap U hL hB₁ lb1, anchor_zero h1a h1a]

/-- At the completed boundary, the only remaining geometric case consists
of the three unit pairs and a null free class. -/
theorem pentagon_or_three_pairs (P : QuotientPairing W A)
    (hb : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p = 0 ∨ W.toAEEqFun p = 1)
    (hα : independenceRatio (exteriorCompletion W A P.measurable) = 2/5)
    (hβ : halfInf μ (exteriorCompletion W A P.measurable).toAEEqFun = 1/50) :
    BalancedPentagon (exteriorCompletion W A P.measurable) ∨
    (P.freeMass = 0 ∧ Nat.card P.Index = 3 ∧
      ∀ i, P.largeMass i = 1 ∧ P.smallMass i = 1) := by
  rcases P.remaining_mass_cases hb hα hβ with ⟨i,hi,_⟩ | h
  · exact Or.inl (P.single_pair_pentagon hb hα i hi)
  · exact Or.inr h

end QuotientPairing
end Erdos128StripCompactness
