import StripPetersen

open MeasureTheory Filter Set Topology
open scoped unitInterval BigOperators

noncomputable section

namespace Erdos128StripCompactness
open Erdos128Strip Erdos128Release QuotientPairing
private abbrev μ : Measure I := volume

/-- Finite equal-measure blocks with binary edge values, up to null sets. -/
structure BalancedBlocks {J : Type*} (U : GraphonI) (adj : J → J → Bool) (m : ℝ) where
  cell : J → Set I
  measurable_cell : ∀ i, MeasurableSet (cell i)
  disjoint_cell : Pairwise (fun i j => Disjoint (cell i) (cell j))
  cover : ∀ᵐ x ∂μ, x ∈ ⋃ i, cell i
  cell_mass : ∀ i, μ.real (cell i) = m
  block_value : ∀ i j, U.toAEEqFun =ᵐ[(μ.prod μ).restrict (cell i ×ˢ cell j)]
    fun _ => if adj i j then (1:ℝ) else 0

namespace BalancedBlocks

variable {J : Type*} [Fintype J] {U : GraphonI} {adj : J → J → Bool} {m : ℝ}

/-- The finite cell test, extended by zero on the null uncovered set. -/
def profile (B : BalancedBlocks U adj m) (w : J → ℝ) : I → ℝ :=
  fun x => ∑ i, (B.cell i).indicator (fun _ => w i) x

theorem profile_on (B : BalancedBlocks U adj m) (w : J → ℝ) (i : J) {x : I}
    (h : x ∈ B.cell i) : B.profile w x = w i := by
  classical
  unfold profile
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    exact indicator_of_notMem (fun hx => Set.disjoint_left.mp (B.disjoint_cell hj) hx h) _
  · simp

private theorem measurable_profile (B : BalancedBlocks U adj m) (w : J → ℝ) :
    Measurable (B.profile w) :=
  Finset.measurable_sum Finset.univ (fun i _ => measurable_const.indicator (B.measurable_cell i))

private theorem profile_bounds (B : BalancedBlocks U adj m) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (x : I) :
    0 ≤ B.profile w x ∧ B.profile w x ≤ 1 := by
  by_cases h : ∃ i, x ∈ B.cell i
  · obtain ⟨i,hi⟩ := h
    rw [B.profile_on w i hi]
    exact hw i
  · have hz : B.profile w x = 0 := by
      unfold profile
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hx => h ⟨i,hx⟩) _
    simp [hz]

theorem profile_mass (B : BalancedBlocks U adj m) (w : J → ℝ) :
    (∫ x, B.profile w x ∂μ) = ∑ i, m * w i := by
  unfold profile
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    simp [integral_indicator_const _ (B.measurable_cell i),B.cell_mass,smul_eq_mul]
  · intro i _
    exact (integrable_const _).indicator (B.measurable_cell i)

theorem profile_half (B : BalancedBlocks U adj m) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : (∑ i, m * w i) = 1/2) :
    kernelHalf μ (B.profile w) :=
  ⟨B.measurable_profile w,B.profile_bounds w hw,(B.profile_mass w).trans hm⟩

private theorem block_cover (B : BalancedBlocks U adj m) :
    ∀ᵐ p ∂μ.prod μ, p ∈ ⋃ a : J × J, B.cell a.1 ×ˢ B.cell a.2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae B.cover,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae B.cover] with p hp hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

/-- The ordered matrix sum is divided by two for unordered energy. -/
theorem profile_energy (B : BalancedBlocks U adj m) (w : J → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    kernelEnergy μ U.toAEEqFun (B.profile w) =
      (m^2 * ∑ a : J × J, if adj a.1 a.2 then w a.1 * w a.2 else 0)/2 := by
  classical
  let R (a : J × J) := B.cell a.1 ×ˢ B.cell a.2
  let g (p : I × I) := U.toAEEqFun p * B.profile w p.1 * B.profile w p.2
  have hR (a : J × J) : MeasurableSet (R a) :=
    (B.measurable_cell a.1).prod (B.measurable_cell a.2)
  have hd : Pairwise (fun a b => Disjoint (R a) (R b)) := by
    intro a b h
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply h
    apply Prod.ext
    · by_contra hn
      exact Set.disjoint_left.mp (B.disjoint_cell hn) hx.1 hy.1
    · by_contra hn
      exact Set.disjoint_left.mp (B.disjoint_cell hn) hx.2 hy.2
  have hi : Integrable g (μ.prod μ) :=
    graphon_energy_integrable U (B.measurable_profile w) (B.profile_bounds w hw)
  have hcover : (⋃ a, R a) =ᵐ[μ.prod μ] (univ : Set (I × I)) :=
    B.block_cover.mono fun _ h => propext (iff_true_intro h)
  have hsum : (∫ p, g p ∂μ.prod μ) = ∑ a : J × J, ∫ p in R a, g p ∂μ.prod μ := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hcover]
    exact integral_iUnion_fintype hR hd (fun _ => hi.integrableOn)
  have hv (a : J × J) :
      (∫ p in R a, g p ∂μ.prod μ) = m^2 * (if adj a.1 a.2 then w a.1*w a.2 else 0) := by
    have he : g =ᵐ[(μ.prod μ).restrict (R a)]
        (fun _ => if adj a.1 a.2 then w a.1*w a.2 else 0) := by
      filter_upwards [B.block_value a.1 a.2,ae_restrict_mem (hR a)] with p hp hm
      unfold g
      rw [hp,B.profile_on w a.1 hm.1,B.profile_on w a.2 hm.2]
      split <;> ring
    rw [integral_congr_ae he]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    have hmass : (μ.prod μ).real (R a) = m^2 := by
      change ((μ.prod μ) (B.cell a.1 ×ˢ B.cell a.2)).toReal = _
      rw [Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,B.cell_mass,B.cell_mass,pow_two]
    rw [hmass]
  change (∫ p, g p ∂μ.prod μ)/2 = _
  rw [hsum]
  simp_rw [hv, ← Finset.mul_sum]


/-- A saturated template test forces zero deficit on any block whose two
weights are positive. -/
theorem test_forces_block (B : BalancedBlocks U adj m) {V : GraphonI}
    (hle : ∀ᵐ p ∂μ.prod μ, V.toAEEqFun p ≤ U.toAEEqFun p)
    (hβ : halfInf μ V.toAEEqFun = 1/50)
    (w : J → ℝ) (hf : kernelHalf μ (B.profile w))
    (hE : kernelEnergy μ U.toAEEqFun (B.profile w) = 1/50)
    (i j : J) (hi : 0 < w i) (hj : 0 < w j) :
    V.toAEEqFun =ᵐ[(μ.prod μ).restrict (B.cell i ×ˢ B.cell j)] U.toAEEqFun := by
  let f := B.profile w
  let gT (p : I × I) := U.toAEEqFun p * f p.1 * f p.2
  let gV (p : I × I) := V.toAEEqFun p * f p.1 * f p.2
  have hT : Integrable gT (μ.prod μ) := graphon_energy_integrable U hf.1 hf.2.1
  have hV : Integrable gV (μ.prod μ) := graphon_energy_integrable V hf.1 hf.2.1
  have hge : ∀ᵐ p ∂μ.prod μ, gV p ≤ gT p := by
    filter_upwards [hle] with p hp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (hf.2.1 _).1)
      (hf.2.1 _).1
  have hlo := halfInf_le_energy V hf
  rw [hβ] at hlo
  change (1:ℝ)/50 ≤ (∫ p, gV p ∂μ.prod μ)/2 at hlo
  change (∫ p, gT p ∂μ.prod μ)/2 = (1:ℝ)/50 at hE
  have heq : (∫ p, gT p - gV p ∂μ.prod μ) = 0 := by
    rw [integral_sub hT hV]
    linarith only [integral_mono_ae hV hT hge,hlo,hE]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (hge.mono fun _ hp => sub_nonneg.mpr hp) (hT.sub hV)).mp heq
  filter_upwards [ae_restrict_of_ae hz,
    ae_restrict_mem ((B.measurable_cell i).prod (B.measurable_cell j))] with p hp hm
  change U.toAEEqFun p * B.profile w p.1 * B.profile w p.2 -
    V.toAEEqFun p * B.profile w p.1 * B.profile w p.2 = 0 at hp
  rw [B.profile_on w i hm.1,B.profile_on w j hm.2,← sub_mul,← sub_mul] at hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hj.ne')).resolve_right hi.ne')).symm

/-- It suffices to cover each edge by one test. This is the pointwise
nonnegative-deficit argument underlying averaging the test family. -/
theorem rigidity_of_tests (B : BalancedBlocks U adj m) {V : GraphonI}
    (hle : ∀ᵐ p ∂μ.prod μ, V.toAEEqFun p ≤ U.toAEEqFun p)
    (hβ : halfInf μ V.toAEEqFun = 1/50)
    (hcover : ∀ i j, adj i j = true → ∃ w : J → ℝ,
      kernelHalf μ (B.profile w) ∧ kernelEnergy μ U.toAEEqFun (B.profile w) = 1/50 ∧
      0 < w i ∧ 0 < w j) :
    V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun := by
  have hblocks (a : J × J) :
      V.toAEEqFun =ᵐ[(μ.prod μ).restrict (B.cell a.1 ×ˢ B.cell a.2)] U.toAEEqFun := by
    by_cases h : adj a.1 a.2 = true
    · obtain ⟨w,hf,he,hi,hj⟩ := hcover _ _ h
      exact B.test_forces_block hle hβ w hf he _ _ hi hj
    · filter_upwards [B.block_value a.1 a.2,ae_restrict_of_ae hle,
        ae_restrict_of_ae V.ae_nonneg] with p hp hle' hn
      simp only [h,ite_false] at hp
      exact le_antisymm hle' (hp ▸ hn)
  have hall : ∀ᵐ p ∂μ.prod μ, ∀ a : J × J,
      p ∈ B.cell a.1 ×ˢ B.cell a.2 → V.toAEEqFun p = U.toAEEqFun p :=
    ae_all_iff.mpr fun a =>
      (ae_restrict_iff' ((B.measurable_cell a.1).prod (B.measurable_cell a.2))).mp (hblocks a)
  filter_upwards [hall,B.block_cover] with p hp hm
  obtain ⟨a,ha⟩ := mem_iUnion.mp hm
  exact hp a ha

/-- Integer incidences with total five and ordered cost four suffice when
one numerator unit occupies mass one tenth. -/
theorem rigidity_of_integer_tests {K : Type*} (B : BalancedBlocks U adj m) {V : GraphonI}
    (hle : ∀ᵐ p ∂μ.prod μ, V.toAEEqFun p ≤ U.toAEEqFun p)
    (hβ : halfInf μ V.toAEEqFun = 1/50)
    (q : ℝ) (hq : 0 < q) (hmu : m*q = 1/10)
    (n : K → J → ℕ) (hcap : ∀ t i, q * (n t i : ℝ) ≤ 1)
    (hm : ∀ t, ∑ i, n t i = 5)
    (hcost : ∀ t, (∑ a : J × J, if adj a.1 a.2 then n t a.1 * n t a.2 else 0) = 4)
    (hcov : ∀ i j, adj i j = true → ∃ t, 0 < n t i ∧ 0 < n t j) :
    V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun := by
  apply B.rigidity_of_tests hle hβ
  intro i j hij
  obtain ⟨t,hi,hj⟩ := hcov i j hij
  let w (a : J) := q * (n t a : ℝ)
  have hw (a : J) : 0 ≤ w a ∧ w a ≤ 1 :=
    ⟨mul_nonneg hq.le (Nat.cast_nonneg _),hcap t a⟩
  have hmass : (∑ a, m * w a) = 1/2 := by
    have h : (∑ a, (n t a : ℝ)) = 5 := by exact_mod_cast hm t
    calc
      (∑ a, m * w a) = (m*q) * ∑ a, (n t a : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [w]; ring
      _ = _ := by rw [hmu,h]; norm_num
  have hN : (∑ a : J × J, if adj a.1 a.2 then (n t a.1 : ℝ) * (n t a.2 : ℝ) else 0) = 4 := by
    have h : ((∑ a : J × J, if adj a.1 a.2 then n t a.1 * n t a.2 else 0 : ℕ) : ℝ) = 4 := by
      exact_mod_cast hcost t
    push_cast at h
    exact h
  have hsum : (∑ a : J × J, if adj a.1 a.2 then w a.1 * w a.2 else 0) = q^2 * 4 := by
    rw [← hN,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [w]; split <;> ring
  have hE := B.profile_energy w hw
  rw [hsum] at hE
  have he : m^2 * (q^2 * 4) / 2 = 1/50 := by
    calc
      _ = (m*q)^2 * 2 := by ring
      _ = _ := by rw [hmu]; norm_num
  exact ⟨w,B.profile_half w hw hmass,hE.trans he,
    mul_pos hq (Nat.cast_pos.mpr hi),mul_pos hq (Nat.cast_pos.mpr hj)⟩

end BalancedBlocks

namespace BoundaryTests

def cycleAdj (i j : Fin 5) : Bool := decide ((SimpleGraph.cycleGraph 5).Adj i j)

def cycleWeight (r i : Fin 5) : ℕ :=
  if i-r = 0 ∨ i-r = 2 then 2 else if i-r = 3 then 1 else 0

theorem cycle_capacity : ∀ r i, cycleWeight r i ≤ 2 := by decide
theorem cycle_mass : ∀ r, ∑ i, cycleWeight r i = 5 := by decide
theorem cycle_energy : ∀ r,
    (∑ a : Fin 5 × Fin 5, if cycleAdj a.1 a.2 then cycleWeight r a.1 * cycleWeight r a.2 else 0) = 4 := by decide
theorem cycle_incidence : ∀ i j, cycleAdj i j = true →
    (∑ r, cycleWeight r i * cycleWeight r j) = 2 := by decide

def petersenAdj (i j : PetersenLabel) : Bool := decide (Disjoint i.val j.val)

abbrev StarTest := {t : Fin 5 × PetersenLabel // t.1 ∉ t.2.val}

def starWeight (t : StarTest) (i : PetersenLabel) : ℕ :=
  if t.val.1 ∈ i.val ∨ i = t.val.2 then 1 else 0

theorem star_test_card : Fintype.card StarTest = 30 := by decide
theorem star_capacity : ∀ t i, starWeight t i ≤ 1 := by decide
theorem star_mass : ∀ t, ∑ i, starWeight t i = 5 := by decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem star_energy : ∀ t,
    (∑ a : PetersenLabel × PetersenLabel,
      if petersenAdj a.1 a.2 then starWeight t a.1 * starWeight t a.2 else 0) = 4 := by decide
set_option maxHeartbeats 1000000 in
theorem star_incidence : ∀ i j, petersenAdj i j = true →
    (∑ t, starWeight t i * starWeight t j) = 4 := by decide

private theorem edge_covered {J K : Type*} [Fintype K] (n : K → J → ℕ)
    (i j : J) (h : 0 < ∑ t, n t i * n t j) :
    ∃ t, 0 < n t i ∧ 0 < n t j := by
  by_contra! hno
  have hz (t : K) : n t i * n t j = 0 := by
    by_cases hi : n t i = 0
    · simp [hi]
    · exact mul_eq_zero.mpr (Or.inr (Nat.eq_zero_of_le_zero (hno t (Nat.pos_of_ne_zero hi))))
  simp only [hz,Finset.sum_const_zero,lt_irrefl] at h

theorem cycle_rigidity {V U : GraphonI}
    (hu : BalancedPentagon U)
    (hle : ∀ᵐ p ∂μ.prod μ, V.toAEEqFun p ≤ U.toAEEqFun p)
    (hβ : halfInf μ V.toAEEqFun = 1/50) :
    V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun := by
  obtain ⟨S,hS,hd,hc,hm,hblocks⟩ := hu
  let B : BalancedBlocks U cycleAdj (1/5) :=
    ⟨S,hS,hd,hc,hm,fun i j => by simpa [cycleAdj] using hblocks i j⟩
  apply B.rigidity_of_integer_tests hle hβ (1/2) (by norm_num) (by norm_num) cycleWeight
  · intro r i
    have h : (cycleWeight r i : ℝ) ≤ 2 := by exact_mod_cast cycle_capacity r i
    linarith only [h]
  · exact cycle_mass
  · exact cycle_energy
  · intro i j h
    exact edge_covered cycleWeight i j (by rw [cycle_incidence i j h]; decide)

theorem petersen_rigidity {V U : GraphonI}
    (hu : BalancedPetersen U)
    (hle : ∀ᵐ p ∂μ.prod μ, V.toAEEqFun p ≤ U.toAEEqFun p)
    (hβ : halfInf μ V.toAEEqFun = 1/50) :
    V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun := by
  obtain ⟨S,hS,hd,hc,hm,hblocks⟩ := hu
  let B : BalancedBlocks U petersenAdj (1/10) :=
    ⟨S,hS,hd,hc,hm,fun i j => by simpa [petersenAdj] using hblocks i j⟩
  apply B.rigidity_of_integer_tests hle hβ 1 (by norm_num) (by norm_num) starWeight
  · intro t i
    have h : (starWeight t i : ℝ) ≤ 1 := by exact_mod_cast star_capacity t i
    simpa using h
  · exact star_mass
  · exact star_energy
  · intro i j h
    exact edge_covered starWeight i j (by rw [star_incidence i j h]; decide)

end BoundaryTests

private theorem pentagon_of_ae_eq {V U : GraphonI} (he : V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun)
    (hu : BalancedPentagon U) : BalancedPentagon V := by
  obtain ⟨S,hS,hd,hc,hm,hblock⟩ := hu
  refine ⟨S,hS,hd,hc,hm,fun i j => ?_⟩
  have h : V.toAEEqFun =ᵐ[(μ.prod μ).restrict (S i ×ˢ S j)] U.toAEEqFun :=
    ae_restrict_of_ae he
  exact h.trans (hblock i j)

private theorem petersen_of_ae_eq {V U : GraphonI} (he : V.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun)
    (hu : BalancedPetersen U) : BalancedPetersen V := by
  obtain ⟨S,hS,hd,hc,hm,hblock⟩ := hu
  refine ⟨S,hS,hd,hc,hm,fun i j => ?_⟩
  have h : V.toAEEqFun =ᵐ[(μ.prod μ).restrict (S i ×ˢ S j)] U.toAEEqFun :=
    ae_restrict_of_ae he
  exact h.trans (hblock i j)

/-- Rigidity of the original weighted limit, through its binary support
and the balanced completion. -/
theorem weighted_boundary_rigidity (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50) :
    ∃ U : GraphonI,
      (∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ (binarySupport W).toAEEqFun p ∧
        (binarySupport W).toAEEqFun p ≤ U.toAEEqFun p) ∧
      W.toAEEqFun =ᵐ[μ.prod μ] U.toAEEqFun ∧
      (BalancedPentagon U ∨ BalancedPetersen U) := by
  let S := binarySupport W
  obtain ⟨hsT,hsα,hsβ⟩ := binarySupport_boundary W ht hα hβ
  obtain ⟨A,hA,hzero,_,hm⟩ := independenceRatio_attained μ S
  rw [hsα] at hm
  obtain ⟨hsU,hclass⟩ := boundary_completed_dichotomy S hsT
    (binarySupport_values W) hsα hsβ A hA hm hzero
  let U := exteriorCompletion S A hA
  have hWS := ae_le_binarySupport W
  have hWU : ∀ᵐ p ∂μ.prod μ, W.toAEEqFun p ≤ U.toAEEqFun p := by
    filter_upwards [hWS,hsU] with p h₁ h₂
    exact h₁.trans h₂
  refine ⟨U,hWS.and hsU,?_,hclass⟩
  exact hclass.elim (fun h => BoundaryTests.cycle_rigidity h hWU hβ)
    (fun h => BoundaryTests.petersen_rigidity h hWU hβ)

/-- No support/completion replacement is necessary for the cut limit. -/
theorem weighted_boundary_templates (W : GraphonI)
    (ht : Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) W = 0)
    (hα : independenceRatio W = 2/5) (hβ : halfInf μ W.toAEEqFun = 1/50) :
    BalancedPentagon W ∨ BalancedPetersen W := by
  obtain ⟨_,_,he,hU⟩ := weighted_boundary_rigidity W ht hα hβ
  exact hU.elim (fun h => Or.inl (pentagon_of_ae_eq he h))
    (fun h => Or.inr (petersen_of_ae_eq he h))

/-- Failure of the finite strip produces aligned kernels converging in cut
norm to an original weighted limit that already is a balanced template. -/
theorem strip_failure_template_limit (hf : ¬ ExistentialIndependenceStrip.{0}) :
    ∃ (G : ∀ j, NearBoundaryGraph j) (U : GraphonI) (k : ℕ → ℕ),
      StrictMono k ∧ Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
      independenceRatio U = 2/5 ∧ halfInf μ U.toAEEqFun = 1/50 ∧
      (BalancedPentagon U ∨ BalancedPetersen U) ∧
      Tendsto (fun j => (G (k j)).order) atTop atTop ∧
      Tendsto (fun j => halfInf μ (sequenceGraphon G (k j)).toAEEqFun)
        atTop (𝓝 (halfInf μ U.toAEEqFun)) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (e : I ≃ᵐ I) (he : MeasurePreserving e μ μ),
          Graphon.cutNormDiff ((sequenceGraphon G (k n)).pullback e he) U < ε := by
  obtain ⟨G,U,k,hk,ht,hα,hβ,horders,hconv,hcut⟩ := strip_failure_equalities hf
  exact ⟨G,U,k,hk,ht,hα,hβ,weighted_boundary_templates U ht hα hβ,horders,hconv,hcut⟩

end Erdos128StripCompactness
