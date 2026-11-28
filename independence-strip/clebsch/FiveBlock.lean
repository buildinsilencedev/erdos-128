import clebsch.OrderedGraphTransport

open scoped BigOperators

namespace Erdos128Research.Clebsch.FiveBlock

open Transfer (Adj Ordered TriangleFree)
open OrderedGraphTransport (adj_ne adj_symm)

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

/-- A block label of `none` marks the residual. Each `some` fiber is independent. -/
def IndependentBlocks (edges : Finset (V × V)) (label : V → Option I) : Prop :=
  ∀ e ∈ edges, ∀ i, ¬ (label e.1 = some i ∧ label e.2 = some i)

def lift (label : V → Option I) (w : V → ℝ) (f : I → ℝ) (r : ℝ) (v : V) : ℝ :=
  w v * (label v).elim r f

def blockMass (label : V → Option I) (w : V → ℝ) (i : I) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun u => label u = some i), w v

def residualMass (label : V → Option I) (w : V → ℝ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun u => label u = none), w v

def UnitFractions (f : I → ℝ) : Prop := ∀ i, 0 ≤ f i ∧ f i ≤ 1

noncomputable def interiorFractions (f : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => 0 < f i ∧ f i < 1)

omit [DecidableEq I] in
private theorem interior_iff {f : I → ℝ} {i : I} :
    i ∈ interiorFractions f ↔ 0 < f i ∧ f i < 1 := by
  simp [interiorFractions]

omit [Fintype V] [Fintype I] [DecidableEq I] in
private theorem lift_bounds (label : V → Option I) (w : V → ℝ) (f : I → ℝ)
    (r : ℝ) (hw : ∀ v, 0 ≤ w v) (hf : UnitFractions f) (hr : 0 ≤ r ∧ r ≤ 1) :
    ∀ v, 0 ≤ lift label w f r v ∧ lift label w f r v ≤ w v := by
  intro v
  have ha : 0 ≤ (label v).elim r f ∧ (label v).elim r f ≤ 1 := by
    cases h : label v with
    | none => exact hr
    | some i => exact hf i
  unfold lift
  exact ⟨mul_nonneg (hw v) ha.1, mul_le_of_le_one_right (hw v) ha.2⟩

omit [Fintype I] in
private theorem blockMass_nonneg (label : V → Option I) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (i : I) : 0 ≤ blockMass label w i :=
  Finset.sum_nonneg (fun v _ => hw v)

omit [Fintype I] in
private theorem blockMass_zero (label : V → Option I) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) {i : I} (hi : blockMass label w i = 0)
    {v : V} (hv : label v = some i) : w v = 0 := by
  have hle : w v ≤ blockMass label w i := Finset.single_le_sum (fun u _ => hw u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  linarith [hw v]

private theorem zero_block_step (edges : Finset (V × V)) (label : V → Option I)
    (w : V → ℝ) (f : I → ℝ) (r mass : ℝ) (hw : ∀ v, 0 ≤ w v) (hf : UnitFractions f)
    (hhalf : Feasible w (lift label w f r) mass) {i : I}
    (hi : i ∈ interiorFractions f) (hzero : blockMass label w i = 0) :
    ∃ g, UnitFractions g ∧ Feasible w (lift label w g r) mass ∧
      energy edges (lift label w g r) ≤ energy edges (lift label w f r) ∧
      interiorFractions g ⊂ interiorFractions f := by
  let g := Function.update f i 0
  have hgi : g i = 0 := by simp [g]
  have hgof : ∀ j, j ≠ i → g j = f j := by
    intro j hj
    simp [g, hj]
  have heq : lift label w g r = lift label w f r := by
    funext v
    cases h : label v with
    | none => simp [lift, h]
    | some j =>
      by_cases hj : j = i
      · subst j
        simp [lift, h, blockMass_zero label w hw hzero h]
      · simp [lift, h, hgof j hj]
  refine ⟨g, ?_, heq ▸ hhalf, le_of_eq (congrArg (energy edges) heq), ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp [hgi]
    · simpa [hgof j hj] using hf j
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro j hj
      by_cases hji : j = i
      · simpa [hji] using hi
      · exact interior_iff.mpr (by simpa [hgof j hji] using interior_iff.mp hj)
    · intro h
      have hm := interior_iff.mp (h.symm ▸ hi : i ∈ interiorFractions g)
      linarith [hm.1, hgi]

omit [Fintype V] in
/-- The energy of an affine family is the exact displayed quadratic. -/
theorem energy_curve (edges : Finset (V × V)) (x d : V → ℝ) (t : ℝ) :
    energy edges (fun v => x v + t * d v) =
      energy edges x + t * (∑ e ∈ edges, (d e.1 * x e.2 + x e.1 * d e.2)) +
        t ^ 2 * energy edges d := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private noncomputable def transferDirection (i j : I) (a b : ℝ) (k : I) : ℝ :=
  if k = i then 1 / a else if k = j then -(1 / b) else 0

omit [Fintype V] [Fintype I] in
private theorem direction_lift (label : V → Option I) (w : V → ℝ)
    {i j : I} (a b : ℝ) (hij : i ≠ j) (v : V) :
    lift label w (transferDirection i j a b) 0 v =
      (if label v = some i then w v / a else 0) -
      (if label v = some j then w v / b else 0) := by
  cases h : label v with
  | none => simp [lift, h]
  | some k =>
    by_cases hki : k = i
    · subst k
      simp [lift, transferDirection, h, hij, div_eq_mul_inv]
    · by_cases hkj : k = j
      · subst k
        simp [lift, transferDirection, h, hij.symm, div_eq_mul_inv]
      · simp [lift, transferDirection, h, hki, hkj]

omit [Fintype V] [Fintype I] in
private theorem direction_nonpos (edges : Finset (V × V)) (label : V → Option I)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hE : IndependentBlocks edges label)
    {i j : I} {a b : ℝ} (hij : i ≠ j) (ha : 0 < a) (hb : 0 < b) :
    energy edges (lift label w (transferDirection i j a b) 0) ≤ 0 := by
  unfold energy
  apply Finset.sum_nonpos
  intro e he
  rw [direction_lift label w a b hij, direction_lift label w a b hij]
  by_cases h1i : label e.1 = some i
  · have h2i : label e.2 ≠ some i := fun h => hE e he i ⟨h1i, h⟩
    by_cases h2j : label e.2 = some j
    · simpa [h1i, h2j, hij, hij.symm] using
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw e.1) ha.le)
          (neg_nonpos.mpr (div_nonneg (hw e.2) hb.le))
    · simp [h1i, h2i, h2j]
  · by_cases h1j : label e.1 = some j
    · have h2j : label e.2 ≠ some j := fun h => hE e he j ⟨h1j, h⟩
      by_cases h2i : label e.2 = some i
      · simpa [h1j, h2i, hij, hij.symm] using
          mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg (hw e.1) hb.le)) (div_nonneg (hw e.2) ha.le)
      · simp [h2i, h1j, h2j]
    · simp [h1i, h1j]

omit [Fintype I] in
private theorem direction_mass (label : V → Option I) (w : V → ℝ)
    {i j : I} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hAi : blockMass label w i = a) (hBj : blockMass label w j = b) :
    (∑ v, lift label w (transferDirection i j a b) 0 v) = 0 := by
  simp_rw [direction_lift label w a b hij]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_div, ← Finset.sum_div]
  change blockMass label w i / a - blockMass label w j / b = 0
  rw [hAi, hBj, div_self ha, div_self hb, sub_self]

private theorem positive_blocks_step (edges : Finset (V × V)) (label : V → Option I)
    (w : V → ℝ) (f : I → ℝ) (r mass : ℝ) (hw : ∀ v, 0 ≤ w v) (hf : UnitFractions f)
    (hr : 0 ≤ r ∧ r ≤ 1) (hhalf : Feasible w (lift label w f r) mass)
    (hE : IndependentBlocks edges label) {i j : I} (hij : i ≠ j)
    (hi : i ∈ interiorFractions f) (hj : j ∈ interiorFractions f)
    (hAi : 0 < blockMass label w i) (hBj : 0 < blockMass label w j) :
    ∃ g, UnitFractions g ∧ Feasible w (lift label w g r) mass ∧
      energy edges (lift label w g r) ≤ energy edges (lift label w f r) ∧
      interiorFractions g ⊂ interiorFractions f := by
  let a := blockMass label w i
  let b := blockMass label w j
  let d := transferDirection i j a b
  let x := lift label w f r
  let z := lift label w d 0
  let lower := max ((-f i) * a) ((f j - 1) * b)
  let upper := min ((1 - f i) * a) (f j * b)
  let slope := ∑ e ∈ edges, (z e.1 * x e.2 + x e.1 * z e.2)
  let t := if 0 ≤ slope then lower else upper
  let g := fun k => f k + t * d k
  have ha : 0 < a := hAi
  have hb : 0 < b := hBj
  have hif := interior_iff.mp hi
  have hjf := interior_iff.mp hj
  have hlo : lower < 0 := max_lt
    (mul_neg_of_neg_of_pos (by linarith [hif.1]) ha)
    (mul_neg_of_neg_of_pos (by linarith [hjf.2]) hb)
  have hup : 0 < upper := lt_min
    (mul_pos (by linarith [hif.2]) ha) (mul_pos hjf.1 hb)
  have htlo : lower ≤ t := by dsimp [t]; split <;> linarith
  have htup : t ≤ upper := by dsimp [t]; split <;> linarith
  have hgi : g i = f i + t / a := by simp [g, d, transferDirection, div_eq_mul_inv]
  have hgj : g j = f j - t / b := by
    simp [g, d, transferDirection, hij.symm, div_eq_mul_inv, sub_eq_add_neg]
  have hgof : ∀ k, k ≠ i → k ≠ j → g k = f k := by
    intro k hki hkj
    simp [g, d, transferDirection, hki, hkj]
  have hg : UnitFractions g := by
    intro k
    by_cases hki : k = i
    · subst k
      have hl : -f i ≤ t / a := (le_div_iff₀ ha).mpr ((le_max_left _ _).trans htlo)
      have hu : t / a ≤ 1 - f i := (div_le_iff₀ ha).mpr (htup.trans (min_le_left _ _))
      rw [hgi]
      constructor <;> linarith
    · by_cases hkj : k = j
      · subst k
        have hl : f j - 1 ≤ t / b := (le_div_iff₀ hb).mpr ((le_max_right _ _).trans htlo)
        have hu : t / b ≤ f j := (div_le_iff₀ hb).mpr (htup.trans (min_le_right _ _))
        rw [hgj]
        constructor <;> linarith
      · rw [hgof k hki hkj]
        exact hf k
  have hlift : lift label w g r = fun v => x v + t * z v := by
    funext v
    cases h : label v <;> simp [lift, x, z, g, h]; ring
  have hmass : (∑ v, z v) = 0 :=
    direction_mass label w hij ha.ne' hb.ne' rfl rfl
  have hcoeff : energy edges z ≤ 0 := direction_nonpos edges label w hw hE hij ha hb
  have hlinear : t * slope ≤ 0 := by
    by_cases hslope : 0 ≤ slope
    · simpa [t, hslope] using mul_nonpos_of_nonpos_of_nonneg hlo.le hslope
    · simpa [t, hslope] using mul_nonpos_of_nonneg_of_nonpos hup.le (le_of_not_ge hslope)
  refine ⟨g, hg, ⟨lift_bounds label w g r hw hg hr, ?_⟩, ?_, ?_⟩
  · rw [hlift]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, show (∑ v, x v) = mass from hhalf.2]
  · rw [hlift, energy_curve]
    have hc := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hcoeff
    change energy edges x + t * slope + t ^ 2 * energy edges z ≤ energy edges x
    linarith
  · apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      by_cases hki : k = i
      · simpa [hki] using hi
      · by_cases hkj : k = j
        · simpa [hkj] using hj
        · exact interior_iff.mpr (by simpa [hgof k hki hkj] using interior_iff.mp hk)
    · intro heq
      have hif' := interior_iff.mp (heq.symm ▸ hi : i ∈ interiorFractions g)
      have hjf' := interior_iff.mp (heq.symm ▸ hj : j ∈ interiorFractions g)
      by_cases hslope : 0 ≤ slope
      · rcases le_total ((-f i) * a) ((f j - 1) * b) with h | h
        · have ht : t = (f j - 1) * b := by simp [t, hslope, lower, max_eq_right h]
          rw [hgj, ht, mul_div_cancel_right₀ _ hb.ne'] at hjf'
          linarith [hjf'.2]
        · have ht : t = (-f i) * a := by simp [t, hslope, lower, max_eq_left h]
          rw [hgi, ht, mul_div_cancel_right₀ _ ha.ne'] at hif'
          linarith [hif'.1]
      · rcases le_total ((1 - f i) * a) (f j * b) with h | h
        · have ht : t = (1 - f i) * a := by simp [t, hslope, upper, min_eq_left h]
          rw [hgi, ht, mul_div_cancel_right₀ _ ha.ne'] at hif'
          linarith [hif'.2]
        · have ht : t = f j * b := by simp [t, hslope, upper, min_eq_right h]
          rw [hgj, ht, mul_div_cancel_right₀ _ hb.ne'] at hjf'
          linarith [hjf'.1]

omit [DecidableEq I] [Fintype I] in
/-- On normalized weights each labelled partition has a feasible half before saturation. -/
theorem constant_half_feasible (label : V → Option I) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hn : (∑ v, w v) = 1) :
    Feasible w (lift label w (fun _ => 1 / 2) (1 / 2)) (1 / 2) := by
  refine ⟨lift_bounds label w _ _ hw (fun _ => by norm_num) (by norm_num), ?_⟩
  have hl : ∀ v, lift label w (fun _ => 1 / 2) (1 / 2) v = w v * (1 / 2) := by
    intro v
    cases h : label v <;> simp [lift, h]
  simp_rw [hl, ← Finset.sum_mul, hn, one_mul]

/-- The half mass is an affine constraint in the block fractions. -/
theorem lift_mass (label : V → Option I) (w : V → ℝ) (f : I → ℝ) (r : ℝ) :
    (∑ v, lift label w f r v) = residualMass label w * r + ∑ i, blockMass label w i * f i := by
  rw [← Finset.sum_fiberwise Finset.univ label (lift label w f r), Fintype.sum_option]
  congr 1
  · rw [residualMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    simp [lift, (Finset.mem_filter.mp hv).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [blockMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    simp [lift, (Finset.mem_filter.mp hv).2]

/-- On a closed interval a quadratic is minimized at an endpoint or a stationary point.
The theorem includes constant and linear functions and degenerate intervals. -/
theorem quadratic_minimum_candidates (a b c lo hi x : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧
      (y = lo ∨ y = hi ∨ (a ≠ 0 ∧ y = -b / (2 * a))) ∧
      a * y ^ 2 + b * y + c ≤ a * x ^ 2 + b * x + c := by
  by_cases ha : 0 < a
  · let p := -b / (2 * a)
    have hd : 2 * a * p + b = 0 := by
      have h : p * (2 * a) = -b := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ha.ne')
      linarith only [h]
    have hform (z : ℝ) :
        a * z ^ 2 + b * z + c = a * (z-p) ^ 2 + (a * p ^ 2 + b * p + c) := by
      calc
        _ = a * (z-p)^2 + (a * p^2+b*p+c) + (2*a*p+b)*(z-p) := by ring
        _ = _ := by rw [hd, zero_mul, add_zero]
    have hcost (y : ℝ) (hs : (y-p)^2 ≤ (x-p)^2) :
        a * y^2 + b*y + c ≤ a * x^2 + b*x + c := by
      rw [hform y, hform x]
      have ha' := mul_le_mul_of_nonneg_left hs ha.le
      linarith only [ha']
    by_cases hp : p ≤ lo
    · exact ⟨lo, le_rfl, hx.1.trans hx.2, Or.inl rfl,
        hcost lo ((sq_le_sq₀ (sub_nonneg.mpr hp) (sub_nonneg.mpr (hp.trans hx.1))).mpr
          (sub_le_sub_right hx.1 p))⟩
    · by_cases hp' : hi ≤ p
      · refine ⟨hi, hx.1.trans hx.2, le_rfl, Or.inr (Or.inl rfl), hcost hi ?_⟩
        have hs := (sq_le_sq₀ (sub_nonneg.mpr hp') (sub_nonneg.mpr (hx.2.trans hp'))).mpr
          (sub_le_sub_left hx.2 p)
        nlinarith only [hs]
      · exact ⟨p, (lt_of_not_ge hp).le, (lt_of_not_ge hp').le, Or.inr (Or.inr ⟨ha.ne', rfl⟩),
          hcost p (by simpa using sq_nonneg (x-p))⟩
  · let slope := 2*a*x+b
    have hcost (y : ℝ) (hy : slope * (y-x) ≤ 0) :
        a * y^2 + b*y + c ≤ a * x^2 + b*x + c := by
      have hquad := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (sq_nonneg (y-x))
      change (2*a*x+b)*(y-x) ≤ 0 at hy
      nlinarith only [hy, hquad]
    by_cases hs : 0 ≤ slope
    · exact ⟨lo, le_rfl, hx.1.trans hx.2, Or.inl rfl,
        hcost lo (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hx.1))⟩
    · exact ⟨hi, hx.1.trans hx.2, le_rfl, Or.inr (Or.inl rfl),
        hcost hi (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hx.2))⟩

/-- Saturation of the independent-block fractions at fixed residual fraction.
The statement works for any finite number of independent blocks and any target
mass. Empty blocks and blocks of zero mass are allowed. -/
theorem saturate_blocks (edges : Finset (V × V)) (label : V → Option I)
    (w : V → ℝ) (f : I → ℝ) (r mass : ℝ) (hw : ∀ v, 0 ≤ w v) (hf : UnitFractions f)
    (hr : 0 ≤ r ∧ r ≤ 1) (hhalf : Feasible w (lift label w f r) mass)
    (hE : IndependentBlocks edges label) :
    ∃ g, UnitFractions g ∧ Feasible w (lift label w g r) mass ∧
      energy edges (lift label w g r) ≤ energy edges (lift label w f r) ∧
      (interiorFractions g).card ≤ 1 := by
  generalize hcard : (interiorFractions f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact ⟨f, hf, hhalf, le_rfl, hcard ▸ hn⟩
    · obtain ⟨i, hi, j, hj, hij⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (interiorFractions f).card)
      have hstep : ∃ g, UnitFractions g ∧ Feasible w (lift label w g r) mass ∧
          energy edges (lift label w g r) ≤ energy edges (lift label w f r) ∧
          interiorFractions g ⊂ interiorFractions f := by
        by_cases hAi : blockMass label w i = 0
        · exact zero_block_step edges label w f r mass hw hf hhalf hi hAi
        · by_cases hBj : blockMass label w j = 0
          · exact zero_block_step edges label w f r mass hw hf hhalf hj hBj
          · exact positive_blocks_step edges label w f r mass hw hf hr hhalf hE hij hi hj
              (lt_of_le_of_ne (blockMass_nonneg label w hw i) (Ne.symm hAi))
              (lt_of_le_of_ne (blockMass_nonneg label w hw j) (Ne.symm hBj))
      obtain ⟨g, hg, hgm, hge, hgs⟩ := hstep
      have hlt : (interiorFractions g).card < n := hcard ▸ Finset.card_lt_card hgs
      obtain ⟨k, hk, hkm, hke, hks⟩ := ih (interiorFractions g).card hlt g hg hgm rfl
      exact ⟨k, hk, hkm, hke.trans hge, hks⟩


omit [DecidableEq I] in
/-- All the nonsplit fractions in a saturated point are exactly zero or one. -/
theorem exists_split [Nonempty I] (f : I → ℝ) (hf : UnitFractions f)
    (hc : (interiorFractions f).card ≤ 1) :
    ∃ i : I, ∀ j, j ≠ i → f j = 0 ∨ f j = 1 := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  refine ⟨i, fun j hj => ?_⟩
  by_contra! hn
  have hj' := hf j
  have hm : j ∈ interiorFractions f :=
    interior_iff.mpr ⟨lt_of_le_of_ne hj'.1 (Ne.symm hn.1), lt_of_le_of_ne hj'.2 hn.2⟩
  exact hj (Finset.mem_singleton.mp (hi hm))

section EdgePartition

variable [LinearOrder V]

/-- The label order is `{u}`, `{v}`, `N(u) ∖ {v}`, `N(v) ∖ {u}`, residual. -/
def edgeLabel (edges : Finset (V × V)) (u v x : V) : Option (Fin 4) :=
  if x = u then some 0 else if x = v then some 1 else
    if Adj edges u x then some 2 else if Adj edges v x then some 3 else none

omit [Fintype V] in
/-- Exact descriptions of all five edge blocks. -/
theorem edgeLabel_spec (edges : Finset (V × V)) (hO : Ordered edges)
    (hT : TriangleFree edges) {u v : V} (he : Adj edges u v) (x : V) :
    (edgeLabel edges u v x = some 0 ↔ x = u) ∧
    (edgeLabel edges u v x = some 1 ↔ x = v) ∧
    (edgeLabel edges u v x = some 2 ↔ Adj edges u x ∧ x ≠ v) ∧
    (edgeLabel edges u v x = some 3 ↔ Adj edges v x ∧ x ≠ u) ∧
    (edgeLabel edges u v x = none ↔ ¬ Adj edges u x ∧ ¬ Adj edges v x) := by
  have huv : u ≠ v := adj_ne hO he
  have hvu : Adj edges v u := (adj_symm edges u v).mp he
  have hn (x : V) : ¬ Adj edges x x := fun h => adj_ne hO h rfl
  by_cases hxu : x = u
  · subst x
    simp [edgeLabel, huv, hvu, hn]
  · by_cases hxv : x = v
    · subst x
      simp [edgeLabel, huv.symm, he, hn]
    · by_cases hux : Adj edges u x
      · have hvx : ¬ Adj edges v x := fun h => hT u v x he hux h
        simp [edgeLabel, hxu, hxv, hux, hvx]
      · by_cases hvx : Adj edges v x
        · simp [edgeLabel, hxu, hxv, hux, hvx]
        · simp [edgeLabel, hxu, hxv, hux, hvx]

omit [Fintype V] in
/-- All four nonresidual edge blocks are independent in a triangle-free graph. -/
theorem edgeLabel_independent (edges : Finset (V × V)) (hO : Ordered edges)
    (hT : TriangleFree edges) {u v : V} (he : Adj edges u v) :
    IndependentBlocks edges (edgeLabel edges u v) := by
  intro e he' i h
  have hAdj : Adj edges e.1 e.2 := by
    unfold Adj
    rwa [Transfer.ordered_of_lt (hO e he')]
  have h1 := edgeLabel_spec edges hO hT he e.1
  have h2 := edgeLabel_spec edges hO hT he e.2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact adj_ne hO hAdj ((h1.1.mp h.1).trans (h2.1.mp h.2).symm)
  · exact adj_ne hO hAdj ((h1.2.1.mp h.1).trans (h2.2.1.mp h.2).symm)
  · exact hT u e.1 e.2 (h1.2.2.1.mp h.1).1 (h2.2.2.1.mp h.2).1 hAdj
  · exact hT v e.1 e.2 (h1.2.2.2.1.mp h.1).1 (h2.2.2.2.1.mp h.2).1 hAdj

/-- For a five-block half based on an edge, a saturated half of the same form
has no greater energy and keeps the original residual fraction. -/
theorem edge_half_saturation (edges : Finset (V × V)) (hO : Ordered edges)
    (hT : TriangleFree edges) {u v : V} (he : Adj edges u v)
    (w : V → ℝ) (f : Fin 4 → ℝ) (r : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : UnitFractions f) (hr : 0 ≤ r ∧ r ≤ 1)
    (hhalf : Feasible w (lift (edgeLabel edges u v) w f r) (1 / 2)) :
    ∃ g, UnitFractions g ∧ Feasible w (lift (edgeLabel edges u v) w g r) (1 / 2) ∧
      energy edges (lift (edgeLabel edges u v) w g r) ≤
        energy edges (lift (edgeLabel edges u v) w f r) ∧
      (interiorFractions g).card ≤ 1 :=
  saturate_blocks edges (edgeLabel edges u v) w f r (1 / 2) hw hf hr hhalf
    (edgeLabel_independent edges hO hT he)

end EdgePartition

end Erdos128Research.Clebsch.FiveBlock
