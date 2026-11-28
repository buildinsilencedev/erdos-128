import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Lattice.Fold
import clebsch.MassTransfer

open scoped BigOperators Topology
open Filter

namespace Erdos128.WeightedAscent

variable {V : Type*} [Fintype V]

abbrev Vec (V : Type*) := V → ℝ

def Probability (w : Vec V) : Prop := (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1

abbrev Half (w : Vec V) (s : Vec V) : Prop :=
  Erdos128Research.Clebsch.Feasible w s (1 / 2)

def dot (x y : Vec V) : ℝ := ∑ v, x v * y v

noncomputable def adj (G : SimpleGraph V) (i j : V) : ℝ :=
  open Classical in if G.Adj i j then 1 else 0

noncomputable def degree (G : SimpleGraph V) (s : Vec V) (v : V) : ℝ :=
  ∑ u, adj G v u * s u

/-- The double sum counts each unordered edge twice. -/
noncomputable def energy (G : SimpleGraph V) (s : Vec V) : ℝ :=
  dot s (degree G s) / 2

def halves (w : Vec V) : Set (Vec V) := {s | Half w s}

noncomputable def beta (G : SimpleGraph V) (w : Vec V) : ℝ :=
  sInf (energy G '' halves w)

def perturb (w z : Vec V) (t : ℝ) : Vec V := fun v => w v + t * (w v - z v)

omit [Fintype V] in
private theorem adj_symm (G : SimpleGraph V) (i j : V) : adj G i j = adj G j i := by
  classical
  simp only [adj]
  rw [G.adj_comm]

omit [Fintype V] in
private theorem adj_self (G : SimpleGraph V) (i : V) : adj G i i = 0 := by
  classical
  simp [adj]

omit [Fintype V] in
private theorem adj_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ adj G i j := by
  classical
  unfold adj
  split <;> norm_num

private theorem dot_degree_comm (G : SimpleGraph V) (x y : Vec V) :
    dot x (degree G y) = dot y (degree G x) := by
  unfold dot degree
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [adj_symm G j i]
  ring

private theorem degree_line (G : SimpleGraph V) (s d : Vec V) (t : ℝ) (i : V) :
    degree G (fun v => s v + t * d v) i = degree G s i + t * degree G d i := by
  unfold degree
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem energy_line (G : SimpleGraph V) (s d : Vec V) (t : ℝ) :
    energy G (fun v => s v + t * d v) =
      energy G s + t * dot d (degree G s) + t ^ 2 * energy G d := by
  have h : dot (fun v => s v + t * d v) (degree G (fun v => s v + t * d v)) =
      dot s (degree G s) + t * dot s (degree G d) +
        t * dot d (degree G s) + t ^ 2 * dot d (degree G d) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, degree_line]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold energy
  rw [h, dot_degree_comm G s d]
  ring

private theorem continuous_degree (G : SimpleGraph V) (v : V) :
    Continuous (fun s : Vec V => degree G s v) := by
  unfold degree
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply u)

private theorem continuous_energy (G : SimpleGraph V) : Continuous (energy G) := by
  unfold energy dot
  exact (continuous_finsetSum _ fun v _ =>
    (continuous_apply v).mul (continuous_degree G v)).div_const 2

private theorem half_nonempty {w : Vec V} (hw : Probability w) :
    (halves w).Nonempty := by
  refine ⟨fun v => w v / 2, ⟨fun v => ⟨by linarith [hw.1 v], by linarith [hw.1 v]⟩, ?_⟩⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hw.2, one_mul]

private theorem isCompact_halves (w : Vec V) : IsCompact (halves w) := by
  have heq : halves w = Set.Icc (0 : Vec V) w ∩ {s | ∑ v, s v = (1 / 2 : ℝ)} := by
    ext s
    constructor
    · exact fun h => ⟨⟨fun v => (h.1 v).1, fun v => (h.1 v).2⟩, h.2⟩
    · exact fun h => ⟨fun v => ⟨h.1.1 v, h.1.2 v⟩, h.2⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun v _ =>
    continuous_apply v) continuous_const)

private theorem minimizer (G : SimpleGraph V) {w : Vec V} (hw : Probability w) :
    ∃ s, Half w s ∧ energy G s = beta G w ∧ ∀ y, Half w y → energy G s ≤ energy G y := by
  obtain ⟨s, hs, hmin⟩ := (isCompact_halves w).exists_isMinOn
    (half_nonempty hw) (continuous_energy G).continuousOn
  have hleast : IsLeast (energy G '' halves w) (energy G s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  exact ⟨s, hs, hleast.csInf_eq.symm, fun y hy => hmin hy⟩

noncomputable def orderedEdges (G : SimpleGraph V) : Finset (V × V) :=
  open Classical in Finset.univ.filter (fun e => G.Adj e.1 e.2)

private theorem energy_ordered (G : SimpleGraph V) (s : Vec V) :
    energy G s = Erdos128Research.Clebsch.energy (orderedEdges G) s / 2 := by
  classical
  unfold energy dot degree Erdos128Research.Clebsch.energy orderedEdges
  congr 1
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [adj, h]

/-- The product of the weights at the two endpoints of an unordered pair. -/
def edgeProduct (s : Vec V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => s i * s j, fun _ _ => mul_comm _ _⟩

/-- The energy counts the product on each unordered graph edge exactly once. -/
theorem energy_eq_unordered (G : SimpleGraph V) [Fintype G.edgeSet] (s : Vec V) :
    energy G s = ∑ e ∈ G.edgeFinset, edgeProduct s e := by
  classical
  have hdarts : (∑ d : G.Dart, edgeProduct s d.edge) =
      Erdos128Research.Clebsch.energy (orderedEdges G) s := by
    unfold Erdos128Research.Clebsch.energy
    refine Finset.sum_bij (fun d _ => d.toProd) ?_ ?_ ?_ ?_
    · exact fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · exact fun _ _ _ _ h => SimpleGraph.Dart.toProd_injective h
    · intro e he
      exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
    · intro d _
      rfl
  have hfiber : (∑ d : G.Dart, edgeProduct s d.edge) =
      2 * ∑ e ∈ G.edgeFinset, edgeProduct s e := by
    have hmaps : ∀ d : G.Dart, d ∈ Finset.univ → d.edge ∈ G.edgeFinset :=
      fun d _ => SimpleGraph.mem_edgeFinset.mpr d.edge_mem
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d => edgeProduct s d.edge),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    trans ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.edge = e), edgeProduct s e
    · exact Finset.sum_congr rfl (fun d hd => congrArg (edgeProduct s) (Finset.mem_filter.mp hd).2)
    · rw [Finset.sum_const, G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)]
      norm_num [nsmul_eq_mul]
  rw [energy_ordered, ← hdarts, hfiber]
  ring

private theorem saturate (G : SimpleGraph V) {w s : Vec V} (hs : Half w s) :
    ∃ y, Half w y ∧ energy G y ≤ energy G s ∧
      (Erdos128Research.Clebsch.interior w y).card ≤ 1 := by
  classical
  have hloop : ∀ e ∈ orderedEdges G, e.1 ≠ e.2 := by
    intro e he
    exact (Finset.mem_filter.mp he).2.ne
  obtain ⟨y, hy, hle, hc⟩ := Erdos128Research.Clebsch.saturate (orderedEdges G) hloop hs
  exact ⟨y, hy, by rw [energy_ordered, energy_ordered G s]; linarith, hc⟩

private noncomputable def unit (i : V) : Vec V :=
  open Classical in fun v => if v = i then 1 else 0

private theorem dot_unit (i : V) (s : Vec V) : dot (unit i) s = s i := by
  classical
  simp [dot, unit, ite_mul]

private theorem degree_unit (G : SimpleGraph V) (i j : V) :
    degree G (unit i) j = adj G j i := by
  classical
  simp [degree, unit, mul_ite]

private theorem exchange_energy (G : SimpleGraph V) (s : Vec V) (i j : V) (t : ℝ) :
    energy G (fun v => s v + t * (unit j v - unit i v)) =
      energy G s + t * (degree G s j - degree G s i) - t ^ 2 * adj G i j := by
  have hdot (a : Vec V) : dot (fun v => unit j v - unit i v) a = a j - a i := by
    rw [← dot_unit j a, ← dot_unit i a]
    simp [dot, sub_mul, Finset.sum_sub_distrib]
  have hdeg (k : V) :
      degree G (fun v => unit j v - unit i v) k = adj G k j - adj G k i := by
    rw [← degree_unit G j k, ← degree_unit G i k]
    simp [degree, mul_sub, Finset.sum_sub_distrib]
  have hquad : energy G (fun v => unit j v - unit i v) = -adj G i j := by
    rw [energy, hdot, hdeg, hdeg, adj_self, adj_self, adj_symm G j i]
    ring
  rw [energy_line, hdot, hquad]
  ring

private theorem exchange_feasible {w s : Vec V} (hs : Half w s) {i j : V} (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ s i) (hj : t ≤ w j - s j) :
    Half w (fun v => s v + t * (unit j v - unit i v)) := by
  classical
  constructor
  · intro v
    by_cases vi : v = i
    · subst v
      simp only [unit, hij, ite_false, ite_true, zero_sub, mul_neg, mul_one]
      constructor <;> linarith [(hs.1 i).2]
    by_cases vj : v = j
    · subst v
      simp only [unit, vi, ite_false, ite_true, sub_zero, mul_one]
      constructor <;> linarith [(hs.1 j).1]
    simpa [unit, vi, vj] using hs.1 v
  · change ∑ v, (s v + t * (unit j v - unit i v)) = 1 / 2
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, unit, hs.2]

private theorem transfer_price (G : SimpleGraph V) {w s : Vec V}
    (hs : Half w s) (hmin : ∀ y, Half w y → energy G s ≤ energy G y)
    {i j : V} (hi : 0 < s i) (hj : s j < w j) :
    degree G s i ≤ degree G s j := by
  by_cases hij : i = j
  · simp [hij]
  let t := min (s i) (w j - s j)
  have ht : 0 < t := lt_min hi (sub_pos.mpr hj)
  have h := hmin _ (exchange_feasible hs hij ht.le (min_le_left _ _) (min_le_right _ _))
  rw [exchange_energy] at h
  by_contra! hlt
  have hprod := mul_pos ht (sub_pos.mpr hlt)
  have hnon := mul_nonneg (sq_nonneg t) (adj_nonneg G i j)
  linarith [show t * (degree G s j - degree G s i) =
    -(t * (degree G s i - degree G s j)) by ring]


private theorem prices (G : SimpleGraph V) {w s : Vec V} (hw : Probability w)
    (hs : Half w s) (hβ : 0 < energy G s)
    (hmin : ∀ y, Half w y → energy G s ≤ energy G y) :
    ∃ price : ℝ, ∃ p : Vec V,
      (∀ v, p v = max (price - degree G s v) 0) ∧
      (∀ v, degree G s v < price → s v = w v) ∧
      (∀ v, price < degree G s v → s v = 0) ∧
      dot w p = price / 2 - 2 * energy G s ∧ 0 < dot w p := by
  classical
  let avail := Finset.univ.filter (fun v => s v < w v)
  have hav : avail.Nonempty := by
    by_contra h
    have heq : ∀ v, s v = w v := by
      intro v
      exact le_antisymm (hs.1 v).2 (le_of_not_gt fun hv =>
        h ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => heq v)
    linarith [hs.2, hw.2]
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image avail (degree G s) hav
  let price := degree G s j
  let p : Vec V := fun v => max (price - degree G s v) 0
  have hjcap : s j < w j := (Finset.mem_filter.mp hj).2
  have hfull : ∀ v, degree G s v < price → s v = w v := by
    intro v hv
    exact le_antisymm (hs.1 v).2 (le_of_not_gt fun ha =>
      (not_lt_of_ge (hjmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))) hv)
  have hocc : ∀ v, 0 < s v → degree G s v ≤ price :=
    fun v hv => transfer_price G hs hmin hv hjcap
  have hempty : ∀ v, price < degree G s v → s v = 0 := by
    intro v hv
    exact le_antisymm (le_of_not_gt fun hp => (not_lt_of_ge (hocc v hp)) hv) (hs.1 v).1
  have hp (v : V) : 0 ≤ p v := le_max_right _ _
  have hws : ∀ v, w v * p v = s v * p v := by
    intro v
    by_cases hv : degree G s v < price
    · rw [hfull v hv]
    · have he : p v = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hv))
      simp [he]
  have hterm (v : V) : s v * p v = price * s v - s v * degree G s v := by
    by_cases hv : 0 < s v
    · have he : p v = price - degree G s v := max_eq_left (sub_nonneg.mpr (hocc v hv))
      rw [he]
      ring
    · have he : s v = 0 := le_antisymm (le_of_not_gt hv) (hs.1 v).1
      simp [he]
  have hid : dot w p = price / 2 - 2 * energy G s := by
    unfold energy dot
    simp only [hws, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hs.2]
    ring
  refine ⟨price, p, fun _ => rfl, hfull, hempty, hid, ?_⟩
  -- A zero total price would give an equal-price adjacent exchange.
  by_contra! hn
  have hwterm (v : V) : 0 ≤ w v * p v := mul_nonneg (hw.1 v) (hp v)
  have hzero : dot w p = 0 := le_antisymm hn (Finset.sum_nonneg fun v _ => hwterm v)
  have hpzero (v : V) (hv : 0 < s v) : p v = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hwterm v)).mp hzero v
      (Finset.mem_univ v)
    exact (mul_eq_zero.mp h).resolve_left (hv.trans_le (hs.1 v).2).ne'
  have heq (v : V) (hv : 0 < s v) : degree G s v = price := by
    apply le_antisymm (hocc v hv)
    have h : price - degree G s v ≤ p v := le_max_left _ _
    rw [hpzero v hv] at h
    linarith
  have hprice : 0 < price := by linarith
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg (adj_nonneg G j i) (hs.1 i).1)).mp hprice
  have his : 0 < s i := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (adj_nonneg G j i) h)) hi
  have hij : G.Adj i j := by
    have hji : G.Adj j i := by
      by_contra h
      simp [adj, h] at hi
    exact hji.symm
  let t := min (s i) (w j - s j)
  have ht : 0 < t := lt_min his (sub_pos.mpr hjcap)
  have h := hmin _ (exchange_feasible hs hij.ne ht.le (min_le_left _ _) (min_le_right _ _))
  rw [exchange_energy, heq i his] at h
  have ha : adj G i j = 1 := by simp [adj, hij]
  rw [ha] at h
  change energy G s ≤ energy G s + t * (price - price) - t ^ 2 * 1 at h
  nlinarith [sq_pos_of_pos ht]

private theorem affine_gain (G : SimpleGraph V) {w z s d : Vec V}
    (hw : Probability w) (hz : Probability z) (hs : Half w s)
    (hmin : ∀ y, Half w y → energy G s ≤ energy G y)
    (hβ : 0 < energy G s) (hzs : dot z (degree G s) ≤ 4 * energy G s) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Half (perturb w z t) (fun v => s v + t * d v) →
      energy G s < energy G (fun v => s v + t * d v) := by
  obtain ⟨price, p, hp, hfull, hempty, hid, hpos⟩ := prices G hw hs hβ hmin
  have hzp : price - dot z (degree G s) ≤ dot z p := by
    calc
      price - dot z (degree G s) = ∑ v, z v * (price - degree G s v) := by
        simp [dot, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz.2]
      _ ≤ dot z p := Finset.sum_le_sum fun v _ => by
        rw [hp]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hz.1 v)
  have hgain : 0 < dot z p - dot w p := by linarith
  have hc : Continuous (fun t : ℝ => dot z p - dot w p + t * energy G d) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < dot z p - dot w p + t * energy G d :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using hgain))
  filter_upwards [hnear] with t htgain ht hy
  have hmass : ∑ v, d v = 0 := by
    have h := hy.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs.2, add_eq_left] at h
    exact (mul_eq_zero.mp h).resolve_left ht.ne'
  have hterm (v : V) : (z v - w v) * p v ≤ d v * (degree G s v - price) := by
    by_cases hv : degree G s v < price
    · have hcap := (hy.1 v).2
      change s v + t * d v ≤ w v + t * (w v - z v) at hcap
      rw [hfull v hv] at hcap
      have hd : d v ≤ w v - z v := le_of_mul_le_mul_left (by linarith) ht
      rw [hp, max_eq_left (sub_nonneg.mpr hv.le)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hv.le)]
    · rw [hp, max_eq_right (sub_nonpos.mpr (le_of_not_gt hv)), mul_zero]
      by_cases hv' : price < degree G s v
      · have hnn := (hy.1 v).1
        change 0 ≤ s v + t * d v at hnn
        rw [hempty v hv', zero_add] at hnn
        exact mul_nonneg (nonneg_of_mul_nonneg_right hnn ht) (sub_nonneg.mpr hv'.le)
      · have he := le_antisymm (le_of_not_gt hv') (le_of_not_gt hv)
        rw [he, sub_self, mul_zero]
  have hslope : dot z p - dot w p ≤ dot d (degree G s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
    simpa only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass,
      zero_mul, sub_zero, dot] using h
  have hlinear := mul_le_mul_of_nonneg_left hslope ht.le
  have hpositive := mul_pos ht htgain
  rw [energy_line]
  nlinarith only [hlinear, hpositive]


private noncomputable def pattern (k : V) (b : V → Bool) (w : Vec V) : Vec V :=
  open Classical in fun v =>
    if v = k then 1 / 2 - ∑ i ∈ Finset.univ.erase k, (if b i then w i else 0)
    else if b v then w v else 0

private theorem pattern_perturb (k : V) (b : V → Bool) (w z : Vec V) (t : ℝ) :
    pattern k b (perturb w z t) =
      fun v => pattern k b w v + t * (pattern k b w v - pattern k b z v) := by
  classical
  have h (i : V) : (if b i then perturb w z t i else 0) =
      (if b i then w i else 0) + t * ((if b i then w i else 0) - (if b i then z i else 0)) := by
    cases b i <;> simp [perturb, *]
  funext v
  by_cases hv : v = k
  · simp only [pattern, hv, ite_true, h, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring
  · simp only [pattern, hv, ite_false, h]

private theorem exists_pattern [Nonempty V] {w s : Vec V} (hs : Half w s)
    (hc : (Erdos128Research.Clebsch.interior w s).card ≤ 1) :
    ∃ k b, s = pattern k b w := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : V, ∀ i ∈ Erdos128Research.Clebsch.interior w s, i = k := by
    by_cases h : (Erdos128Research.Clebsch.interior w s).Nonempty
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun i hi => Finset.card_le_one.mp hc i hi k hk⟩
    · exact ⟨Classical.arbitrary V, fun i hi => (h ⟨i, hi⟩).elim⟩
  let b : V → Bool := fun i => decide (s i = w i)
  have hother (i : V) (hi : i ≠ k) : s i = if b i then w i else 0 := by
    by_cases he : s i = w i
    · simp [b, he]
    · have hzero : s i = 0 := by
        apply le_antisymm _ (hs.1 i).1
        by_contra! hpos
        exact hi (hk i (by
          simp [Erdos128Research.Clebsch.interior, hpos, lt_of_le_of_ne (hs.1 i).2 he]))
      simpa [b, he] using hzero
  refine ⟨k, b, ?_⟩
  funext i
  by_cases hi : i = k
  · subst i
    simp only [pattern, ite_true]
    have h := Finset.sum_erase_add Finset.univ s (Finset.mem_univ k)
    rw [hs.2] at h
    rw [← Finset.sum_congr rfl (fun v hv => hother v (Finset.mem_erase.mp hv).1)]
    linarith
  · simpa only [pattern, hi, ite_false] using hother i hi

private theorem isClosed_feasible_line (w z s d : Vec V) :
    IsClosed {t : ℝ | Half (perturb w z t) (fun v => s v + t * d v)} := by
  let x : ℝ → V → ℝ := fun t v => s v + t * d v
  have hx (v : V) : Continuous (fun t => x t v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hw (v : V) : Continuous (fun t => perturb w z t v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have heq : {t : ℝ | Half (perturb w z t) (fun v => x t v)} =
      (⋂ v : V, {t | 0 ≤ x t v} ∩ {t | x t v ≤ perturb w z t v}) ∩
        {t | ∑ v, x t v = (1 / 2 : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [heq]
  exact (isClosed_iInter fun v => (isClosed_le continuous_const (hx v)).inter
    (isClosed_le (hx v) (hw v))).inter
      (isClosed_eq (continuous_finsetSum _ fun v _ => hx v) continuous_const)

private theorem pattern_gain (G : SimpleGraph V) {w z : Vec V}
    (hw : Probability w) (hz : Probability z) (hβ : 0 < beta G w)
    (hcert : ∀ y, Half w y → dot z (degree G y) ≤ 4 * beta G w)
    (k : V) (b : V → Bool) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Half (perturb w z t) (pattern k b (perturb w z t)) →
        beta G w < energy G (pattern k b (perturb w z t)) := by
  let s := pattern k b w
  let d : Vec V := fun v => s v - pattern k b z v
  simp only [pattern_perturb]
  change ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Half (perturb w z t) (fun v => s v + t * d v) →
    beta G w < energy G (fun v => s v + t * d v)
  -- At the endpoint the pattern is optimal, already above beta, or infeasible.
  by_cases hs : Half w s
  · obtain ⟨y, _, hy, hmin⟩ := minimizer G hw
    have hsge : beta G w ≤ energy G s := hy ▸ hmin s hs
    rcases hsge.lt_or_eq with hlt | he
    · have hcont : Continuous (fun t : ℝ => energy G (fun v => s v + t * d v)) :=
        (continuous_energy G).comp (continuous_pi fun _ =>
          continuous_const.add (continuous_id.mul continuous_const))
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, beta G w < energy G (fun v => s v + t * d v) :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hlt))
      exact hnear.mono (fun _ h _ _ => h)
    · rw [he] at hβ hcert ⊢
      exact affine_gain G hw hz hs (fun x hx => by rw [← he, ← hy]; exact hmin x hx) hβ (hcert s hs)
  · have hn : (0 : ℝ) ∈ {t : ℝ | Half (perturb w z t) (fun v => s v + t * d v)}ᶜ := by
      have hzero : perturb w z 0 = w := by funext v; simp [perturb]
      simpa [hzero] using hs
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, t ∈ {t : ℝ | Half (perturb w z t) (fun v => s v + t * d v)}ᶜ :=
      (isClosed_feasible_line w z s d).isOpen_compl.mem_nhds hn
    exact hnear.mono (fun _ hn _ hm => (hn hm).elim)

private theorem perturb_probability (w z : Vec V) (t : ℝ)
    (hw : Probability w) (hz : Probability z) (ht : ∀ v, 0 ≤ perturb w z t v) :
    Probability (perturb w z t) := by
  refine ⟨ht, ?_⟩
  simp [perturb, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2, hz.2]

/-- Every probability certificate below the four-beta threshold gives strict ascent. -/
theorem ascent_of_certificate (G : SimpleGraph V) {w z : Vec V}
    (hw : Probability w) (hwpos : ∀ v, 0 < w v) (hz : Probability z)
    (hβ : 0 < beta G w)
    (hcert : ∀ y, Half w y → dot z (degree G y) ≤ 4 * beta G w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      Probability (perturb w z t) ∧ beta G w < beta G (perturb w z t) := by
  classical
  have : Nonempty V := by
    by_contra! h
    simpa using hw.2
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ v, 0 < perturb w z t v := by
    apply Filter.eventually_all.mpr
    intro v
    have hc : Continuous (fun t => perturb w z t v) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [perturb] using hwpos v))
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ p : V × (V → Bool), 0 < t →
      Half (perturb w z t) (pattern p.1 p.2 (perturb w z t)) →
      beta G w < energy G (pattern p.1 p.2 (perturb w z t)) :=
    Filter.eventually_all.mpr fun p => pattern_gain G hw hz hβ hcert p.1 p.2
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
      Probability (perturb w z t) ∧ beta G w < beta G (perturb w z t) := by
    filter_upwards [hpos, hall] with t hpos hall ht
    have hwt := perturb_probability w z t hw hz (fun v => (hpos v).le)
    refine ⟨hwt, ?_⟩
    obtain ⟨s, hs, he, _⟩ := minimizer G hwt
    obtain ⟨y, hy, hle, hc⟩ := saturate G hs
    obtain ⟨k, b, rfl⟩ := exists_pattern hy hc
    rw [← he]
    exact (hall (k, b) ht hy).trans_le hle
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hnear
  exact ⟨ε, hε, fun t ht hlt => h (by simpa [Real.dist_eq, abs_of_pos ht] using hlt) ht⟩


noncomputable def minDegree [Nonempty V] (G : SimpleGraph V) (s : Vec V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (degree G s)

noncomputable def T [Nonempty V] (G : SimpleGraph V) (w : Vec V) : ℝ :=
  sSup (minDegree G '' halves w)

noncomputable def dualValue (G : SimpleGraph V) (w z : Vec V) : ℝ :=
  sSup ((fun y => dot z (degree G y)) '' halves w)

private theorem continuous_minDegree [Nonempty V] (G : SimpleGraph V) :
    Continuous (minDegree G) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun v _ => continuous_degree G v)

private theorem max_value {w : Vec V} (hw : Probability w) {f : Vec V → ℝ} (hf : Continuous f) :
    ∃ s, Half w s ∧ f s = sSup (f '' halves w) ∧ ∀ y, Half w y → f y ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := (isCompact_halves w).exists_isMaxOn (half_nonempty hw) hf.continuousOn
  have h : IsGreatest (f '' halves w) (f s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact ⟨s, hs, h.csSup_eq.symm, fun y hy => hmax hy⟩

private theorem continuous_payoff (G : SimpleGraph V) (z : Vec V) :
    Continuous (fun y => dot z (degree G y)) :=
  continuous_finsetSum _ fun v _ => continuous_const.mul (continuous_degree G v)

private theorem convex_halves (w : Vec V) : Convex ℝ (halves w) := by
  intro x hx y hy a b ha hb hab
  change Half w (a • x + b • y)
  have hx' : Half w x := hx
  have hy' : Half w y := hy
  constructor
  · intro v
    change 0 ≤ a * x v + b * y v ∧ a * x v + b * y v ≤ w v
    refine ⟨add_nonneg (mul_nonneg ha (hx'.1 v).1) (mul_nonneg hb (hy'.1 v).1), ?_⟩
    calc
      _ ≤ a * w v + b * w v := add_le_add
        (mul_le_mul_of_nonneg_left (hx'.1 v).2 ha) (mul_le_mul_of_nonneg_left (hy'.1 v).2 hb)
      _ = w v := by rw [← add_mul, hab, one_mul]
  · change ∑ v, (a * x v + b * y v) = (1 / 2 : ℝ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx'.2, hy'.2, ← add_mul, hab, one_mul]

private noncomputable def degreeLinear (G : SimpleGraph V) : Vec V →ₗ[ℝ] Vec V where
  toFun := degree G
  map_add' x y := by
    ext v
    simp [degree, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext v
    simp only [degree, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Separating the feasible degree vectors from the open upper orthant gives a
normalized nonnegative linear functional. -/
private theorem certificate_of_no_strict_half (G : SimpleGraph V) {w : Vec V} (hw : Probability w)
    (c : ℝ) (h : ¬ ∃ y, Half w y ∧ ∀ v, c < degree G y v) :
    ∃ z, Probability z ∧ ∀ y, Half w y → dot z (degree G y) ≤ c := by
  classical
  let A : Set (Vec V) := {a | ∀ v, c < a v}
  let B := degree G '' halves w
  have hAc : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change ∀ v, c < a * x v + b * y v
    intro v
    have hxv : c < x v := hx v
    have hyv : c < y v := hy v
    rcases ha.eq_or_lt with rfl | ha
    · simp only [zero_add] at hab
      simpa [hab] using hyv
    · have h₁ := mul_lt_mul_of_pos_left hxv ha
      have h₂ := mul_le_mul_of_nonneg_left hyv.le hb
      linarith [congrArg (fun k : ℝ => k * c) hab]
  have hAo : IsOpen A := by
    have heq : A = ⋂ v : V, (fun a : Vec V => a v) ⁻¹' Set.Ioi c := by
      ext a
      simp [A]
    rw [heq]
    exact isOpen_iInter_of_finite fun v => isOpen_Ioi.preimage (continuous_apply v)
  have hBc : Convex ℝ B := (convex_halves w).linear_image (degreeLinear G)
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro a ha ⟨y, hy, rfl⟩
    exact h ⟨y, hy, ha⟩
  obtain ⟨f, u, hA, hB⟩ := geometric_hahn_banach_open hAc hAo hBc hAB
  let a₀ : Vec V := fun _ => c
  let a₁ : Vec V := fun _ => c + 1
  have ha₁ : a₁ ∈ A := fun _ => by dsimp [a₁]; linarith
  have hf0 : f a₀ ≤ u := by
    let g : ℝ → Vec V := fun t v => c + t
    have hc : Continuous g := continuous_pi fun _ => continuous_const.add continuous_id
    have hl : Tendsto (fun t => f (g t)) (𝓝[>] (0 : ℝ)) (𝓝 (f a₀)) := by
      have he : g 0 = a₀ := by funext v; simp [g, a₀]
      rw [← he]
      exact (f.continuous.comp hc).continuousAt.continuousWithinAt
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply (hA (g t) ?_).le
    intro v
    have ht' : 0 < t := ht
    dsimp [g]
    linarith
  let q : Vec V := fun v => -(f (unit v))
  have hq (v : V) : 0 ≤ q v := by
    by_contra! hn
    have hf : 0 < f (unit v) := by simpa [q, neg_neg] using neg_pos.mpr hn
    let r := max 0 ((u - f a₁) / f (unit v)) + 1
    have hr : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) ((u - f a₁) / f (unit v))]
    have hr' : (u - f a₁) / f (unit v) < r := by
      dsimp [r]
      linarith [le_max_right (0 : ℝ) ((u - f a₁) / f (unit v))]
    have hm : a₁ + r • unit v ∈ A := by
      intro i
      change c < c + 1 + r * unit v i
      have hn : 0 ≤ unit v i := by by_cases hi : i = v <;> simp [unit, hi]
      linarith [mul_nonneg hr hn]
    have hh := hA _ hm
    rw [map_add, map_smul, smul_eq_mul] at hh
    have ht := (div_lt_iff₀ hf).mp hr'
    nlinarith
  have hrep (x : Vec V) : dot q x = -(f x) := by
    have hx : (∑ v, x v • unit v) = x := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit, mul_ite, mul_one, mul_zero]
      simp
    calc
      dot q x = -(∑ v, x v * f (unit v)) := by
        simp only [dot, q, neg_mul, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = -(f x) := by
        congr 1
        calc
          (∑ v, x v * f (unit v)) = f (∑ v, x v • unit v) := by
            rw [map_sum]
            simp [map_smul, smul_eq_mul]
          _ = f x := congrArg (fun y => f y) hx
  let m : ℝ := ∑ v, q v
  have hm : 0 < m := by
    by_contra! hh
    have hzero : m = 0 := le_antisymm hh (Finset.sum_nonneg fun v _ => hq v)
    have hq0 (v : V) : q v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hq v)).mp hzero v (Finset.mem_univ v)
    have hfz (x : Vec V) : f x = 0 := by
      have he := hrep x
      simp [dot, hq0] at he
      linarith
    obtain ⟨y, hy⟩ := half_nonempty hw
    have ha := hA a₁ ha₁
    have hb := hB (degree G y) ⟨y, hy, rfl⟩
    rw [hfz] at ha hb
    linarith
  let z : Vec V := fun v => q v / m
  refine ⟨z, ⟨fun v => div_nonneg (hq v) hm.le, ?_⟩, ?_⟩
  · change ∑ v, q v / m = 1
    rw [← Finset.sum_div, div_self hm.ne']
  · intro y hy
    have hb := hB (degree G y) ⟨y, hy, rfl⟩
    have hcap : dot q (degree G y) ≤ dot q a₀ := by rw [hrep, hrep]; linarith
    have hs : dot q a₀ = m * c := by simp [dot, a₀, m, Finset.sum_mul]
    have hz : dot z (degree G y) = dot q (degree G y) / m := by
      unfold dot
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [z]
      ring
    rw [hz, div_le_iff₀ hm, mul_comm, ← hs]
    exact hcap

/-- Finite minimax, with attainment of the probability dual. -/
theorem primal_dual [Nonempty V] (G : SimpleGraph V) {w : Vec V} (hw : Probability w) :
    IsLeast (dualValue G w '' {z | Probability z}) (T G w) := by
  obtain ⟨s, hs, hsval, hsmax⟩ := max_value hw (continuous_minDegree G)
  change minDegree G s = T G w at hsval
  have hnone : ¬ ∃ y, Half w y ∧ ∀ v, T G w < degree G y v := by
    rintro ⟨y, hy, hyall⟩
    have ht : T G w < minDegree G y := by
      rw [minDegree, Finset.lt_inf'_iff]
      exact fun v _ => hyall v
    exact (not_lt_of_ge ((hsmax y hy).trans_eq hsval)) ht
  obtain ⟨z, hz, hzcert⟩ := certificate_of_no_strict_half G hw (T G w) hnone
  have hweak (a : Vec V) (ha : Probability a) : T G w ≤ dualValue G w a := by
    obtain ⟨y, _, hyval, hymax⟩ := max_value hw (continuous_payoff G a)
    change dot a (degree G y) = dualValue G w a at hyval
    rw [← hyval]
    apply le_trans _ (hymax s hs)
    calc
      T G w = ∑ v, a v * minDegree G s := by rw [← hsval, ← Finset.sum_mul, ha.2, one_mul]
      _ ≤ dot a (degree G s) := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ v)) (ha.1 v)
  refine ⟨⟨z, hz, le_antisymm ?_ (hweak z hz)⟩, ?_⟩
  · obtain ⟨y, hy, hyval, _⟩ := max_value hw (continuous_payoff G z)
    change dot z (degree G y) = dualValue G w z at hyval
    rw [← hyval]
    exact hzcert y hy
  · rintro _ ⟨a, ha, rfl⟩
    exact hweak a ha

/-- Every optimal probability dual gives ascent when the primal value is at most four beta. -/
theorem ascent_of_optimal_dual [Nonempty V] (G : SimpleGraph V) {w z : Vec V}
    (hw : Probability w) (hwpos : ∀ v, 0 < w v) (hz : Probability z)
    (hβ : 0 < beta G w) (hT : T G w ≤ 4 * beta G w) (hdual : dualValue G w z = T G w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      Probability (perturb w z t) ∧ beta G w < beta G (perturb w z t) := by
  obtain ⟨s, _, hsval, hsmax⟩ := max_value hw (continuous_payoff G z)
  refine ascent_of_certificate G hw hwpos hz hβ fun y hy => ?_
  exact ((hsmax y hy).trans_eq (hsval.trans hdual)).trans hT

/-- The primal bound ensures dual attainment and strict ascent for every minimizer
of the dual objective on the probability simplex. -/
theorem ascent_of_primal_bound [Nonempty V] (G : SimpleGraph V) {w : Vec V}
    (hw : Probability w) (hwpos : ∀ v, 0 < w v) (hβ : 0 < beta G w)
    (hT : T G w ≤ 4 * beta G w) :
    (∃ z, Probability z ∧ dualValue G w z = T G w) ∧
    ∀ z, Probability z → IsMinOn (dualValue G w) {x | Probability x} z →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
        Probability (perturb w z t) ∧ beta G w < beta G (perturb w z t) := by
  have hp := primal_dual G hw
  obtain ⟨q, hq, hqeq⟩ := hp.1
  refine ⟨⟨q, hq, hqeq⟩, fun z hz hmin => ?_⟩
  have hle : dualValue G w z ≤ dualValue G w q := hmin hq
  have hge : T G w ≤ dualValue G w z := hp.2 ⟨z, hz, rfl⟩
  exact ascent_of_optimal_dual G hw hwpos hz hβ hT (le_antisymm (hle.trans_eq hqeq) hge)

/-- A positive interior local maximum on the probability simplex admits one half
whose degrees are simultaneously above four beta. -/
theorem covering_half_of_local_max [Nonempty V] (G : SimpleGraph V) {w : Vec V}
    (hw : Probability w) (hwpos : ∀ v, 0 < w v) (hβ : 0 < beta G w)
    (hmax : IsLocalMaxOn (beta G) {x | Probability x} w) :
    ∃ y, Half w y ∧ ∀ v, 4 * beta G w < degree G y v := by
  obtain ⟨s, hs, hsval, _⟩ := max_value hw (continuous_minDegree G)
  by_cases hT : 4 * beta G w < T G w
  · exact ⟨s, hs, fun v => (hT.trans_eq hsval.symm).trans_le
      (Finset.inf'_le _ (Finset.mem_univ v))⟩
  · obtain ⟨z, hz, hdual⟩ := (primal_dual G hw).1
    obtain ⟨ε, hε, hgain⟩ :=
      ascent_of_optimal_dual G hw hwpos hz hβ (le_of_not_gt hT) hdual
    have he : perturb w z 0 = w := by funext v; simp [perturb]
    have hc : Continuous (perturb w z) := continuous_pi fun v =>
      continuous_const.add (continuous_id.mul continuous_const)
    have hl : Tendsto (perturb w z) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have h : Tendsto (perturb w z) (𝓝[>] (0 : ℝ)) (𝓝 (perturb w z 0)) :=
        hc.continuousAt.continuousWithinAt
      simpa only [he] using h
    have hprob : ∀ᶠ t : ℝ in 𝓝[>] 0, perturb w z t ∈ {x | Probability x} := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with t ht htε
      exact (hgain t ht htε).1
    have hlim : Tendsto (perturb w z) (𝓝[>] (0 : ℝ)) (𝓝[{x | Probability x}] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, hprob⟩
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, beta G (perturb w z t) ≤ beta G w :=
      hlim.eventually hmax
    have hfalse : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hle, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)]
        with t hle ht htε
      exact (not_lt_of_ge hle) (hgain t ht htε).2
    exact hfalse.exists.choose_spec.elim

end Erdos128.WeightedAscent
