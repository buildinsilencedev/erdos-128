import clebsch.IndependentReservoirTrim

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.ResidualVarianceRoot

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- Excess of the sum of residual degrees of the neighbors over the
residual edge density per vertex times the root degree. -/
noncomputable def excess (G : Finset (V × V)) (R : Finset V) (w : V) : ℝ :=
  cross G R (R.filter fun x => Adj G w x) -
    ((inducedEdges G R).card / (R.card : ℝ)) * degreeInto G R w

private theorem residual_handshake (G : Finset (V × V)) (hG : Ordered G) (R : Finset V) :
    (∑ w ∈ R, degreeInto G R w) = 2 * ((inducedEdges G R).card : ℝ) := by
  have hs : selection R R ∅ 0 = fun v => 2 * indicator R v := by
    funext v
    simp [selection]
    ring
  have he : energy G (fun v => 2 * indicator R v) = 4 * inside G R := by
    simp only [inside,energy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hh := selection_energy G hG R R ∅ 0
  rw [hs,he] at hh
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  rw [SmallOrderGreedy.inside_card] at hh
  change cross G R R = _
  linarith only [hh]

omit [Fintype V] in
private theorem sum_residual_neighbor_degrees (G : Finset (V × V)) (R : Finset V) :
    (∑ w ∈ R, cross G R (R.filter fun x => Adj G w x)) =
      ∑ w ∈ R, degreeInto G R w ^ 2 := by
  unfold cross
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [show ∀ w, (if Adj G w x then degreeInto G R x else 0) =
      edgeIndicator G x w * degreeInto G R x by
    intro w
    simp only [adj_symm G w x]
    by_cases h : Adj G x w <;> simp [edgeIndicator,h]]
  rw [← Finset.sum_mul, ← degreeInto, pow_two]

/-- A residual root attaining a quantitative variance correction. Neither
the moment argument nor the bound on the root's degree assumes triangle-freeness. -/
theorem exists_root (G : Finset (V × V)) (hG : Ordered G) (R : Finset V)
    (hR : R.Nonempty) :
    ∃ w ∈ R,
      2 * ((inducedEdges G R).card : ℝ)^2 / (R.card : ℝ)^2 ≤ excess G R w ∧
      4 * ((inducedEdges G R).card : ℝ)^4 / (R.card : ℝ)^6 ≤
        (degreeInto G R w / R.card) * excess G R w := by
  let e : ℝ := (inducedEdges G R).card
  let n : ℝ := R.card
  let c : ℝ := 2 * e^2 / n^2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hR.card_pos
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs : (∑ w ∈ R, degreeInto G R w) = 2*e := residual_handshake G hG R
  have hcs : (2*e)^2 ≤ n * (∑ w ∈ R, degreeInto G R w ^ 2) := by
    rw [← hs]
    simpa [n,mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq R (degreeInto G R) (fun _ => (1 : ℝ))
  have hsq : (2*e)^2 / n ≤ (∑ w ∈ R, degreeInto G R w ^ 2) := by
    apply (div_le_iff₀ hn).2
    simpa only [mul_comm] using hcs
  have hsum : (∑ w ∈ R, excess G R w) =
      (∑ w ∈ R, degreeInto G R w ^ 2) - (e/n)*(2*e) := by
    unfold excess
    rw [Finset.sum_sub_distrib, sum_residual_neighbor_degrees, ← Finset.mul_sum, hs]
  have hnc : n*c = 2*e^2/n := by
    dsimp [c]
    field_simp
  have hsumlo : n*c ≤ (∑ w ∈ R, excess G R w) := by
    rw [hsum,hnc]
    have halg : (2*e)^2 / n = 2*e^2/n + (e/n)*(2*e) := by ring
    linarith only [hsq,halg]
  have hex : ∃ w ∈ R, c ≤ excess G R w := by
    by_contra! h
    have hstrict := Finset.sum_lt_sum_of_nonempty hR (fun w hw => h w hw)
    rw [Finset.sum_const,nsmul_eq_mul] at hstrict
    exact (not_lt_of_ge hsumlo) hstrict
  obtain ⟨w,hw,hcw⟩ := hex
  let z := excess G R w
  let d := degreeInto G R w
  have hz : 0 ≤ z := hc.trans hcw
  have hd : 0 ≤ d := (degree_bounds G R w).1
  have hzw : z ≤ n*d := by
    have hcross : cross G R (R.filter fun x => Adj G w x) ≤ n*d := by
      unfold cross
      calc
        _ ≤ ∑ _ ∈ R.filter (fun x => Adj G w x), n := Finset.sum_le_sum
          (fun v _ => (degree_bounds G R v).2)
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; dsimp [d]; rw [degree_card]; ring
    have h0 : 0 ≤ (e/n)*d := mul_nonneg (div_nonneg he hn.le) hd
    change _ - (e/n)*d ≤ _
    linarith only [hcross,h0]
  have hzr : z/n ≤ d := by
    apply (div_le_iff₀ hn).2
    simpa only [mul_comm] using hzw
  have hscale : (z/n)/n*z ≤ (d/n)*z :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzr hn.le) hz
  refine ⟨w,hw,hcw,?_⟩
  change 4*e^4/n^6 ≤ (d/n)*z
  calc
    _ = c^2/n^2 := by dsimp [c]; field_simp; ring
    _ ≤ z^2/n^2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hcw _) (sq_nonneg n)
    _ = (z/n)/n*z := by ring
    _ ≤ _ := hscale

/-- Some positive-degree residual root has neighbor-degree sum at least
its degree times the mean residual degree. -/
theorem exists_density_root (G : Finset (V × V)) (hG : Ordered G) (R : Finset V)
    (he : 0 < (inducedEdges G R).card) :
    ∃ w ∈ R, 0 < degreeInto G R w ∧
      (2 * ((inducedEdges G R).card : ℝ) / R.card) * degreeInto G R w ≤
        cross G R (R.filter fun x => Adj G w x) := by
  let e : ℝ := (inducedEdges G R).card
  let n : ℝ := R.card
  let d := degreeInto G R
  have heR : 0 < e := by dsimp [e]; exact_mod_cast he
  have hs : (∑ w ∈ R, d w) = 2 * e := residual_handshake G hG R
  obtain ⟨u,hu,hun⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (f := d) (s := R) (show (∑ w ∈ R, d w) ≠ 0 by rw [hs]; positivity)
  have hu0 : 0 < d u := lt_of_le_of_ne (degree_bounds G R u).1 hun.symm
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩
  have hc : (2*e)^2 ≤ n * (∑ w ∈ R, d w ^ 2) := by
    rw [← hs]
    simpa [n,mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq R d (fun _ => (1 : ℝ))
  have hsum :
      (∑ w ∈ R, (2*e/n) * d w) ≤ (∑ w ∈ R, cross G R (R.filter fun x => Adj G w x)) := by
    rw [← Finset.mul_sum, hs, sum_residual_neighbor_degrees]
    have ht : (2*e)^2/n ≤ ∑ w ∈ R, d w ^ 2 := by
      exact (div_le_iff₀ hn).2 (by simpa only [mul_comm] using hc)
    convert ht using 1; ring
  by_contra! h
  have hstrict (w : V) (hw : w ∈ R) (hw0 : 0 < d w) :
      cross G R (R.filter fun x => Adj G w x) < (2*e/n) * d w :=
    h w hw hw0
  have hweak (w : V) (hw : w ∈ R) :
      cross G R (R.filter fun x => Adj G w x) ≤ (2*e/n) * d w := by
    by_cases hw0 : 0 < d w
    · exact (hstrict w hw hw0).le
    · have hzero : d w = 0 := le_antisymm (le_of_not_gt hw0) (degree_bounds G R w).1
      have hz : (R.filter fun x => Adj G w x).card = 0 := by
        dsimp [d] at hzero
        rw [degree_card] at hzero
        exact_mod_cast hzero
      rw [Finset.card_eq_zero.mp hz, hzero, mul_zero]
      simp [cross]
  exact (not_lt_of_ge hsum) (Finset.sum_lt_sum hweak ⟨u,hu,hstrict u hu hu0⟩)

end Erdos128Research.Clebsch.ResidualVarianceRoot
