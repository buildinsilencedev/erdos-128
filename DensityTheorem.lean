import ComplementInfill
import ThreeRootEstimate

open Finset
open OMA.R_Erdos128_erdos_128_R2
open Erdos128Research.ThreeRootDensityScalars

namespace Erdos128Release

theorem density_sparse_half_even {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (ht : G.CliqueFree 3)
    (heven : 2 * (Fintype.card V / 2) = Fintype.card V)
    (hρ : 500 * G.edgeSet.ncard ≤ 47 * Fintype.card V^2) :
    SparseFloorHalf G := by
  classical
  by_contra hf
  let n : ℝ := Fintype.card V
  let rho := 2 * (G.edgeSet.ncard : ℝ) / n^2
  have hnp : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hr : rho ≤ 47/250 := by
    have hR : 500*(G.edgeSet.ncard : ℝ) ≤ 47*n^2 := by
      dsimp [n]
      exact_mod_cast hρ
    dsimp only [rho]
    rw [div_le_iff₀ (pow_pos hnp 2)]
    linarith only [hR]
  have hprice (A : Finset V) : 1/50-8/15625 < price G A := by
    by_cases hA : Fintype.card V/2 ≤ A.card
    · exact superhalf_price _ _ (superhalf_normalized G ht hf hn heven A hA)
    · have hlt : 2*A.card ≤ Fintype.card V := by omega
      have hreal : 2*(A.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hlt
      let s := 1/2-(A.card : ℝ)/n
      have hs : 0 ≤ s := by
        dsimp only [s]
        apply sub_nonneg.mpr
        rw [div_le_iff₀ hnp]
        linarith
      have hlow := subhalf_normalized G ht hf hn heven A (by omega)
      change 1/50-(rho-2/25)*s+2*s^2/25 <
        (G.induce (A : Set V)).edgeSet.ncard/n^2 at hlow
      have hlow' : 1/50-(rho-2/25)*s+(2/25)*s^2 <
        (G.induce (A : Set V)).edgeSet.ncard/n^2 := by linarith only [hlow]
      have hsub := subhalf_price s _ rho hs hr hlow'
      change 1/50-8/15625 < (G.induce (A : Set V)).edgeSet.ncard/n^2 -
        (12/125)*((A.card : ℝ)/n-1/2)
      dsimp only [s] at hsub
      linarith only [hsub]
  have havg : 1/50-8/15625 < (∑ r : Roots V, price G (missed G r))/n^3 := by
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    have h := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Roots V)).Nonempty)
      (fun r _ => hprice (missed G r))
    rw [sum_const, nsmul_eq_mul, card_univ] at h
    have hrc : (Fintype.card (Roots V) : ℝ) = n^3 := by
      simp [Roots, n, Fintype.card_prod]
      ring
    rw [hrc] at h
    apply (lt_div_iff₀ (pow_pos hnp 3)).mpr
    simpa only [mul_comm] using h
  have hmean : (∑ x : V, degreeRate G x) = n*rho := by
    have hsum : ∑ x : V, ((ways (G.Adj x)).card : ℝ) = 2*(G.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_ways_adj G
    simp only [degreeRate, div_eq_mul_inv, ← sum_mul]
    rw [hsum]
    dsimp only [rho, n] at *
    field_simp
  have hφ : ((∑ x : V, phi (degreeRate G x))/n) ≤ phi (47/250) := by
    have h := sum_le_sum (s := (univ : Finset V)) (fun x _ => global_anchor (degreeRate G x))
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum,
      sum_sub_distrib] at h
    change (∑ x : V, phi (degreeRate G x)) ≤
      n*phi (47/250)+slope (47/250)*((∑ x : V, degreeRate G x)-n*(47/250)) at h
    rw [hmean] at h
    apply (div_le_iff₀ hnp).mpr
    have hb : slope (47/250)*(n*rho-n*(47/250)) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos endpoints.1.le
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hr hnp.le))
    linarith only [h,hb]
  have h := root_estimate G ht hn
  change (∑ r : Roots V, price G (missed G r))/n^3 ≤
    6/125+(∑ x : V, phi (degreeRate G x))/n at h
  linarith only [h,havg,hφ,endpoints.2]

/-- Exact floor quota and unordered edge bound. The density hypothesis is
cross-multiplied by the positive square of the order. -/
theorem density_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (ht : G.CliqueFree 3)
    (hρ : 500 * G.edgeSet.ncard ≤ 47 * Fintype.card V^2) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      (G.induce S).edgeSet.ncard ≤ Fintype.card V^2 / 50 := by
  classical
  by_cases hEven : 2 * (Fintype.card V/2) = Fintype.card V
  · exact density_sparse_half_even G hn ht hEven hρ
  by_contra hf
  have hfail : ¬SparseFloorHalf G := hf
  obtain ⟨H, -, htf, hbad, hedges, -⟩ :=
    blowup_counterexample G ht (failure_of_no_sparse G hfail) 1 (by omega)
  have hc : Fintype.card (V × Fin (2*1)) = 2*Fintype.card V := by
    simp [Fintype.card_prod, mul_comm]
  have hn' : 0 < Fintype.card (V × Fin (2*1)) := by omega
  have he' : 2 * (Fintype.card (V × Fin (2*1))/2) = Fintype.card (V × Fin (2*1)) := by omega
  have hd : 500*H.edgeSet.ncard ≤ 47*Fintype.card (V × Fin (2*1))^2 := by
    rw [hedges, hc]
    nlinarith only [hρ]
  obtain ⟨S,hS,hE⟩ := density_sparse_half_even H hn' htf he' hd
  have hb := hbad S (by omega)
  omega

end Erdos128Release
