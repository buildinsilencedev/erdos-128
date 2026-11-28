import Prices

open Filter Set Topology
open scoped BigOperators

namespace Erdos128Variation

noncomputable section

variable {I : Type*} [Fintype I]

def priceScore (pi z : I → ℝ) (p : ℝ) : ℝ :=
  p/2 - ∑ i, pi i * max (p-z i) 0

def affineScore (z u : I → ℝ) (p : ℝ) : ℝ :=
  p * (1/2-∑ i, u i) + ∑ i, u i*z i

theorem priceScore_le_affine (pi z u : I → ℝ) (p : ℝ)
    (hu : ∀ i, u i ∈ Icc 0 (pi i)) :
    priceScore pi z p ≤ affineScore z u p := by
  have h (i : I) : u i*(p-z i) ≤ pi i*max (p-z i) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hu i).1).trans
      (mul_le_mul_of_nonneg_right (hu i).2 (le_max_right _ _))
  have hm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hm
  unfold priceScore affineScore
  linarith only [hm]

private theorem priceScore_local (pi z : I → ℝ) (p : ℝ) :
    ∀ᶠ r in 𝓝 p,
      (p ≤ r → priceScore pi z r = priceScore pi z p +
        (r-p)*(1/2-∑ i, if z i ≤ p then pi i else 0)) ∧
      (r ≤ p → priceScore pi z r = priceScore pi z p +
        (r-p)*(1/2-∑ i, if z i < p then pi i else 0)) := by
  classical
  have h (i : I) : ∀ᶠ r in 𝓝 p,
      (z i < p → z i < r) ∧ (p < z i → r < z i) := by
    by_cases hl : z i < p
    · filter_upwards [lt_mem_nhds hl] with r hr
      exact ⟨fun _ => hr, fun h => (not_lt_of_ge hl.le h).elim⟩
    · by_cases hr : p < z i
      · filter_upwards [gt_mem_nhds hr] with r hh
        exact ⟨fun h => (hl h).elim, fun _ => hh⟩
      · exact Eventually.of_forall fun _ => ⟨fun h => (hl h).elim, fun h => (hr h).elim⟩
  filter_upwards [eventually_all.2 h] with r hr
  constructor
  · intro hp
    have he (i : I) : pi i * max (r-z i) 0 =
        pi i * max (p-z i) 0 + (r-p)*(if z i ≤ p then pi i else 0) := by
      by_cases hi : z i ≤ p
      · rw [if_pos hi, max_eq_left (sub_nonneg.mpr (hi.trans hp)),
          max_eq_left (sub_nonneg.mpr hi)]
        ring
      · have hj := (hr i).2 (lt_of_not_ge hi)
        rw [if_neg hi, max_eq_right (sub_nonpos.mpr hj.le),
          max_eq_right (sub_nonpos.mpr (lt_of_not_ge hi).le)]
        ring
    simp only [priceScore, he, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · intro hp
    have he (i : I) : pi i * max (r-z i) 0 =
        pi i * max (p-z i) 0 + (r-p)*(if z i < p then pi i else 0) := by
      by_cases hi : z i < p
      · rw [if_pos hi, max_eq_left (sub_nonneg.mpr ((hr i).1 hi).le),
          max_eq_left (sub_nonneg.mpr hi.le)]
        ring
      · rw [if_neg hi, max_eq_right (sub_nonpos.mpr (hp.trans (le_of_not_gt hi))),
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
        ring
    simp only [priceScore, he, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- An attained price-box saddle, with the price maximizing and occupancy minimizing. -/
theorem attained_price_box (pi z : I → ℝ) (hpi : ∀ i, 0 ≤ pi i)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ p ∈ Icc a b, ∃ u : I → ℝ, (∀ i, u i ∈ Icc 0 (pi i)) ∧
      affineScore z u p = priceScore pi z p ∧
      (∀ r ∈ Icc a b, affineScore z u r ≤ priceScore pi z p) ∧
      (∀ r ∈ Icc a b, priceScore pi z r ≤ priceScore pi z p) := by
  classical
  have hc : Continuous (priceScore pi z) := by unfold priceScore; fun_prop
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.continuousOn
  let lo (i : I) := if z i < p then pi i else 0
  let hi (i : I) := if z i ≤ p then pi i else 0
  have hlohi (i : I) : lo i ≤ hi i := by
    by_cases h : z i < p
    · simp [lo, hi, h, h.le]
    · simp only [lo, if_neg h, hi]; split <;> simp [hpi]
  obtain ⟨ε, he, hlocal⟩ := Metric.mem_nhds_iff.mp (priceScore_local pi z p)
  have hright (hpb : p < b) : 1/2 ≤ ∑ i, hi i := by
    let d := min (ε/2) (b-p)
    have hd : 0 < d := lt_min (by positivity) (sub_pos.mpr hpb)
    have hdr : d ≤ b-p := min_le_right _ _
    have hl : p+d ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hg := (hlocal hl).1 (by linarith : p ≤ p+d)
    have hh := hmax (show p+d ∈ Icc a b from ⟨by linarith [hp.1], by linarith⟩)
    have hn : d*(1/2-∑ i, hi i) ≤ 0 := by
      change priceScore pi z (p+d) ≤ priceScore pi z p at hh
      rw [hg, add_sub_cancel_left] at hh
      linarith only [hh]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn hd)
  have hleft (hap : a < p) : ∑ i, lo i ≤ 1/2 := by
    let d := min (ε/2) (p-a)
    have hd : 0 < d := lt_min (by positivity) (sub_pos.mpr hap)
    have hdl : d ≤ p-a := min_le_right _ _
    have hl : p-d ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hg := (hlocal hl).2 (by linarith : p-d ≤ p)
    have hh := hmax (show p-d ∈ Icc a b from ⟨by linarith, by linarith [hp.2]⟩)
    have hn : d*((∑ i, lo i)-1/2) ≤ 0 := by
      change priceScore pi z (p-d) ≤ priceScore pi z p at hh
      rw [hg] at hh
      linarith only [hh]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn hd)
  have hchoose : ∃ u : I → ℝ, (∀ i, lo i ≤ u i ∧ u i ≤ hi i) ∧
      (∀ r ∈ Icc a b, (r-p)*(1/2-∑ i, u i) ≤ 0) := by
    by_cases hb : p < b
    · by_cases ha : a < p
      · have hL := hleft ha
        have hR := hright hb
        by_cases heq : (∑ i, hi i) = ∑ i, lo i
        · exact ⟨lo, fun i => ⟨le_rfl, hlohi i⟩, fun r _ => by
            have hz : (∑ i, lo i) = 1/2 := by linarith
            rw [hz, sub_self, mul_zero]⟩
        · let d := (∑ i, hi i)-(∑ i, lo i)
          have hd : 0 < d := sub_pos.mpr
            (lt_of_le_of_ne (Finset.sum_le_sum (fun i _ => hlohi i)) (Ne.symm heq))
          let θ := (1/2-∑ i, lo i)/d
          have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hL) hd.le
          have hθ₁ : θ ≤ 1 := (div_le_one hd).2 (by dsimp [d]; linarith)
          let u (i : I) := lo i + θ*(hi i-lo i)
          have hm : ∑ i, u i = 1/2 := by
            simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
            change (∑ i, lo i) + θ*d = _
            dsimp [θ]
            rw [div_mul_cancel₀ _ hd.ne']
            ring
          refine ⟨u, fun i => ⟨?_, ?_⟩, fun r _ => by rw [hm, sub_self, mul_zero]⟩
          · exact le_add_of_nonneg_right (mul_nonneg hθ₀ (sub_nonneg.mpr (hlohi i)))
          · have hh := mul_le_mul_of_nonneg_right hθ₁ (sub_nonneg.mpr (hlohi i))
            dsimp [u]; linarith
      · refine ⟨hi, fun i => ⟨hlohi i, le_rfl⟩, fun r hr => ?_⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((le_of_not_gt ha).trans hr.1))
          (sub_nonpos.mpr (hright hb))
    · refine ⟨lo, fun i => ⟨le_rfl,hlohi i⟩, fun r hr => ?_⟩
      by_cases ha : a < p
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr.2.trans (le_of_not_gt hb)))
          (sub_nonneg.mpr (hleft ha))
      · have h : r = p := le_antisymm (hr.2.trans (le_of_not_gt hb))
          ((le_of_not_gt ha).trans hr.1)
        simp [h]
  obtain ⟨u, hu, hs⟩ := hchoose
  have hbox (i : I) : u i ∈ Icc 0 (pi i) := by
    have h₁ : 0 ≤ lo i := by dsimp [lo]; split <;> simp [hpi]
    have h₂ : hi i ≤ pi i := by dsimp [hi]; split <;> simp [hpi]
    exact ⟨h₁.trans (hu i).1, (hu i).2.trans h₂⟩
  have he (i : I) : u i*(p-z i) = pi i*max (p-z i) 0 := by
    rcases lt_trichotomy (z i) p with h | h | h
    · have hh : u i = pi i := le_antisymm (hbox i).2 (by simpa [lo,h] using (hu i).1)
      rw [hh, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h]
    · have hh : u i = 0 := le_antisymm (by simpa [hi, not_le.mpr h] using (hu i).2) (hbox i).1
      simp [hh, max_eq_right (sub_nonpos.mpr h.le)]
  have heq : affineScore z u p = priceScore pi z p := by
    have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => he i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    unfold affineScore priceScore
    linarith only [hh]
  refine ⟨p,hp,u,hbox,heq,fun r hr => ?_,hmax⟩
  have hh := hs r hr
  rw [← heq]
  unfold affineScore
  linarith only [hh]

end
end Erdos128Variation
