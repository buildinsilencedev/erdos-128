import Graphon.Compactness
import Graphon.Counting
import GraphonEnergy

open MeasureTheory

namespace Erdos128StripCompactness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [NullSingletonClass μ]

/-- Compactness with separate comparison maps for each tolerance and sequence index. -/
theorem comparison_subsequence (W : ℕ → Graphon Ω μ) :
    ∃ (U : Graphon Ω μ) (k : ℕ → ℕ), StrictMono k ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (f g : Ω → Ω) (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ),
          Graphon.cutNormDiff ((W (k n)).pullback f hf) (U.pullback g hg) < ε := by
  obtain ⟨U, k, hk, hclose⟩ := Graphon.compact W
  refine ⟨U, k, hk, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, g, hf, hg, h⟩ :=
    Graphon.cutDistance_lt_add_of_pos (W (k n)) U (half_pos hε)
  exact ⟨f, g, hf, hg, h.trans (by linarith only [hN n hn])⟩

/-- Comparison by a single measure-preserving equivalence keeps the limit fixed. -/
theorem equivalence_comparison_subsequence (W : ℕ → Graphon Ω μ) :
    ∃ (U : Graphon Ω μ) (k : ℕ → ℕ), StrictMono k ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (f : Ω ≃ᵐ Ω) (hf : MeasurePreserving f μ μ),
          Graphon.cutNormDiff ((W (k n)).pullback f hf) U < ε := by
  obtain ⟨U, k, hk, hclose⟩ := Graphon.compact W
  refine ⟨U, k, hk, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf, h⟩ :=
    Graphon.exists_mpEquiv_cutNormDiff_lt_add (W (k n)) U (half_pos hε)
  exact ⟨f, hf, h.trans (by linarith only [hN n hn])⟩

/-- The half infimum is continuous along the comparisons to a fixed limit. -/
theorem half_tendsto_of_equivalence_comparisons (W : ℕ → Graphon Ω μ) (U : Graphon Ω μ)
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      ∃ (f : Ω ≃ᵐ Ω) (hf : MeasurePreserving f μ μ),
        Graphon.cutNormDiff ((W n).pullback f hf) U < ε) :
    Filter.Tendsto (fun n => Erdos128Strip.halfInf μ (W n).toAEEqFun) Filter.atTop
      (nhds (Erdos128Strip.halfInf μ U.toAEEqFun)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hc (2 * ε) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf, h⟩ := hN n hn
  have he := graphon_half_cut_bound ((W n).pullback f hf) U
  rw [graphon_half_pullback (W n) f hf] at he
  rw [Real.dist_eq]
  linarith only [he, h]

/-- A sequence of zero pattern-densities has a cut limit with zero density. -/
theorem zero_density_comparison_subsequence
    {J : Type*} [Fintype J] [DecidableEq J] (F : SimpleGraph J) [DecidableRel F.Adj]
    (W : ℕ → Graphon Ω μ) (hzero : ∀ n, Graphon.homDensity F (W n) = 0) :
    ∃ (U : Graphon Ω μ) (k : ℕ → ℕ), StrictMono k ∧ Graphon.homDensity F U = 0 ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (f : Ω ≃ᵐ Ω) (hf : MeasurePreserving f μ μ),
          Graphon.cutNormDiff ((W (k n)).pullback f hf) U < ε := by
  obtain ⟨U, k, hk, hclose⟩ := equivalence_comparison_subsequence W
  refine ⟨U, k, hk, ?_, hclose⟩
  by_contra h
  let m : ℝ := F.edgeFinset.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let d := |Graphon.homDensity F U|
  have hd : 0 < d := abs_pos.mpr h
  obtain ⟨N, hN⟩ := hclose (d / (m + 1)) (div_pos hd (by positivity))
  obtain ⟨f, hf, hc⟩ := hN N le_rfl
  have hCount := Graphon.homDensity_sub_le F ((W (k N)).pullback f hf) U
  rw [Graphon.homDensity_pullback_mp F _ f hf,
    hzero, zero_sub, abs_neg] at hCount
  have hBound : d ≤ m * (d / (m + 1)) :=
    hCount.trans (mul_le_mul_of_nonneg_left hc.le hm)
  have hPos : 0 < m + 1 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hPos] at hBound
  nlinarith only [hBound, hd]

end Erdos128StripCompactness
