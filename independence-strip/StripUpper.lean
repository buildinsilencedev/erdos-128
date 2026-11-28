import StripRounding
import clebsch.IndependenceBarrier

open MeasureTheory Filter Topology Finset
open scoped unitInterval

noncomputable section

namespace Erdos128StripCompactness

open Erdos128Strip Erdos128Release
open Erdos128Research.Clebsch (energy)
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.SimpleGraphSparseBridge
open Erdos128Research.Clebsch.OrderedGraphTransport (adj_symm)
open Erdos128Research.Clebsch.IndependenceBarrier

theorem bridge_adj {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Adj (orderedEdges G) u v ↔ G.Adj u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [Adj, ordered_of_lt h, orderedEdges, h]
  · simp [Adj, Erdos128Research.Clebsch.TemplateCoverage.orderedEdge, orderedEdges]
  · rw [adj_symm (orderedEdges G) u v, G.adj_comm]
    simp [Adj, ordered_of_lt h, orderedEdges, h]

theorem bridge_triangle {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    TriangleFree (orderedEdges G) := by
  intro a b c hab hac hbc
  exact hG {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(bridge_adj G _ _).1 hab, (bridge_adj G _ _).1 hac, (bridge_adj G _ _).1 hbc⟩)

/-- Razborov's quantitative bound from any certified independent fraction
a between 3/8 and 1/2, with normalized unordered edges and no parity condition. -/
theorem quantitative_finite_half {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hG : G.CliqueFree 3) (A : Finset V) (hA : G.IsIndepSet (A : Set V))
    (a : ℝ) (ha : 3/8 ≤ a) (haHalf : a ≤ 1/2)
    (haA : a * (Fintype.card V : ℝ) ≤ A.card) :
    ∃ x : V → ℝ, finiteHalf x ∧ weightedEnergy G x ≤ a * (1/2 - a) / 2 := by
  classical
  let n : ℝ := Fintype.card V
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hAi : Independent (orderedEdges G) A := by
    intro u hu v hv huv
    have hvu := (bridge_adj G u v).mp huv
    exact hA hu hv hvu.ne hvu
  obtain ⟨S, hS, hmax⟩ := maximum_independent (orderedEdges G)
  let b : ℝ := S.card
  have hab : a * n ≤ b := haA.trans (by dsimp [b]; exact_mod_cast hmax A hAi)
  have hQ : ∃ y : V → ℝ, FractionalHalf y ∧
      energy (orderedEdges G) y ≤ n^2 * (a * (1/2 - a) / 2) := by
    by_cases hh : n / 2 ≤ b
    · let t := (n / 2) / b
      have hb : 0 < b := by linarith
      have ht : t * b = n / 2 := div_mul_cancel₀ _ hb.ne'
      refine ⟨selection ∅ ∅ S t, selection_feasible ∅ ∅ S t
        (div_nonneg (by positivity) hb.le) ((div_le_one hb).2 hh)
        (by simp) (by simp) (by simp) (by simpa [b] using ht), ?_⟩
      rw [selection_energy _ (ordered G), inside_independent _ (ordered G) S hS]
      simp
      exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (by linarith) (by linarith [haHalf])) (by norm_num))
    · have h38 : (3 : ℝ) * n / 8 ≤ b := by
        have hh := mul_le_mul_of_nonneg_right ha hnR.le
        linarith
      obtain ⟨y, hy, he⟩ := below_half (orderedEdges G) (ordered G) (bridge_triangle G hG)
        hn S hS hmax h38 (lt_of_not_ge hh)
      have hmul := mul_nonneg (sub_nonneg.mpr hab)
        (show 0 ≤ b + a*n - n/2 by
          have h38' := mul_le_mul_of_nonneg_right ha hnR.le
          linarith)
      refine ⟨y, hy, ?_⟩
      change energy (orderedEdges G) y ≤ _ at he
      have he' : energy (orderedEdges G) y ≤ b * (n/2-b)/2 := he
      nlinarith only [he', hmul]
  obtain ⟨y, hy, he⟩ := hQ
  refine ⟨fun i => y i / n, (normalized_finite_half y hn).2 hy, ?_⟩
  simp only [div_eq_inv_mul]
  rw [weightedEnergy_scale, weightedEnergy_eq_orderedEnergy G]
  calc n⁻¹ ^ 2 * energy (orderedEdges G) y ≤
      n⁻¹ ^ 2 * (n^2 * (a * (1/2 - a) / 2)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by field_simp

/-- An independent set of measure at least one half yields a zero-cost
fractional half by taking a constant fraction of it. -/
theorem graphon_halfInf_le_zero_of_independence_ge_half (U : GraphonI)
    (ha : 1/2 ≤ independenceRatio U) :
    halfInf volume U.toAEEqFun ≤ 0 := by
  obtain ⟨S, hS, _, hz, hmass⟩ := independenceRatio_attained volume U
  let m := (volume : Measure I).real S
  have hm : 1/2 ≤ m := by dsimp [m]; rwa [hmass]
  have hm0 : 0 < m := by linarith
  let t : ℝ := (1/2) / m
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hm0.le
  have ht1 : t ≤ 1 := (div_le_one hm0).2 hm
  let f : I → ℝ := fun z => t * S.indicator (fun _ => (1 : ℝ)) z
  have hf : kernelHalf volume f := by
    refine ⟨measurable_const.mul (measurable_const.indicator hS), ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S <;> simp [f, hx, ht0, ht1]
    · simpa [f, integral_const_mul, integral_indicator_const _ hS, m, t,
        div_mul_cancel₀ _ hm0.ne'] using (show (1/2 : ℝ) = 1/2 from rfl)
  have he : kernelEnergy volume U.toAEEqFun f = 0 := by
    have hfun : (fun p : I × I => U.toAEEqFun p * f p.1 * f p.2) =
        fun p => t^2 * (U.toAEEqFun p * S.indicator (fun _ => (1 : ℝ)) p.1 *
          S.indicator (fun _ => (1 : ℝ)) p.2) := by
      ext p
      dsimp [f]
      ring
    unfold kernelEnergy at *
    rw [hfun, integral_const_mul]
    have hz0 := (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    rw [hz0, mul_zero, zero_div]
  unfold halfInf
  exact csInf_le (by
    refine ⟨0, ?_⟩
    rintro _ ⟨f', hf', rfl⟩
    apply div_nonneg _ (by norm_num)
    exact integral_nonneg_of_ae (by
      filter_upwards [U.ae_mem_Icc] with p hp using
        mul_nonneg (mul_nonneg hp.1 (hf'.2.1 _).1) (hf'.2.1 _).1))
    ⟨f, hf, he⟩


/-- Pruning all edges within the high-overlap labels makes those labels
independent. Their cardinality and the cost of restoring their edges are
controlled by the same overlap vector. -/
theorem quantitative_finite_half_of_overlaps {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hG : G.CliqueFree 3) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1 / (Fintype.card V : ℝ))
    (t a : ℝ) (ht : 0 < t) (ha : 3/8 ≤ a) (haHalf : a ≤ 1/2)
    (hMass : a + t ≤ ∑ i, z i) :
    ∃ x : V → ℝ, finiteHalf x ∧
      weightedEnergy G x ≤ a * (1/2 - a) / 2 + weightedEnergy G z / t^2 := by
  classical
  let n : ℝ := Fintype.card V
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  let P : V → Prop := fun i => t / n ≤ z i
  let A : Finset V := Finset.univ.filter P
  let H : SimpleGraph V :=
    { Adj := fun i j => G.Adj i j ∧ ¬ (P i ∧ P j)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hp => h.2 hp.symm⟩⟩
      loopless := ⟨fun i h => G.loopless.irrefl i h.1⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hH : H.CliqueFree 3 := hG.anti hHG
  have hA : H.IsIndepSet (A : Set V) := by
    intro i hi j hj _ hij
    exact hij.2 ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  have hcard : a * n ≤ (A.card : ℝ) := by
    have hsum : ∑ i : V, z i ≤ ((A.card : ℝ) / n) + t := by
      calc
        _ ≤ ∑ i : V, ((if P i then 1 / n else 0) + t / n) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : P i
          · rw [if_pos hi]; exact (hz i).2.trans (le_add_of_nonneg_right (by positivity))
          · rw [if_neg hi, zero_add]
            exact le_of_lt (lt_of_not_ge hi)
        _ = _ := by
          simp only [A, Finset.sum_add_distrib, ← Finset.sum_filter, sum_const, nsmul_eq_mul, card_univ]
          change _ + n * (t / n) = _
          congr 1
          · ring
          · rw [mul_comm n, div_mul_cancel₀ _ hnR.ne']
    have hdiv : a ≤ (A.card : ℝ) / n := by linarith
    exact (le_div_iff₀ hnR).mp hdiv
  obtain ⟨x, hx, he⟩ := quantitative_finite_half H hn hH A hA a ha haHalf hcard
  refine ⟨x, hx, ?_⟩
  have hf (i j : V) :
      @ite ℝ (G.Adj i j) (Classical.propDecidable _) (x i * x j) 0 ≤
      @ite ℝ (H.Adj i j) (Classical.propDecidable _) (x i * x j) 0 +
        @ite ℝ (G.Adj i j) (Classical.propDecidable _) (z i * z j) 0 / t^2 := by
    by_cases hg : G.Adj i j
    · by_cases hp : P i ∧ P j
      · simp only [hg, if_true, show ¬ H.Adj i j from fun h => h.2 hp, if_false, zero_add]
        have h1 := mul_le_mul (hx.1 i).2 (hx.1 j).2 (hx.1 j).1 (by positivity : 0 ≤ 1 / n)
        have h2 := mul_le_mul hp.1 hp.2 (by positivity : 0 ≤ t / n) (hz i).1
        apply (le_div_iff₀ (sq_pos_of_pos ht)).2
        calc x i * x j * t^2 ≤ (1 / n * (1 / n)) * t^2 :=
               mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
          _ = (t / n) * (t / n) := by ring
          _ ≤ z i * z j := h2
      · rw [if_pos hg, if_pos (show H.Adj i j from ⟨hg, hp⟩), if_pos hg]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hz i).1 (hz j).1) (sq_nonneg t))
    · simp [hg, show ¬ H.Adj i j from fun h => hg h.1]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun j _ => hf i j
  have hsE : weightedEnergy G x ≤ weightedEnergy H x + weightedEnergy G z / t^2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
    unfold weightedEnergy
    rw [div_div, mul_comm (2 : ℝ), ← div_div]
    have hh := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
    rwa [add_div] at hh
  linarith only [hsE, he]

private theorem indicator_energy_rect (U : GraphonI) (S : Set I) (hS : MeasurableSet S) :
    kernelEnergy volume U.toAEEqFun (S.indicator (fun _ => (1 : ℝ))) =
      (∫ p in S ×ˢ S, U.toAEEqFun p ∂((volume : Measure I).prod volume)) / 2 := by
  unfold kernelEnergy
  rw [← integral_indicator (hS.prod hS)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1,h2,Set.mem_prod]

/-- Any aligned triangle-free finite graph gives an upper estimate after
pruning inside high-overlap cells of a zero-energy set of the limit. -/
theorem graphon_bound_of_aligned_graph (U : GraphonI) {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (e : I ≃ᵐ I) (he : MeasurePreserving e volume volume)
    (S : Set I) (hS : MeasurableSet S)
    (hzero : kernelEnergy volume U.toAEEqFun (S.indicator (fun _ => (1 : ℝ))) = 0)
    (t a : ℝ) (ht : 0 < t) (ha : 3/8 ≤ a) (haHalf : a ≤ 1/2)
    (hMass : a + t ≤ (volume : Measure I).real S) :
    halfInf volume U.toAEEqFun ≤ a * (1/2-a) / 2 +
      Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U * (1/2 + 1/(2*t^2)) := by
  classical
  let W := Graphon.ofSimpleGraph G
  let W' := W.pullback e he
  let lab := Graphon.toVertex n ∘ e
  let f := S.indicator (fun _ => (1 : ℝ))
  let z := mass volume lab f
  have hn : 0 < Fintype.card (Fin n) := by simpa using NeZero.pos n
  have hcell (i : Fin n) : MeasurableSet (cell lab i) :=
    (measurableSet_singleton i).preimage (Graphon.measurable_toVertex.comp e.measurable)
  have hcs (i : Fin n) : (volume : Measure I).real (cell lab i) = 1/(Fintype.card (Fin n) : ℝ) := by
    change (volume : Measure I).real (e ⁻¹' cell (Graphon.toVertex n) i) = _
    have hm : MeasurableSet (cell (Graphon.toVertex n) i) :=
      (measurableSet_singleton i).preimage Graphon.measurable_toVertex
    rw [he.measureReal_preimage hm.nullMeasurableSet]
    simpa using toVertex_cell_measure i
  have hf : Measurable f := measurable_const.indicator hS
  have hfb (x : I) : 0 ≤ f x ∧ f x ≤ 1 := by by_cases hx : x ∈ S <;> simp [f, hx]
  have hfi := integrable_profile volume f hf hfb
  have hz (i : Fin n) : 0 ≤ z i ∧ z i ≤ 1 / (Fintype.card (Fin n) : ℝ) := by
    simpa only [hcs i] using mass_bounds volume lab hcell f hfi hfb i
  have hzsum : ∑ i, z i = (volume : Measure I).real S := by
    rw [show (∑ i, z i) = ∑ i, mass volume lab f i from rfl,
      mass_sum volume lab hcell f hfi, integral_indicator_const _ hS]
    simp
  have hRep : W'.toAEEqFun =ᵐ[(volume : Measure I).prod volume] stepKernel lab G := by
    refine Filter.EventuallyEq.trans (Graphon.pullback_ae W e he) ?_
    exact (he.prod he).quasiMeasurePreserving.ae (finite_step_rep G)
  have hE : weightedEnergy G z ≤ Graphon.cutNormDiff W' U / 2 := by
    have hsub : |kernelEnergy volume W'.toAEEqFun f - kernelEnergy volume U.toAEEqFun f|
        ≤ Graphon.cutNormDiff W' U / 2 := by
      rw [indicator_energy_rect W' S hS, indicator_energy_rect U S hS, ← sub_div, abs_div]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      change |W'.toSymmKernel.rectIntegral S S - U.toSymmKernel.rectIntegral S S| ≤ _
      rw [← Graphon.rectIntegralDiff_eq]
      exact Graphon.abs_rectIntegralDiff_le W' U hS hS
    rw [kernel_energy_congr_ae hRep, step_energy volume lab G hcell f hfi, hzero, sub_zero] at hsub
    exact (le_abs_self _).trans hsub
  obtain ⟨x, hx, hcost⟩ := quantitative_finite_half_of_overlaps G hn hG z hz t a ht ha haHalf
    (hzsum.symm ▸ hMass)
  have hβ : halfInf volume W.toAEEqFun ≤ weightedEnergy G x := by
    rw [finite_half_optimum]
    apply csInf_le (s := {q : ℝ | ∃ y, finiteHalf y ∧ weightedEnergy G y = q}) _ ⟨x,hx,rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    unfold weightedEnergy
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hy.1 i).1 (hy.1 j).1
      · exact le_rfl
  have hcut := graphon_half_cut_bound U W'
  rw [graphon_half_pullback W e he, Graphon.cutNormDiff_symm] at hcut
  have hu := (abs_le.mp hcut).2
  have hh := div_le_div_of_nonneg_right hE (sq_nonneg t)
  rw [div_div] at hh
  change halfInf volume U.toAEEqFun ≤ _ + Graphon.cutNormDiff W' U * _
  rw [mul_add, mul_one_div, mul_one_div]
  linarith only [hβ, hu, hcost, hh]

/-- A fixed graphon with arbitrarily close aligned triangle-free finite
approximants obeys the quantitative graphon bound above two fifths. -/
theorem graphon_quantitative_bound_of_approximants (U : GraphonI)
    (ha : 2/5 ≤ independenceRatio U) (hb : independenceRatio U ≤ 1/2)
    (happrox : ∀ δ > 0, ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n))
      (_ : DecidableRel G.Adj) (_ : G.CliqueFree 3) (e : I ≃ᵐ I)
      (he : MeasurePreserving e volume volume),
      Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U < δ) :
    halfInf volume U.toAEEqFun ≤ independenceRatio U * (1/2-independenceRatio U) / 2 := by
  let a := independenceRatio U
  obtain ⟨S, hS, _, hzero, hSα⟩ := independenceRatio_attained volume U
  apply le_of_forall_pos_le_add
  intro ε hε
  let t : ℝ := min (1/80) (ε/2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/80 := min_le_left _ _
  have ht2 : t ≤ ε/2 := min_le_right _ _
  let C : ℝ := 1/2 + 1/(2*t^2)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨n, hn, G, hGdec, hG, e, he, hcut⟩ := happrox (ε / (2*C)) (by positivity)
  letI : NeZero n := hn
  letI : DecidableRel G.Adj := hGdec
  have ha' : 3/8 ≤ a-t := by dsimp [a]; linarith
  have hb' : a-t ≤ 1/2 := by dsimp [a]; linarith
  have hMass : a-t+t ≤ (volume : Measure I).real S := by rw [sub_add_cancel]; exact hSα.ge
  have h := graphon_bound_of_aligned_graph U G hG e he S hS hzero t (a-t) ht ha' hb' hMass
  change halfInf volume U.toAEEqFun ≤ (a-t) * (1/2-(a-t))/2 +
    Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U * C at h
  have hc := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hcut
  have hprod := mul_nonneg (show 0 ≤ (1/2 : ℝ)-a from sub_nonneg.mpr hb) ht.le
  change halfInf volume U.toAEEqFun ≤ a * (1/2-a)/2 + ε
  have hc' : Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U * C < ε/2 := by
    rw [show Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U * (2*C) =
      2 * (Graphon.cutNormDiff ((Graphon.ofSimpleGraph G).pullback e he) U * C) by ring] at hc
    linarith only [hc]
  have htbound : (a-t) * (1/2-(a-t))/2 ≤ a * (1/2-a)/2 + t/2 := by
    nlinarith only [hprod, sq_nonneg t, ht.le]
  exact (h.trans (add_le_add htbound hc'.le)).trans (by linarith only [ht2,hε])

/-- Both equalities follow for the limit extracted from a hypothetical
failure of the finite positive-width strip. -/
theorem strip_failure_equalities (hf : ¬ ExistentialIndependenceStrip.{0}) :
    ∃ (G : ∀ j, NearBoundaryGraph j) (U : GraphonI) (k : ℕ → ℕ),
      StrictMono k ∧ Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) U = 0 ∧
      independenceRatio U = 2/5 ∧ halfInf volume U.toAEEqFun = 1/50 ∧
      Tendsto (fun j => (G (k j)).order) atTop atTop ∧
      Tendsto (fun j => halfInf volume (sequenceGraphon G (k j)).toAEEqFun)
        atTop (𝓝 (halfInf volume U.toAEEqFun)) ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N,
        ∃ (e : I ≃ᵐ I) (he : MeasurePreserving e volume volume),
          Graphon.cutNormDiff ((sequenceGraphon G (k n)).pullback e he) U < ε := by
  classical
  obtain ⟨G, U, k, hk, ht, ha, hβ, horders, hconv, hc⟩ := strip_failure_boundary_limit hf
  have hb : independenceRatio U < 1/2 := by
    by_contra! hn
    linarith [graphon_halfInf_le_zero_of_independence_ge_half U hn]
  have hupper := graphon_quantitative_bound_of_approximants U ha hb.le (by
    intro δ hδ
    obtain ⟨N, hN⟩ := hc δ hδ
    let g := G (k N)
    letI : NeZero g.order := ⟨g.order_pos.ne'⟩
    obtain ⟨e, he, hcut⟩ := hN N le_rfl
    exact ⟨g.order, inferInstance, g.graph, inferInstance, g.triangle_free, e, he, hcut⟩)
  have hαeq : independenceRatio U = 2/5 := by
    by_contra hne
    have hlt : (2/5 : ℝ) < independenceRatio U := lt_of_le_of_ne ha (Ne.symm hne)
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < independenceRatio U - 1/10 by linarith)
    nlinarith only [hupper, hβ, hp]
  have hβeq : halfInf volume U.toAEEqFun = 1/50 := by rw [hαeq] at hupper; norm_num at hupper; exact le_antisymm hupper hβ
  exact ⟨G,U,k,hk,ht,hαeq,hβeq,horders,hconv,hc⟩

end Erdos128StripCompactness
