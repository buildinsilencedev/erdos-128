import Graphon.HomDensity
import EqualCellAdapter

open MeasureTheory Filter
open scoped unitInterval Sym2

noncomputable section

namespace Erdos128StripCompactness

private theorem pairMap {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u v : J} (hne : u ≠ v) :
    MeasurePreserving (fun x : J → Ω => (x u, x v)) (Measure.pi fun _ => μ) (μ.prod μ) := by
  refine ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _), ?_⟩
  have hind : ProbabilityTheory.iIndepFun (fun j (x : J → Ω) => x j)
      (Measure.pi fun _ => μ) := ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  have hpair := hind.indepFun hne
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable] at hpair
  rw [hpair, (measurePreserving_eval (fun _ : J => μ) u).map_eq,
    (measurePreserving_eval (fun _ : J => μ) v).map_eq]

/-- A finite triangle-free graph has zero triangle hom-density in its interval graphon. -/
theorem finite_triangle_zero {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) :
    Graphon.homDensity (⊤ : SimpleGraph (Fin 3)) (Graphon.ofSimpleGraph G) = 0 := by
  classical
  let T : SimpleGraph (Fin 3) := ⊤
  let W := Graphon.ofSimpleGraph G
  have hEval (e : Sym2 (Fin 3)) (he : e ∈ T.edgeFinset) :
      ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => (volume : Measure I)),
        W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
        Erdos128Strip.stepKernel (Graphon.toVertex n) G (x (Quot.out e).1, x (Quot.out e).2) :=
    (pairMap (Graphon.edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))).quasiMeasurePreserving.ae
      (finite_step_rep G)
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 => (volume : Measure I)),
      ∀ e ∈ T.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
        Erdos128Strip.stepKernel (Graphon.toVertex n) G (x (Quot.out e).1, x (Quot.out e).2) :=
    (eventually_all_finset T.edgeFinset).mpr hEval
  rw [Graphon.homDensity_eq_integral, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [hall] with x hx
  let a := Graphon.toVertex n (x 0)
  let b := Graphon.toVertex n (x 1)
  let c := Graphon.toVertex n (x 2)
  have hz : ∃ i j : Fin 3, i ≠ j ∧ ¬G.Adj (Graphon.toVertex n (x i)) (Graphon.toVertex n (x j)) := by
    by_contra! bad
    exact ht {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨bad 0 1 (by decide), bad 0 2 (by decide), bad 1 2 (by decide)⟩)
  obtain ⟨i, j, hij, hno⟩ := hz
  let e : Sym2 (Fin 3) := s(i,j)
  have he : e ∈ T.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hij
  have heq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq _
  have hne : ¬G.Adj (Graphon.toVertex n (x (Quot.out e).1))
      (Graphon.toVertex n (x (Quot.out e).2)) := by
    change s((Quot.out e).1, (Quot.out e).2) = s(i,j) at heq
    rcases Sym2.eq_iff.mp heq with h | h
    · simpa only [h.1, h.2] using hno
    · rw [h.1, h.2, G.adj_comm]
      exact hno
  apply Finset.prod_eq_zero he
  rw [hx e he]
  simp [Erdos128Strip.stepKernel, hne]

end Erdos128StripCompactness
