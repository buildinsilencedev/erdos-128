import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Insertion
open Finset Filter Topology
noncomputable section

private theorem hinge (x y : ℝ) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2*max x 0*y + y^2 := by
  rw [max_def,max_def]
  split <;> split <;> nlinarith [sq_nonneg (x+y)]

variable {S K : Type*} [Fintype S] [Fintype K]

/-- Finite minimax in feasible-system form. The separating weights are
    the positive residuals at a minimum of the sum of squared violations. -/
theorem minimax [Nonempty S] (A : S → K → ℝ)
    (h : ∀ z : K → ℝ, (∀ k, 0 ≤ z k) → ∃ s, (∑ k, z k * A s k) ≤ 0) :
    ∃ p : S → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ k, (∑ i, p i * A i k) ≤ 0 := by
  classical
  let v (p : S → ℝ) k := ∑ i, p i * A i k
  let F (p : S → ℝ) := ∑ k, (max (v p k) 0)^2
  have hc : Continuous F := by unfold F v; fun_prop
  let P := {p : S → ℝ | (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1}
  have cp : IsCompact P := by
    apply (isCompact_Icc (a := (0:S → ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · exact (isClosed_Ici (a := (0 : S → ℝ))).inter
        (isClosed_eq (by fun_prop : Continuous fun p : S → ℝ => ∑ i, p i) continuous_const)
    · intro p hp
      exact ⟨hp.1,fun i => (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le⟩
  let a := Classical.arbitrary S
  have pn : P.Nonempty := ⟨fun i => if a = i then 1 else 0, by simp [P]; intros; split <;> norm_num⟩
  obtain ⟨p,hp,hl⟩ := cp.exists_isMinOn pn hc.continuousOn
  let z k := max (v p k) 0
  obtain ⟨s,hs⟩ := h z (fun k => le_max_right _ _)
  let b k := A s k - v p k
  let d := ∑ k, 2*z k*b k
  let e := ∑ k, b k^2
  have step (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : 0 ≤ d + t*e := by
    let u i := (1-t)*p i+t*(if s = i then (1:ℝ) else 0)
    have hu : u ∈ P := by
      refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i))
        (mul_nonneg ht.le (by split <;> norm_num)),?_⟩
      simp [u,sum_add_distrib,← mul_sum,hp.2]
    have vv (k : K) : v u k = v p k + t*b k := by
      simp [v,u,b,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul]
      ring
    have hf : F u ≤ F p + t*d + t^2*e := by
      unfold F d e
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [vv]
      dsimp only [z]
      nlinarith only [hinge (v p k) (t*b k)]
    have hu' : F p ≤ F u := hl hu
    apply nonneg_of_mul_nonneg_right _ ht
    nlinarith only [hu',hf]
  have hd : 0 ≤ d := by
    have t : Tendsto (fun x : ℝ => d + x*e) (𝓝[>] 0) (𝓝 d) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hid.mul_const e).const_add d
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx hx'
    exact step x hx (le_of_lt hx')
  have he : d = 2*((∑ k, z k * A s k)-F p) := by
    unfold d F
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [z,b]
    rw [max_def]
    split <;> ring
  refine ⟨p,hp.1,hp.2,fun k => ?_⟩
  have hk : (max (v p k) 0)^2 ≤ F p :=
    single_le_sum (f := fun j => (max (v p j) 0)^2) (fun _ _ => sq_nonneg _) (mem_univ k)
  change v p k ≤ 0
  by_contra! h'
  rw [max_eq_left h'.le] at hk
  nlinarith only [hd,he,hs,hk,sq_pos_of_pos h']

#print axioms minimax
end
end Insertion
