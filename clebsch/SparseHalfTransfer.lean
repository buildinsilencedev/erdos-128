import clebsch.MassTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace Erdos128Research.Clebsch.Transfer

variable {V : Type*} [LinearOrder V] [Fintype V]

def Ordered (E : Finset (V × V)) : Prop := ∀ e ∈ E, e.1 < e.2

def FractionalHalf (x : V → ℝ) : Prop :=
  Feasible (fun _ => 1) x ((Fintype.card V : ℝ) / 2)

def inducedEdges (G : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

/-- Kernel-checked floor rounding of a sparse fractional half in any ordered edge set. -/
theorem round_fractional_half (G : Finset (V × V)) (hG : Ordered G) (hN : 0 < Fintype.card V)
    (x : V → ℝ) (hx : FractionalHalf x) (hcost : energy G x ≤ (Fintype.card V : ℝ)^2 / 50) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 50 := by
  let N := Fintype.card V
  let m := N / 2
  have : Nonempty V := Fintype.card_pos_iff.mp hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let y := fun v => x v / (N : ℝ)
  have hy : Feasible (fun _ : V => (1 : ℝ) / (N : ℝ)) y (1 / 2) := by
    constructor
    · intro v
      exact ⟨div_nonneg (hx.1 v).1 hNr.le, div_le_div_of_nonneg_right (hx.1 v).2 hNr.le⟩
    · change (∑ v, x v / (N : ℝ)) = _
      rw [← Finset.sum_div, hx.2]
      change (N : ℝ) / 2 / (N : ℝ) = 1 / 2
      field_simp [hNr.ne']
  have hloop : ∀ e ∈ G, e.1 ≠ e.2 := fun e he => (hG e he).ne
  obtain ⟨k, hk, hkm, hbound⟩ := round_blowup_half G hloop (fun _ : V => 1) N m (x := y) hN
    (by dsimp [m]; omega) (by simpa only [Nat.cast_one] using hy)
  have hycost : (N : ℝ)^2 * energy G y = energy G x := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [y]
    field_simp [hNr.ne']
  rw [hycost] at hbound
  let S := Finset.univ.filter (fun v => k v = 1)
  have h01 (v : V) : k v = 0 ∨ k v = 1 := by have := hk v; omega
  have hCard : S.card = ∑ v, k v := by
    calc
      _ = ∑ _v ∈ S, (1 : ℕ) := by simp
      _ = ∑ v, if k v = 1 then 1 else 0 := by simp [S]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rcases h01 v with h | h <;> simp [h]
  have hEdgeCard : ((inducedEdges G S).card : ℝ) = energy G (fun v => (k v : ℝ)) := by
    calc
      _ = ∑ _e ∈ inducedEdges G S, (1 : ℝ) := by simp
      _ = ∑ e ∈ G, if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by simp [inducedEdges]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rcases h01 e.1 with h₁ | h₁ <;> rcases h01 e.2 with h₂ | h₂ <;> simp [S, h₁, h₂]
  exact ⟨S, hCard.trans hkm, hEdgeCard.trans_le (hbound.trans hcost)⟩

end Erdos128Research.Clebsch.Transfer
