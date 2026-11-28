import R2Hereditary
import Targets
import ThreeRootDensityScalars

open Finset
open OMA.R_Erdos128_erdos_128_R2

namespace Erdos128Release

variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem induced_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (B : Set V)).edgeSet.ncard := by
  classical
  have h1 := two_mul_induce_edgeSet_ncard G A
  have h2 := two_mul_induce_edgeSet_ncard G B
  have hle : ∑ x ∈ A, (A.filter (G.Adj x)).card ≤
      ∑ x ∈ B, (B.filter (G.Adj x)).card :=
    (sum_le_sum (fun x _ => card_le_card (filter_subset_filter _ h))).trans
      (sum_le_sum_of_subset h)
  omega

theorem failure_of_no_sparse (G : SimpleGraph V) (hf : ¬ SparseFloorHalf G) :
    ∀ A : Set V, 2 * A.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce A).edgeSet.ncard > Fintype.card V ^ 2 := by
  classical
  intro A hA
  let D := A.toFinset
  have hD : D.card = A.ncard := by
    simp [D, Set.ncard_eq_toFinset_card']
  have hsub : Fintype.card V / 2 ≤ D.card := by omega
  obtain ⟨S, hSD, hS⟩ := Finset.exists_subset_card_eq hsub
  have he := induced_mono G hSD
  have hDset : (D : Set V) = A := by simp [D]
  rw [hDset] at he
  by_contra! hb
  have hbudget : (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 / 50 := by omega
  exact hf ⟨S, by simpa only [Set.ncard_coe_finset] using hS, hbudget⟩

theorem superhalf_normalized (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hf : ¬ SparseFloorHalf G) (hn : 0 < Fintype.card V)
    (heven : 2 * (Fintype.card V/2) = Fintype.card V)
    (A : Finset V) (hA : Fintype.card V/2 ≤ A.card) :
    let n : ℝ := Fintype.card V
    let s := (A.card : ℝ)/n-1/2
    1/50+2*s/25+s^2/8 < (G.induce (A : Set V)).edgeSet.ncard/n^2 := by
  classical
  have hR := hereditary_potential G ht (failure_of_no_sparse G hf) A.card hA (card_le_univ A) A rfl
  let n : ℝ := Fintype.card V
  let z : ℝ := (A.card : ℝ) - ((Fintype.card V / 2 : ℕ) : ℝ)
  let e : ℝ := (G.induce (A : Set V)).edgeSet.ncard
  have hR' : n^2/50 + 2*n*z/25+z^2/8 < e := by
    have ht' : ((Fintype.card V : ℚ)^2/50 + 2*(Fintype.card V : ℚ)*
          ((A.card - Fintype.card V/2 : ℕ) : ℚ)/25 +
          ((A.card-Fintype.card V/2 : ℕ) : ℚ)^2/8) <
          ((G.induce (A : Set V)).edgeSet.ncard : ℚ) := hR
    have hm : n^2/50 + 2*n*((A.card-Fintype.card V/2 : ℕ) : ℝ)/25+
        (((A.card-Fintype.card V/2 : ℕ) : ℝ)^2)/8 < e := by
      dsimp [n,e]
      let N := Fintype.card V
      let d := A.card - N/2
      let E := (G.induce (A : Set V)).edgeSet.ncard
      have hQ : 4*(N : ℚ)^2 + 16*(N : ℚ)*(d : ℚ) + 25*(d : ℚ)^2 < 200*(E : ℚ) := by
        change (N : ℚ)^2/50 + 2*(N : ℚ)*(d : ℚ)/25+(d : ℚ)^2/8 < E at ht'
        linarith only [ht']
      have hN : 4*N^2 + 16*N*d + 25*d^2 < 200*E := by exact_mod_cast hQ
      have hreal : 4*(N : ℝ)^2 + 16*(N : ℝ)*(d : ℝ) + 25*(d : ℝ)^2 < 200*(E : ℝ) := by
        exact_mod_cast hN
      change (N : ℝ)^2/50+2*(N : ℝ)*(d : ℝ)/25+(d : ℝ)^2/8 < E
      linarith only [hreal]
    simpa only [Nat.cast_sub hA, z] using hm
  have hnR : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hev : 2 * ((Fintype.card V/2 : ℕ) : ℝ) = n := by
    dsimp [n]
    exact_mod_cast heven
  change 1/50+2*((A.card : ℝ)/n-1/2)/25+((A.card : ℝ)/n-1/2)^2/8 < e/n^2
  have hz : (A.card : ℝ)/n-1/2 = z/n := by
    apply (eq_div_iff hnR.ne').mpr
    dsimp [z]
    field_simp
    linarith
  rw [hz]
  apply (lt_div_iff₀ (pow_pos hnR 2)).mpr
  convert hR' using 1
  field_simp
  <;> ring

end Erdos128Release
