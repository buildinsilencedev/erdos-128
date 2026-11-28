import clebsch.RepresentativeEdit
import clebsch.CodegreeBarrier

open scoped BigOperators
open Erdos128Research.Clebsch.RepresentativeEdit (bit orderedEdits unorderedEdits
  orderedEdits_eq_twice_unordered)

namespace Erdos128Research.Clebsch.FractionalTemplateAlignment

variable {V I : Type*} [Fintype V] [Fintype I]

/-- The mass assigned to a template label by a fractional alignment. -/
def labelMass (p : V → I → ℝ) (i : I) : ℝ :=
  ∑ v, p v i

/-- Compare a source vertex row with a template row using the fractional labels
of the other vertices. -/
noncomputable def rowLoss (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (v : V) (i : I) : ℝ :=
  ∑ u, ∑ j, p u j * |A v u - B i j|

/-- Ordered discrepancy, in units where each input vertex has mass one. -/
noncomputable def alignmentLoss (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) : ℝ :=
  ∑ v, ∑ i, p v i * rowLoss A B p v i

/-- Total mass whose label changes when fractional labels become integral. -/
def movedMass (p : V → I → ℝ) (label : V → I) : ℝ :=
  ∑ v, (1 - p v (label v))

/-- Exactly the size of the realized fiber, written as a real sum. -/
noncomputable def hardMass (label : V → I) (i : I) : ℝ := by
  classical
  exact ∑ v, if label v = i then 1 else 0

/-- Distance between two template rows with the prescribed label masses. -/
noncomputable def templateDistance (B : I → I → ℝ)
    (p : V → I → ℝ) (i j : I) : ℝ :=
  ∑ k, labelMass p k * |B i k - B j k|

private theorem label_weighted_row_triangle (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (hp : ∀ v i, 0 ≤ p v i) (v : V) (i j : I) :
    templateDistance B p i j ≤ rowLoss A B p v i + rowLoss A B p v j := by
  unfold templateDistance labelMass rowLoss
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp u k)
  rw [abs_sub_comm (A v u) (B i k)]
  exact abs_sub_le _ _ _

private theorem mass_deviation_le (p : V → I → ℝ) (label : V → I)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1) :
    (∑ i, |hardMass label i - labelMass p i|) ≤ 2 * movedMass p label := by
  classical
  have hb (v : V) (i : I) : p v i ≤ 1 := by
    rw [← hn v]
    exact Finset.single_le_sum (fun j _ => hp v j) (Finset.mem_univ i)
  unfold hardMass labelMass movedMass
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ v, |(if label v = i then (1 : ℝ) else 0) - p v i| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hp' :
          (∑ i ∈ Finset.univ.erase (label v), p v i) = 1 - p v (label v) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hn v]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (label v)), ite_eq_left rfl,
        abs_of_nonneg (sub_nonneg.mpr (hb v _))]
      have hrest : (∑ i ∈ Finset.univ.erase (label v),
          |(if label v = i then (1 : ℝ) else 0) - p v i|) =
          ∑ i ∈ Finset.univ.erase (label v), p v i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hi)), zero_sub, abs_neg,
          abs_of_nonneg (hp v i)]
      rw [hrest, hp']
      ring

set_option maxHeartbeats 1100000 in
/-- Choose the minimum-loss label independently at each vertex. Separated
template rows bound both the resulting ordered discrepancy and the L1
difference between the realized and fractional class sizes. -/
theorem exists_hard_alignment
    [Nonempty I] (A : V → V → ℝ) (B : I → I → ℝ) (p : V → I → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hA : ∀ v u, 0 ≤ A v u ∧ A v u ≤ 1)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1)
    (s : ℝ)
    (hsep : ∀ i j, i ≠ j → s ≤ templateDistance B p i j) :
    ∃ label : V → I,
      (∑ v, rowLoss A B p v (label v)) ≤ alignmentLoss A B p ∧
      s * movedMass p label ≤ 2 * alignmentLoss A B p ∧
      (∑ i, |hardMass label i - labelMass p i|) ≤ 2 * movedMass p label ∧
      (∑ v, ∑ u, |A v u - B (label v) (label u)|) ≤
        alignmentLoss A B p + (Fintype.card V : ℝ) * movedMass p label := by
  classical
  have hmin (v : V) : ∃ i, ∀ j, rowLoss A B p v i ≤ rowLoss A B p v j := by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image
      (Finset.univ : Finset I) (rowLoss A B p v) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  let label := fun v => (hmin v).choose
  have hbest (v : V) (j : I) : rowLoss A B p v (label v) ≤ rowLoss A B p v j :=
    (hmin v).choose_spec j
  let av := fun v => ∑ i, p v i * rowLoss A B p v i
  have hle (v : V) : rowLoss A B p v (label v) ≤ av v := by
    calc
      _ = ∑ i, p v i * rowLoss A B p v (label v) := by rw [← Finset.sum_mul, hn v, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbest v i) (hp v i)
  refine ⟨label, Finset.sum_le_sum fun v _ => hle v, ?_, mass_deviation_le p label hp hn, ?_⟩
  · unfold movedMass alignmentLoss
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hleft :
        s * (1-p v (label v)) =
          ∑ i, p v i * (if i = label v then 0 else s) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (label v)), ite_eq_left rfl,
        mul_zero, add_zero]
      have hremove : (∑ i ∈ Finset.univ.erase (label v),
          p v i * (if i = label v then 0 else s)) =
            ∑ i ∈ Finset.univ.erase (label v), p v i * s := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [hremove, ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ _), hn v, mul_comm]
    have hcompare (i : I) : (if i = label v then 0 else s) ≤
        rowLoss A B p v i + rowLoss A B p v (label v) := by
      split
      · unfold rowLoss
        exact add_nonneg
          (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (hp u k) (abs_nonneg _))
          (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (hp u k) (abs_nonneg _))
      · rename_i h
        exact (hsep i (label v) h).trans (label_weighted_row_triangle A B p hp v i (label v))
    rw [hleft]
    calc
      _ ≤ ∑ i, p v i * (rowLoss A B p v i + rowLoss A B p v (label v)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcompare i) (hp v i)
      _ = av v + rowLoss A B p v (label v) := by
        simp only [av, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn v, one_mul]
      _ ≤ 2 * av v := by linarith only [hle v]
  · have hpoint (v u : V) : |A v u - B (label v) (label u)| ≤
        (∑ j, p u j * |A v u - B (label v) j|) + (1 - p u (label u)) := by
      let c := |A v u - B (label v) (label u)|
      have hc0 : 0 ≤ c := abs_nonneg _
      have hc1 : c ≤ 1 := by
        exact abs_le.mpr ⟨by linarith only [(hA v u).1, (hB (label v) (label u)).2],
          by linarith only [(hA v u).2, (hB (label v) (label u)).1]⟩
      have hp1 : p u (label u) ≤ 1 := by
        rw [← hn u]
        exact Finset.single_le_sum (fun j _ => hp u j) (Finset.mem_univ _)
      have hmin : p u (label u) * c ≤ ∑ j, p u j * |A v u - B (label v) j| :=
        Finset.single_le_sum (f := fun j => p u j * |A v u - B (label v) j|)
          (fun j _ => mul_nonneg (hp u j) (abs_nonneg _)) (Finset.mem_univ (label u))
      have hm := mul_le_mul_of_nonneg_left hc1 (sub_nonneg.mpr hp1)
      dsimp [c] at hmin hm
      linarith only [hm, hmin]
    calc
      _ ≤ ∑ v, ∑ u, ((∑ j, p u j * |A v u - B (label v) j|) + (1 - p u (label u))) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hpoint v u
      _ = (∑ v, rowLoss A B p v (label v)) + (Fintype.card V : ℝ) * movedMass p label := by
        simp only [rowLoss, movedMass, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := add_le_add_left (Finset.sum_le_sum fun v _ => hle v) _

private theorem sum_by_labels (f : V → V → I → I → ℝ) :
    (∑ v, ∑ i, ∑ u, ∑ j, f v u i j) = ∑ i, ∑ j, ∑ v, ∑ u, f v u i j := by
  calc
    _ = ∑ i, ∑ v, ∑ u, ∑ j, f v u i j := Finset.sum_comm
    _ = ∑ i, ∑ v, ∑ j, ∑ u, f v u i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Signed discrepancy on a given pair of fractional label classes. -/
def blockError (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (i j : I) : ℝ :=
  ∑ v, ∑ u, p v i * p u j * (A v u - B i j)

/-- A binary template fixes the sign of the error on each class rectangle.
The mixed L1 discrepancy therefore sums its absolute block errors exactly. -/
theorem alignmentLoss_eq_blockErrors (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (hp : ∀ v i, 0 ≤ p v i)
    (hA : ∀ v u, 0 ≤ A v u ∧ A v u ≤ 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) :
    alignmentLoss A B p = ∑ i, ∑ j, |blockError A B p i j| := by
  unfold alignmentLoss rowLoss
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_by_labels (fun v u i j => p v i * p u j * |A v u - B i j|)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold blockError
  rcases hB i j with h | h
  · have hsign (v u : V) : 0 ≤ A v u - B i j := by rw [h, sub_zero]; exact (hA v u).1
    rw [abs_of_nonneg (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (hp v i) (hp u j)) (hsign v u))]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      by rw [abs_of_nonneg (hsign v u)]
  · have hsign (v u : V) : A v u - B i j ≤ 0 := by rw [h]; exact sub_nonpos.mpr (hA v u).2
    rw [abs_of_nonpos (Finset.sum_nonpos fun v _ => Finset.sum_nonpos fun u _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp v i) (hp u j)) (hsign v u))]
    simp only [← Finset.sum_neg_distrib, ← mul_neg]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      by rw [abs_of_nonpos (hsign v u)]

/-- A uniform bound on aligned label rectangles controls the total discrepancy. -/
theorem alignmentLoss_le_of_blockErrors (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (hp : ∀ v i, 0 ≤ p v i)
    (hA : ∀ v u, 0 ≤ A v u ∧ A v u ≤ 1)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (δ : ℝ) (hδ : ∀ i j, |blockError A B p i j| ≤ δ) :
    alignmentLoss A B p ≤ (Fintype.card I : ℝ)^2 * δ := by
  rw [alignmentLoss_eq_blockErrors A B p hp hA hB]
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, δ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hδ i j
    _ = _ := by simp [pow_two, mul_assoc]

/-- Lift a fractional label selection to source vertices by conditional averaging. -/
def mixSelection (p : V → I → ℝ) (x : I → ℝ) (v : V) : ℝ :=
  ∑ i, p v i * x i

/-- Mixing preserves the box and the exact total mass. -/
theorem mixSelection_box_mass (p : V → I → ℝ) (x : I → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∀ v, 0 ≤ mixSelection p x v ∧ mixSelection p x v ≤ 1) ∧
      (∑ v, mixSelection p x v) = ∑ i, labelMass p i * x i := by
  constructor
  · intro v
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp v i) (hx i).1
    · rw [← hn v]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp v i) (hx i).2
  · unfold mixSelection labelMass
    simp only [Finset.sum_mul]
    exact Finset.sum_comm

set_option maxHeartbeats 1200000 in
/-- Energy transfer through a fractional alignment. All pair sums here are
ordered, so dividing this inequality by two gives the unordered graph bound. -/
theorem mixed_selection_energy_error (A : V → V → ℝ) (B : I → I → ℝ)
    (p : V → I → ℝ) (x : I → ℝ) (hp : ∀ v i, 0 ≤ p v i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∑ v, ∑ u, A v u * mixSelection p x v * mixSelection p x u) ≤
      (∑ i, ∑ j, B i j * (labelMass p i * x i) * (labelMass p j * x j)) +
        alignmentLoss A B p := by
  have hA :
      (∑ v, ∑ u, A v u * mixSelection p x v * mixSelection p x u) =
        ∑ v, ∑ i, ∑ u, ∑ j, p v i * p u j * (x i * x j * A v u) := by
    apply Finset.sum_congr rfl
    intro v _
    calc
      _ = ∑ u, ∑ j, ∑ i, A v u * (p v i * x i) * (p u j * x j) := by
        simp only [mixSelection, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ u, ∑ i, ∑ j, p v i * p u j * (x i * x j * A v u) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_comm
  have hB :
      (∑ v, ∑ i, ∑ u, ∑ j, p v i * p u j * (x i * x j * B i j)) =
        ∑ i, ∑ j, B i j * (labelMass p i * x i) * (labelMass p j * x j) := by
    rw [sum_by_labels (fun v u i j => p v i * p u j * (x i * x j * B i j))]
    unfold labelMass
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hLoss :
      alignmentLoss A B p = ∑ v, ∑ i, ∑ u, ∑ j, p v i * p u j * |A v u-B i j| := by
    unfold alignmentLoss rowLoss
    simp only [Finset.mul_sum, mul_assoc]
  rw [hA, ← hB, hLoss]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp v i) (hp u j))
  have hmul : 0 ≤ x i * x j := mul_nonneg (hx i).1 (hx j).1
  have hone : x i * x j ≤ 1 := (mul_le_of_le_one_right (hx i).1 (hx j).2).trans (hx i).2
  have h := (mul_le_mul_of_nonneg_left (le_abs_self (A v u - B i j)) hmul).trans
    (mul_le_of_le_one_left (abs_nonneg (A v u - B i j)) hone)
  linarith only [h]

open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier (edgeIndicator bilinear twice_energy)

/-- A template's occupied label masses give a sparse floor-half after
a fractional alignment when their unordered margin pays the loss. -/
theorem sparse_floor_of_fractional_alignment [LinearOrder V] [LinearOrder I]
    (G : Finset (V × V)) (H : Finset (I × I)) (hG : Ordered G) (hH : Ordered H)
    (hN : 0 < Fintype.card V) (p : V → I → ℝ) (x : I → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hm : (∑ i, labelMass p i * x i) = (Fintype.card V : ℝ)/2)
    (hcost : energy H (fun i => labelMass p i * x i) +
      alignmentLoss (edgeIndicator G) (edgeIndicator H) p / 2 ≤ (Fintype.card V : ℝ)^2/50) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((inducedEdges G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2/50 := by
  have hf := mixSelection_box_mass p x hp hn hx
  have hhalf : FractionalHalf (mixSelection p x) := ⟨hf.1, hf.2.trans hm⟩
  have he := mixed_selection_energy_error (edgeIndicator G) (edgeIndicator H) p x hp hx
  change bilinear G (mixSelection p x) (mixSelection p x) ≤
    bilinear H (fun i => labelMass p i * x i) (fun i => labelMass p i * x i) +
      alignmentLoss (edgeIndicator G) (edgeIndicator H) p at he
  rw [twice_energy G hG, twice_energy H hH] at he
  exact round_fractional_half G hG hN _ hhalf (by linarith only [hcost, he])

private theorem bit_box {U : Type*} (J : SimpleGraph U) (u v : U) :
    0 ≤ bit J u v ∧ bit J u v ≤ 1 := by
  classical
  unfold bit
  split <;> norm_num

/-- Hard graph labels within the explicit ordered and unordered error budget.
The same labeling has controlled L1 deviation from the fractional masses. -/
theorem exists_graph_alignment [LinearOrder V] [Nonempty I]
    (G : SimpleGraph V) (H : SimpleGraph I) (p : V → I → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hn : ∀ v, ∑ i, p v i = 1)
    (s : ℝ) (hs : 0 < s) (hsep : ∀ i j, i ≠ j → s ≤ templateDistance (bit H) p i j) :
    let D := alignmentLoss (bit G) (bit H) p
    ∃ label : V → I,
      (∑ i, |hardMass label i - labelMass p i|) ≤ 4*D/s ∧
      (unorderedEdits G (H.comap label) : ℝ) ≤ D/2 + (Fintype.card V : ℝ)*D/s := by
  classical
  obtain ⟨label, _, hmass, hdev, hedit⟩ :=
    exists_hard_alignment (bit G) (bit H) p hp hn (bit_box G) (bit_box H) s hsep
  let D := alignmentLoss (bit G) (bit H) p
  have hm : movedMass p label ≤ 2*D/s := (le_div_iff₀ hs).2 (by linarith only [hmass])
  refine ⟨label, hdev.trans ?_, ?_⟩
  · calc
      _ ≤ 2 * (2*D/s) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  · change orderedEdits G (H.comap label) ≤ D + (Fintype.card V : ℝ)*movedMass p label at hedit
    rw [orderedEdits_eq_twice_unordered] at hedit
    have h := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ _)
    have hd : (Fintype.card V : ℝ)*(2*D/s) = 2*((Fintype.card V : ℝ)*D/s) := by ring
    change (unorderedEdits G (H.comap label) : ℝ) ≤ D/2 + (Fintype.card V : ℝ)*D/s
    linarith only [hedit, h, hd]

end Erdos128Research.Clebsch.FractionalTemplateAlignment
