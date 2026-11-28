import clebsch.MassTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

namespace Erdos128Research.Clebsch

noncomputable def totalVariation {V : Type*} [Fintype V] (u w : V → ℝ) : ℝ :=
  (∑ v, |u v - w v|) / 2

private theorem energy_gain {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (V × V)) (he : ∀ e ∈ edges, e.1 < e.2)
    (z y : V → ℝ) (hz : ∀ v, 0 ≤ z v ∧ z v ≤ y v) :
    energy edges y - energy edges z ≤ (∑ v, (y v - z v)) * (∑ v, y v) := by
  let f := fun p : V × V => (y p.1 - z p.1) * y p.2
  let rev := edges.image Prod.swap
  have hne : Disjoint edges rev := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact (he q hq).not_gt (he q.swap hp)
  have hsum : (∑ p ∈ edges ∪ rev, f p) = ∑ p ∈ edges, (f p + f p.swap) := by
    rw [Finset.sum_union hne, Finset.sum_add_distrib, Finset.sum_image]
    exact Prod.swap_injective.injOn
  calc
    energy edges y - energy edges z ≤ ∑ p ∈ edges, (f p + f p.swap) := by
      unfold energy
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro p _
      dsimp [f]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hz p.1).2) (sub_nonneg.mpr (hz p.2).2)]
    _ = ∑ p ∈ edges ∪ rev, f p := hsum.symm
    _ ≤ ∑ p, f p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro p _ _
      exact mul_nonneg (sub_nonneg.mpr (hz p.1).2) ((hz p.2).1.trans (hz p.2).2))
    _ = _ := by simp only [Fintype.sum_prod_type, f, ← Finset.mul_sum, ← Finset.sum_mul]

/-- A feasible half can be moved to new normalized capacities at energy cost at most TV/2. -/
theorem transfer_half_tv {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (V × V)) (he : ∀ e ∈ edges, e.1 < e.2)
    (u w x : V → ℝ) (hu : ∑ v, u v = 1) (hw : ∑ v, w v = 1)
    (hwn : ∀ v, 0 ≤ w v) (hx : Feasible u x (1 / 2)) :
    ∃ y, Feasible w y (1 / 2) ∧
      energy edges y ≤ energy edges x + totalVariation u w / 2 := by
  classical
  let z := fun v => min (x v) (w v)
  have hz : ∀ v, 0 ≤ z v ∧ z v ≤ x v ∧ z v ≤ w v :=
    fun v => ⟨le_min (hx.1 v).1 (hwn v), min_le_left _ _, min_le_right _ _⟩
  let s := ∑ v, z v
  have hs : s ≤ 1 / 2 := (Finset.sum_le_sum fun v _ => (hz v).2.1).trans_eq hx.2
  let r := (1 / 2 - s) / (1 - s)
  have hden : 0 < 1 - s := by linarith
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs) hden.le, (div_le_one hden).mpr (by linarith)⟩
  let y := fun v => z v + r * (w v - z v)
  have hzy : ∀ v, 0 ≤ z v ∧ z v ≤ y v ∧ y v ≤ w v := by
    intro v
    refine ⟨(hz v).1, ?_, ?_⟩
    · dsimp [y]
      linarith [mul_nonneg hr.1 (sub_nonneg.mpr (hz v).2.2)]
    · dsimp [y]
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hz v).2.2) hr.2]
  have hy : Feasible w y (1 / 2) := by
    refine ⟨fun v => ⟨(hzy v).1.trans (hzy v).2.1, (hzy v).2.2⟩, ?_⟩
    simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw]
    change s + r * (1 - s) = 1 / 2
    rw [show r * (1 - s) = 1 / 2 - s from div_mul_cancel₀ _ hden.ne']
    ring
  have hloss : ∑ v, (x v - z v) ≤ totalVariation u w := by
    calc
      _ ≤ ∑ v, (|u v - w v| + (u v - w v)) / 2 := by
        apply Finset.sum_le_sum
        intro v _
        have ha := le_abs_self (u v - w v)
        have hb := neg_le_abs (u v - w v)
        by_cases h : x v ≤ w v
        · simp only [z, min_eq_left h]
          linarith
        · simp only [z, min_eq_right (le_of_not_ge h)]
          linarith [(hx.1 v).2]
      _ = _ := by
        simp only [totalVariation, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, hu, hw, sub_self, add_zero]
  have hmono : energy edges z ≤ energy edges x := by
    apply Finset.sum_le_sum
    intro p _
    exact mul_le_mul (hz p.1).2.1 (hz p.2).2.1 (hz p.2).1 (hx.1 p.1).1
  have hcost := energy_gain edges he z y (fun v => ⟨(hzy v).1, (hzy v).2.1⟩)
  rw [hy.2, Finset.sum_sub_distrib, hy.2] at hcost
  rw [Finset.sum_sub_distrib, hx.2] at hloss
  exact ⟨y, hy, by linarith⟩


def clebschLeaves : Finset (Fin 16) := {1, 2, 4, 8, 15}

def clebschCenter : Finset (Fin 16) := insert 0 clebschLeaves

noncomputable def coneMass (w : Fin 16 → ℝ) : ℝ := ∑ v ∈ clebschCenter, w v

noncomputable def petersenBalanced (w : Fin 16 → ℝ) (v : Fin 16) : ℝ :=
  if v ∈ clebschCenter then w v else (1 - coneMass w) / 10

private theorem balanced_total (w : Fin 16 → ℝ) :
    ∑ v, petersenBalanced w v = 1 := by
  classical
  let c := (1 - coneMass w) / 10
  have hcard : clebschCenterᶜ.card = 10 := by decide
  calc
    _ = (∑ v ∈ clebschCenter, petersenBalanced w v) +
        ∑ v ∈ clebschCenterᶜ, petersenBalanced w v :=
      (Finset.sum_add_sum_compl _ _).symm
    _ = coneMass w + ∑ _v ∈ clebschCenterᶜ, c := by
      congr 1
    _ = _ := by simp [hcard, c]; ring

-- The last slot is the endpoint that can be omitted or partly filled.
private def slot (l : Fin 5) : Fin 8 → Fin 16 :=
  ![![0, 1, 6, 7, 10, 11, 12, 13],
    ![0, 2, 5, 7, 9, 11, 12, 14],
    ![0, 4, 3, 7, 9, 13, 10, 14],
    ![0, 8, 3, 11, 5, 13, 6, 14],
    ![0, 15, 3, 12, 5, 10, 6, 9]] l

private theorem slot_injective (l : Fin 5) : Function.Injective (slot l) := by
  have h : ∀ (l : Fin 5) (i j : Fin 8), slot l i = slot l j → i = j := by decide
  exact h l

private def slotEmbedding (l : Fin 5) : Fin 8 ↪ Fin 16 := ⟨slot l, slot_injective l⟩
private def slotSet (l : Fin 5) : Finset (Fin 16) := Finset.univ.map (slotEmbedding l)
private def templateEdges : Finset (Fin 8 × Fin 8) := {(0, 1), (2, 3), (4, 5), (6, 7)}

private theorem leaf_slots (v : Fin 16) (hv : v ∈ clebschLeaves) :
    ∃ l : Fin 5, slot l 1 = v := by
  have h : ∀ v : Fin 16, v ∈ clebschLeaves → ∃ l : Fin 5, slot l 1 = v := by decide
  exact h v hv

private theorem slot_root (l : Fin 5) : slot l 0 = 0 := by
  exact (by decide : ∀ k : Fin 5, slot k 0 = 0) l

private theorem slot_leaf (l : Fin 5) : slot l 1 ∈ clebschLeaves := by
  exact (by decide : ∀ k : Fin 5, slot k 1 ∈ clebschLeaves) l

private theorem slot_petersen (l : Fin 5) (k : Fin 8) (hk : 2 ≤ k.val) :
    slot l k ∉ clebschCenter := by
  exact (by decide : ∀ (l : Fin 5) (k : Fin 8), 2 ≤ k.val → slot l k ∉ clebschCenter) l k hk

private theorem slot_edges (l : Fin 5) :
    clebschEdges.filter (fun e => e.1 ∈ slotSet l ∧ e.2 ∈ slotSet l) =
      templateEdges.map ((slotEmbedding l).prodMap (slotEmbedding l)) := by
  exact (by decide +kernel : ∀ l : Fin 5,
    clebschEdges.filter (fun e => e.1 ∈ slotSet l ∧ e.2 ∈ slotSet l) =
      templateEdges.map ((slotEmbedding l).prodMap (slotEmbedding l))) l

private noncomputable def placed (l : Fin 5) (z : Fin 8 → ℝ) (v : Fin 16) : ℝ :=
  if v ∈ slotSet l then z (Function.invFun (slot l) v) else 0

private theorem placed_slot (l : Fin 5) (z : Fin 8 → ℝ) (k : Fin 8) :
    placed l z (slot l k) = z k := by
  have hk : slot l k ∈ slotSet l :=
    Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  rw [placed, ite_eq_left hk, Function.leftInverse_invFun (slot_injective l) k]

private theorem placed_sum (l : Fin 5) (z : Fin 8 → ℝ) :
    ∑ v, placed l z v = ∑ k, z k := by
  have hs : ∑ v ∈ slotSet l, placed l z v = ∑ v, placed l z v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    simp [placed, hv]
  rw [← hs, slotSet, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k _
  exact placed_slot l z k

private theorem placed_energy (l : Fin 5) (z : Fin 8 → ℝ) :
    energy clebschEdges (placed l z) = energy templateEdges z := by
  unfold energy
  let s := clebschEdges.filter (fun e => e.1 ∈ slotSet l ∧ e.2 ∈ slotSet l)
  have hs : (∑ e ∈ s, placed l z e.1 * placed l z e.2) =
      ∑ e ∈ clebschEdges, placed l z e.1 * placed l z e.2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hn
    by_cases h1 : e.1 ∈ slotSet l
    · have h2 : e.2 ∉ slotSet l := fun h => hn (Finset.mem_filter.mpr ⟨he, h1, h⟩)
      simp [placed, h2]
    · simp [placed, h1]
  rw [← hs, show s = _ from slot_edges l, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change placed l z (slot l e.1) * placed l z (slot l e.2) = _
  rw [placed_slot, placed_slot]

/-- The three fill amounts satisfy both witness constraints and the exact balanced cost bound. -/
theorem balanced_fill (t a b : ℝ) (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hleaf : (t - a) / 5 ≤ b) :
    let c := (1 - t) / 10
    ∃ A B R : ℝ, (0 ≤ A ∧ A ≤ a) ∧ (0 ≤ B ∧ B ≤ b) ∧ (0 ≤ R ∧ R ≤ c) ∧
      A + B + R = t / 2 ∧ 2 * c^2 + A * B + c * R ≤ 1 / 50 - t / 100 - t^2 / 100 := by
  dsimp only
  let c := (1 - t) / 10
  change ∃ A B R : ℝ, (0 ≤ A ∧ A ≤ a) ∧ (0 ≤ B ∧ B ≤ b) ∧ (0 ≤ R ∧ R ≤ c) ∧
      A + B + R = t / 2 ∧ 2 * c^2 + A * B + c * R ≤ 1 / 50 - t / 100 - t^2 / 100
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hquad : t^2 / 16 ≤ 3 * c * t / 10 := by
    have hu : 0 ≤ 3 * c / 10 - t / 16 := by dsimp [c]; linarith
    nlinarith [mul_nonneg hu ht]
  have hidentity : 2 * c^2 + 3 * c * t / 10 = 1 / 50 - t / 100 - t^2 / 100 := by
    dsimp [c]
    ring
  rw [← hidentity]
  by_cases hlarge : t / 2 ≤ a
  · exact ⟨t / 2, 0, 0, ⟨by linarith, hlarge⟩, ⟨le_rfl, hb⟩, ⟨le_rfl, hc⟩,
      by ring, by nlinarith [mul_nonneg hc ht]⟩
  by_cases hboth : t / 2 ≤ a + b
  · refine ⟨a, t / 2 - a, 0, ⟨ha, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨le_rfl, hc⟩,
      by ring, ?_⟩
    have hp : a * (t / 2 - a) ≤ t^2 / 16 := by nlinarith [sq_nonneg (a - t / 4)]
    linarith
  have hR : 0 ≤ t / 2 - a - b := by linarith
  have hRc : t / 2 - a - b ≤ c := by dsimp [c]; linarith
  refine ⟨a, b, t / 2 - a - b, ⟨ha, le_rfl⟩, ⟨hb, le_rfl⟩, ⟨hR, hRc⟩, by ring, ?_⟩
  by_cases hac : a ≤ c
  · have h₁ : 0 ≤ 4 * c / 5 - (t - a) / 5 := by dsimp [c]; linarith
    have h₂ := mul_nonneg ha h₁
    have h₃ := mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hleaf)
    nlinarith
  · have hp : a * (t / 2 - a) ≤ t^2 / 16 := by nlinarith [sq_nonneg (a - t / 4)]
    have hle := mul_le_mul_of_nonneg_right (le_of_not_ge hac) hR
    nlinarith


/-- Balancing the ten Petersen vertices yields a half with the extra linear slack. -/
theorem balanced_petersen_half (w : Fin 16 → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ht : coneMass w ≤ 1 / 4) :
    ∃ x, Feasible (petersenBalanced w) x (1 / 2) ∧
      energy clebschEdges x ≤ 1 / 50 - coneMass w / 100 - (coneMass w)^2 / 100 := by
  classical
  let t := coneMass w
  let c := (1 - t) / 10
  let a := w 0
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hw v
  have hc : 0 ≤ c := by dsimp [c]; linarith
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
    (fun l => w (slot l 1)) Finset.univ_nonempty
  let b := w (slot l 1)
  have hleaf : (t - a) / 5 ≤ b := by
    have hparts : t = a + ∑ v ∈ clebschLeaves, w v := by
      unfold t coneMass clebschCenter
      rw [Finset.sum_insert (by decide : (0 : Fin 16) ∉ clebschLeaves)]
    have hsum : (∑ v ∈ clebschLeaves, w v) ≤ 5 * b := by
      calc
        _ ≤ ∑ _v ∈ clebschLeaves, b := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨l', hl'⟩ := leaf_slots v hv
          rw [← hl']
          exact hl l' (Finset.mem_univ _)
        _ = _ := by
          simp [show clebschLeaves.card = 5 from by decide]
    linarith
  obtain ⟨A, B, R, hA, hB, hR, hfill, hcost⟩ :=
    balanced_fill t a b ht0 ht (hw 0) (hw (slot l 1)) hleaf
  let z : Fin 8 → ℝ := ![A, B, c, c, c, c, c, R]
  have hz (k : Fin 8) : 0 ≤ z k ∧ z k ≤ petersenBalanced w (slot l k) := by
    by_cases h0 : k = 0
    · subst k
      simpa [z, slot_root, petersenBalanced, clebschCenter, a] using hA
    by_cases h1 : k = 1
    · subst k
      have hlmem : slot l 1 ∈ clebschCenter := Finset.mem_insert_of_mem (slot_leaf l)
      simpa [z, petersenBalanced, hlmem, b] using hB
    have hk : 2 ≤ k.val := by omega
    have hval : petersenBalanced w (slot l k) = c :=
      ite_eq_right (slot_petersen l k hk)
    rw [hval]
    have hcR : 0 ≤ z 7 ∧ z 7 ≤ c := by simpa [z, c] using hR
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hcR | exact ⟨hc, le_rfl⟩
  refine ⟨placed l z, ⟨?_, ?_⟩, ?_⟩
  · intro v
    by_cases hm : v ∈ slotSet l
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hm
      exact (placed_slot l z k).symm ▸ hz k
    · have hn : 0 ≤ petersenBalanced w v := by
        by_cases hv : v ∈ clebschCenter
        · simpa [petersenBalanced, hv] using hw v
        · simpa [petersenBalanced, hv, t, c] using hc
      simpa [placed, hm] using hn
  · rw [placed_sum]
    have hzsum : (∑ k, z k) = A + B + 5 * c + R := by
      simp [z, Fin.sum_univ_succ]
      ring
    rw [hzsum]
    dsimp [c]
    linarith
  · rw [placed_energy]
    have htemplate : energy templateEdges z = 2 * c^2 + A * B + c * R := by
      norm_num [energy, templateEdges, z, Fin.ext_iff]
      ring
    rw [htemplate]
    exact hcost

/-- The rooted Petersen cone satisfies the sparse-half estimate with quadratic slack. -/
theorem petersen_cone_half (w : Fin 16 → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hm : ∑ v, w v = 1)
    (ht : coneMass w ≤ 1 / 4)
    (hd : totalVariation (petersenBalanced w) w ≤ coneMass w / 50) :
    ∃ x, Feasible w x (1 / 2) ∧
      energy clebschEdges x ≤ 1 / 50 - (coneMass w)^2 / 100 := by
  obtain ⟨x, hx, hcost⟩ := balanced_petersen_half w hw ht
  have he : ∀ e ∈ clebschEdges, e.1 < e.2 := fun e h => (Finset.mem_filter.mp h).2.1
  obtain ⟨y, hy, hgain⟩ := transfer_half_tv clebschEdges he (petersenBalanced w) w x
    (balanced_total w) hm hw hx
  exact ⟨y, hy, by linarith⟩

/-- Integer cluster counts in the cone admit a sparse floor-half with the same normalized slack. -/
theorem petersen_cone_blowup (cap : Fin 16 → ℕ) (N : ℕ) (hN : 0 < N)
    (htotal : ∑ v, cap v = N)
    (ht : coneMass (fun v => (cap v : ℝ) / N) ≤ 1 / 4)
    (hd : totalVariation (petersenBalanced (fun v => (cap v : ℝ) / N))
      (fun v => (cap v : ℝ) / N) ≤ coneMass (fun v => (cap v : ℝ) / N) / 50) :
    ∃ k : Fin 16 → ℕ, (∀ v, k v ≤ cap v) ∧ (∑ v, k v) = N / 2 ∧
      (Fintype.card (Σ e : ↥clebschEdges, Fin (k e.val.1) × Fin (k e.val.2)) : ℝ) ≤
        (N : ℝ)^2 * (1 / 50 - (coneMass (fun v => (cap v : ℝ) / N))^2 / 100) := by
  let w : Fin 16 → ℝ := fun v => (cap v : ℝ) / N
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hw : ∑ v, w v = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, htotal]
    exact mul_inv_cancel₀ hNr.ne'
  obtain ⟨x, hx, hbound⟩ := petersen_cone_half w (fun v => by dsimp [w]; positivity) hw ht hd
  have hloop : ∀ e ∈ clebschEdges, e.1 ≠ e.2 :=
    fun e h => ne_of_lt (Finset.mem_filter.mp h).2.1
  obtain ⟨k, hk, hsum, hround⟩ := round_blowup_half clebschEdges hloop cap N (N / 2)
    hN (by omega) hx
  refine ⟨k, hk, hsum, ?_⟩
  rw [blowup_edge_count]
  exact hround.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg (N : ℝ)))

#print axioms transfer_half_tv
#print axioms balanced_fill
#print axioms balanced_petersen_half
#print axioms petersen_cone_half
#print axioms petersen_cone_blowup

end Erdos128Research.Clebsch
