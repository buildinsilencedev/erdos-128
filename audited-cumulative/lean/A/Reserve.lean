import Mathlib.Algebra.BigOperators.Field
import A.Expansion
import B.Flow

noncomputable section
open Finset
open scoped Classical
namespace AstraA
variable {V : Type*} [Fintype V] {G : Graph V} {w : V → ℝ} {α δ : ℝ}

lemma cutSum (S : Finset V) (w : V → ℝ) :
    M (cut (· ∈ S) w) = ∑ i ∈ S, w i := by
  unfold M
  rw [←sum_subset (subset_univ S) (f := cut (· ∈ S) w) (by intro i _ hi; simp [cut,hi])]
  exact sum_congr rfl fun i hi => ite_eq_left hi

lemma residualHall (ha : MaxI G w α) (hm : M w = 1) (hw : ∀ i, 0 < w i)
    (hf : Fail G w) (hh : Hered G w) (z : V → ℝ) (hz : 0 ≤ z)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 3/(5*α)*l)
    (hb : ∀ i, l*w i ≤ z i ∧ z i ≤ u*w i)
    (X Y : Finset V) (hxy : ∀ i ∈ X, ∀ j ∈ Y, ¬ G.adj i j) :
    (∑ i ∈ X, z i) + (∑ j ∈ Y, z j) ≤ ∑ i, z i := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  let S := X ∩ Y
  let x := cut (· ∈ S) w
  have hx : 0 ≤ x := cut0 _ hw0
  have hxu : x ≤ w := cutle _ hw0
  have hmbr (i : V) (hi : 0 < x i) : i ∈ X ∧ i ∈ Y := by
    simp only [x,cut,S,mem_inter] at hi
    split at hi
    · assumption
    · linarith
  have hi : Ind G x := fun i j h1 h2 => hxy i (hmbr i h1).1 j (hmbr j h2).2
  have hsat : ∀ i, 0 < x i → x i = w i := by
    intro i hip
    simp [x,cut,S,hmbr i hip]
  have hs : ∑ i ∈ S, z i ≤ ∑ i ∈ (X∪Y)ᶜ, z i := by
    have h1 : ∑ i ∈ S, z i ≤ u*M x := by
      unfold x
      rw [cutSum,mul_sum]
      exact sum_le_sum fun i _ => (hb i).2
    rcases (M0 hx).eq_or_lt with he|he
    · rw [←he,mul_zero] at h1
      exact h1.trans (sum_nonneg fun i _ => hz i)
    have h2 := expansion ha hm hw0 hf hh hx hxu hi he hsat
    have h3 : l * M (cut (Near G x) w) ≤ ∑ i ∈ (X∪Y)ᶜ, z i := by
      rw [←cutSum]
      unfold M
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hn : Near G x i
      · obtain ⟨j,hj,hji⟩ := hn
        have hm' := hmbr j hj
        have hn' : i ∉ X ∪ Y := by
          intro h
          rcases mem_union.mp h with h|h
          · exact hxy i h j hm'.2 (G.symm hji)
          · exact hxy j hm'.1 i h hji
        rw [show cut (Near G x) w i = w i from ite_eq_left ⟨j,hj,hji⟩,
          show cut (· ∈ (X∪Y)ᶜ) z i = z i from ite_eq_left (mem_compl.mpr hn')]
        exact (hb i).1
      · rw [show cut (Near G x) w i = 0 from ite_eq_right hn,mul_zero]
        exact cut0 _ hz i
    linarith only [h1,h3,mul_le_mul_of_nonneg_right hu he.le,mul_le_mul_of_nonneg_left h2.le hl]
  rw [←sum_union_inter,←sum_add_sum_compl (X ∪ Y)]
  exact add_le_add le_rfl hs


lemma route (z : V → ℝ) (hz : 0 ≤ z)
    (hall : ∀ X Y : Finset V, (∀ i ∈ X, ∀ j ∈ Y, ¬ G.adj i j) →
      (∑ i ∈ X, z i) + (∑ j ∈ Y, z j) ≤ ∑ i, z i) :
    ∃ P : V → V → ℝ, (∀ i j, 0 ≤ P i j ∧ (¬G.adj i j → P i j = 0)) ∧
      (∀ i, ∑ j, P i j = z i) ∧ (∀ j, ∑ i, P i j = z j) := by
  let U := fun i j => if G.adj i j then M z else 0
  have hU : ∀ i j, 0 ≤ U i j := by
    intro i j
    unfold U
    split
    · exact M0 hz
    · exact le_rfl
  have hcut : ∀ X Y : Finset V, (∑ i ∈ X, z i) + (∑ j ∈ Y, z j) - (∑ i, z i)
      ≤ Astra.rect U X Y - Astra.rect (fun _ _ => (0:ℝ)) Xᶜ Yᶜ := by
    intro X Y
    simp only [Astra.rect,sum_const_zero,sub_zero]
    by_cases h : ∀ i ∈ X, ∀ j ∈ Y, ¬ G.adj i j
    · exact (sub_nonpos.mpr (hall _ _ h)).trans
        (sum_nonneg fun i _ => sum_nonneg fun j _ => hU i j)
    push Not at h
    obtain ⟨i,hi,j,hj,hij⟩ := h
    have h1 : M z ≤ ∑ k ∈ X, ∑ r ∈ Y, U k r := by
      have he : M z = U i j := (ite_eq_left hij).symm
      rw [he]
      exact (single_le_sum (f := U i) (fun r _ => hU i r) hj).trans
        (single_le_sum (f := fun k => ∑ r ∈ Y, U k r)
          (fun k _ => sum_nonneg fun r _ => hU k r) hi)
    have hl (S : Finset V) : ∑ i ∈ S, z i ≤ M z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hz i)
    change _ + _ - M z ≤ _
    linarith [hl X,hl Y]
  obtain ⟨P,hP,hr,hc⟩ := Astra.transport z z (fun _ _ => 0) U rfl hU hcut
  exact ⟨P,fun i j => ⟨(hP i j).1,fun h => le_antisymm
    ((hP i j).2.trans_eq (ite_eq_right h)) (hP i j).1⟩,hr,hc⟩


def floorEntry (G : Graph V) (w : V → ℝ) (k : ℝ) (i j : V) :=
  k*w i*cut (G.adj i) w j

def reserve (α δ : ℝ) := (3/5-α)/(α*(3/5-δ))

/-- The symmetric reserve holds for every δ below all degrees, in particular
their minimum. No simultaneous upper capacity is claimed. -/
theorem symmetricReserve (ha : MaxI G w α) (hm : M w = 1) (hw : ∀ i, 0 < w i)
    (hf : Fail G w) (hh : Hered G w) (hd : ∀ i, δ ≤ D G w i) :
    ∃ P : V → V → ℝ, (∀ i j, P i j = P j i) ∧
       (∀ i j, floorEntry G w (reserve α δ) i j ≤ P i j) ∧
       (∀ i j, ¬ G.adj i j → P i j = 0) ∧ (∀ i, ∑ j, P i j = w i) := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  obtain ⟨hal,hau⟩ := bounds ha hm hw0 hf
  obtain ⟨i,_⟩ := nonempty (show 0 < M w by linarith)
  have hda := (hd i).trans (degree ha hw0 i)
  have hap : 0 < α := by linarith
  have hdp : 0 < 3/5-δ := by linarith
  let k := reserve α δ
  have hk : 0 ≤ k := div_nonneg (by linarith) (mul_pos hap hdp).le
  have he : k*(α*(3/5-δ)) = 3/5-α := div_mul_cancel₀ _ (mul_pos hap hdp).ne'
  have hl : 0 ≤ 1-k*α := by
    apply nonneg_of_mul_nonneg_left _ hdp
    linarith
  have hu : 1-k*δ ≤ 3/(5*α)*(1-k*α) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 5*α)]
    linarith
  let z := fun i => (1-k*D G w i)*w i
  have hz : ∀ i, (1-k*α)*w i ≤ z i ∧ z i ≤ (1-k*δ)*w i := by
    intro j
    constructor <;> apply mul_le_mul_of_nonneg_right _ (hw j).le
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (degree ha hw0 j) hk) _
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hd j) hk) _
  have hz0 : 0 ≤ z := fun j => (mul_nonneg hl (hw j).le).trans (hz j).1
  obtain ⟨P,hP,hr,hc⟩ := route z hz0 (residualHall ha hm hw hf hh z hz0 _ _ hl hu hz)
  refine ⟨fun i j => floorEntry G w k i j + (P i j + P j i)/2,?_,?_,?_,?_⟩
  · intro j r
    simp only [floorEntry,cut,show G.adj r j ↔ G.adj j r from ⟨G.symm,G.symm⟩]
    split <;> ring
  · intro j r
    apply le_add_of_nonneg_right
    exact div_nonneg (add_nonneg (hP _ _).1 (hP _ _).1) (by norm_num)
  · intro j r h
    simp [floorEntry,cut,h,(hP j r).2 h,(hP r j).2 (fun h' => h (G.symm h'))]
  · intro j
    simp only [floorEntry,sum_add_distrib,←mul_sum,←sum_div,hr,hc]
    change k*w j*D G w j + (z j + z j)/2 = w j
    unfold z
    ring

#print axioms existsMaxI
#print axioms quota4
#print axioms mantel
#print axioms quota
#print axioms large
#print axioms razborov
#print axioms bounds
#print axioms expansion
#print axioms symmetricReserve
end AstraA

