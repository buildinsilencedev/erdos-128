import InsertionLaw

namespace Insertion
open Finset AstraA
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {w : V → ℝ} {G : Graph V} {N : Finset V} {β δ : ℝ}

def nbr (G : Graph V) (w : V → ℝ) (i : V) :=
  univ.filter fun j => 0 < w j ∧ G.adj i j
def meet (G : Graph V) (w : V → ℝ) (i : V) (J : Finset V) :=
  (nbr G w i).filter fun j => ∃ k ∈ J, G.adj k j
def enlarged (G : Graph V) (w : V → ℝ) (i : V) (J : Finset V) :=
  J ∪ (nbr G w i \ meet G w i J)

theorem degreeSum (i : V) {s : V → ℝ} (hs : Exchange.Half w s) :
    D G s i = ∑ j ∈ nbr G w i, s j := by
  unfold D M
  rw [← sum_subset (subset_univ (nbr G w i)) (f := cut (G.adj i) s)]
  · exact sum_congr rfl fun _ h => ite_eq_left (mem_filter.mp h).2.2
  · intro j _ h
    by_cases e : G.adj i j
    · have hz : ¬ 0 < w j := fun ht => h (mem_filter.mpr ⟨mem_univ _,ht,e⟩)
      have hz' : s j = 0 := by linarith [(hs.1 j).1,(hs.1 j).2]
      simp [cut,hz']
    · simp [cut,e]

theorem overlap (L p : Corner G w β → ℝ)
    (hp : ∀ s, 0 ≤ p s)
    (eq : ∀ i, 0 < w i → ∑ s, p s*price G s.val (L s) i =
        κ p L+δ*((∑ j ∈ N, w j)-(if i ∈ N then 1 else 0)))
    (ins : ∀ I : Finset V, Indep G I → (∀ i ∈ I, 0 < w i) →
        κ p L-δ*(1-(∑ j ∈ N, w j))-(∑ i ∈ I ∩ N, avg p i) ≤
          ∑ s, p s*max (L s-(∑ i ∈ I, s.val i)) 0)
    (i : V) (hi : 0 < w i) (J : Finset V) (hj : Indep G J) (hjw : ∀ j ∈ J, 0 < w j)
    (hd : ∀ j ∈ J, ¬ G.adj i j) :
    (∑ s, p s*min (price G s.val (L s) i) (∑ j ∈ J, s.val j)) ≤
      (∑ j ∈ meet G w i J, avg p j) + δ*(1-(if i ∈ N then 1 else 0)) +
      (∑ j ∈ enlarged G w i J ∩ N, avg p j) := by
  let B := nbr G w i \ meet G w i J
  have hn (j) (h : j ∈ B) := (mem_filter.mp (mem_sdiff.mp h).1).2
  have no (j k) (h : j ∈ J) (e : k ∈ B) : ¬ G.adj j k :=
    fun a => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨(mem_sdiff.mp e).1,j,h,a⟩)
  have hi' : Indep G (enlarged G w i J) := by
    intro j h k e
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp e with e|e
    · exact hj j h k e
    · exact no j k h e
    · exact fun a => no k j e h (G.symm a)
    · exact fun a => G.free (hn j h).2 (hn k e).2 a
  have hw' : ∀ j ∈ enlarged G w i J, 0 < w j := by
    intro j h
    rcases mem_union.mp h with h|h
    · exact hjw _ h
    · exact (hn _ h).1
  have hdis : Disjoint J B := disjoint_left.mpr fun j h e => hd j h (hn j e).2
  have hb (s : Corner G w β) :
      max (L s-(∑ j ∈ enlarged G w i J, s.val j)) 0 +
      min (price G s.val (L s) i) (∑ j ∈ J, s.val j) ≤
      price G s.val (L s) i + (∑ j ∈ meet G w i J, s.val j) := by
    have hm : 0 ≤ ∑ j ∈ meet G w i J, s.val j := sum_nonneg fun j _ => (s.property.1.1 j).1
    have h := sum_inter_add_sum_sdiff (nbr G w i) (meet G w i J) s.val
    rw [inter_eq_right.mpr (show meet G w i J ⊆ nbr G w i from filter_subset _ _),← degreeSum i s.property.1] at h
    change max (L s-(∑ j ∈ J ∪ B, s.val j)) 0 + _ ≤ _
    change (∑ j ∈ meet G w i J, s.val j) + (∑ j ∈ B, s.val j) = _ at h
    rw [sum_union hdis,← le_sub_iff_add_le]
    apply max_le
    · have e : L s - D G s.val i ≤ price G s.val (L s) i := le_max_left _ _
      linarith only [h,e,min_le_right (price G s.val (L s) i) (∑ j ∈ J, s.val j)]
    · linarith only [hm,min_le_left (price G s.val (L s) i) (∑ j ∈ J, s.val j)]
  have hs := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (hb s) (hp s)
  simp only [mul_add,sum_add_distrib,mul_sum] at hs
  have hm : (∑ j ∈ meet G w i J, avg p j) =
      ∑ s, ∑ j ∈ meet G w i J, p s*s.val j := sum_comm
  linarith only [hm,hs,eq i hi,ins _ hi' hw']

#check @overlap
#print axioms overlap
end
end Insertion
