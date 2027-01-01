import A.Expansion
import InsertionMini
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace BlockGate
open Finset Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

open AstraA
def stable (G : Graph V) (A : Finset V) := ∀ i ∈ A, ∀ j ∈ A, ¬G.adj i j
def row (G : Graph V) (i : V) := univ.filter (G.adj i)

theorem structureRows (G : Graph V) (A : Finset V) (a : stable G A)
    (proper : ∃ j, j ∉ A)
    (sat : ∀ i j, i ≠ j → ¬G.adj i j → ∃ k, G.adj i k ∧ G.adj j k) :
    (∀ i ∈ A, (row G i).Nonempty ∧ stable G (row G i) ∧ Disjoint A (row G i) ∧
      ∀ j ∉ A, j ∉ row G i → ∃ k ∈ row G i, G.adj j k) ∧
    (∀ i ∈ A, ∀ j ∈ A, ((row G i) ∩ (row G j)).Nonempty) ∧
    (∀ i j, i ≠ j → ¬G.adj i j → (∀ k ∉ A, G.adj i k → ¬G.adj j k) →
      ∃ k ∈ A, i ∈ row G k ∧ j ∈ row G k) := by
  have mem (i j) : j ∈ row G i ↔ G.adj i j := by simp [row]
  have ne (i) (hi : i ∈ A) : (row G i).Nonempty := by
    obtain ⟨j,hj⟩ := proper
    by_cases e : G.adj i j
    · exact ⟨j,(mem i j).mpr e⟩
    obtain ⟨k,hk,_⟩ := sat i j (by rintro rfl; contradiction) e
    exact ⟨k,(mem i k).mpr hk⟩
  refine ⟨fun i hi => ⟨ne i hi,?_,?_,?_⟩,?_,?_⟩
  · exact fun j hj k hk => G.free ((mem i j).mp hj) ((mem i k).mp hk)
  · exact disjoint_left.mpr fun j hj t => a i hi j hj ((mem i j).mp t)
  · intro j hj t
    obtain ⟨k,e,f⟩ := sat i j (by rintro rfl; contradiction) (mt (mem i j).mpr t)
    exact ⟨k,(mem i k).mpr e,f⟩
  · intro i hi j hj
    by_cases h : i=j
    · simpa [h] using ne j hj
    obtain ⟨k,e,f⟩ := sat i j h (a i hi j hj)
    exact ⟨k,mem_inter.mpr ⟨(mem i k).mpr e,(mem j k).mpr f⟩⟩
  · intro i j d t no
    obtain ⟨k,e,f⟩ := sat i j d t
    exact ⟨k,by by_contra h; exact no k h e f,(mem k i).mpr (G.symm e),(mem k j).mpr (G.symm f)⟩

omit [Fintype V] in
theorem priceDrop (J R T : Finset V) (i : V) (m : ℕ) (h : R.card ≤ m)
    (e : (R ∩ T).Nonempty) :
    (J ∩ R).card ≤ (insert i J ∩ T).card+(R \ T).card ∧ (R \ T).card < m := by
  have sub : J ∩ R ⊆ (insert i J ∩ T) ∪ (R \ T) := by
    intro j hj
    obtain ⟨a,b⟩ := mem_inter.mp hj
    by_cases c : j ∈ T
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_insert_of_mem a,c⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨b,c⟩)
  exact ⟨(card_le_card sub).trans (card_union_le _ _),by
    have := card_sdiff_add_card_inter R T
    have := card_pos.mpr e
    omega⟩

omit [Fintype V] in
theorem hall (R : I → Finset V) (x : I → ℝ) (n : ∀ i, 0 ≤ x i) (S : Finset V) :
    ((S.card : ℝ) ≤ ∑ i, if Disjoint (R i) S then 0 else x i) ↔
    ∀ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) →
      (∀ i, ¬Disjoint (R i) S → y i = 0) → (S.card : ℝ)+∑ i,y i ≤ ∑ i,x i := by
  let z := fun i => if Disjoint (R i) S then x i else 0
  have eq : (∑ i, if Disjoint (R i) S then 0 else x i)+(∑ i,z i)=∑ i,x i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold z; split <;> simp
  constructor
  · intro b y f a
    have l : ∑ i,y i ≤ ∑ i,z i := sum_le_sum fun i _ => by
      unfold z
      split
      · exact (f i).2
      · exact (a i (by assumption)).le
    linarith
  intro b
  have k := b z (fun i => by unfold z; split <;> simp [n i]) (fun i hi => by simp [z,hi])
  linarith

end BlockGate
