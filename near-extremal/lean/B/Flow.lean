import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Real capacitated bipartite transport by uncrossing and edge elimination.
   Both lower and upper bounds are allowed to be signed. -/
namespace Astra
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def rect (U : V → V → ℝ) (X Y : Finset V) := ∑ i ∈ X, ∑ j ∈ Y, U i j

omit [Fintype V] in
private theorem rcross (U : V → V → ℝ) (X Y S T : Finset V) :
    rect U X Y + rect U S T - rect U (X ∪ S) (Y ∩ T) - rect U (X ∩ S) (Y ∪ T)
      = rect U (X \ S) (Y \ T) + rect U (S \ X) (T \ Y) := by
  have hs (A B C : Finset V) : rect U (A ∩ B) C + rect U (A \ B) C = rect U A C :=
    sum_inter_add_sum_sdiff A B _
  have ht (A B C : Finset V) : rect U A (B ∩ C) + rect U A (B \ C) = rect U A B := by
    unfold rect
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_inter_add_sum_sdiff B C _
  have hu : rect U (X ∪ S) (Y ∩ T) + rect U (X ∩ S) (Y ∩ T) =
      rect U X (Y ∩ T) + rect U S (Y ∩ T) := sum_union_inter
  have hv : rect U (X ∩ S) (Y ∪ T) + rect U (X ∩ S) (Y ∩ T) =
      rect U (X ∩ S) Y + rect U (X ∩ S) T := by
    unfold rect
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_union_inter
  have h1 := hs S X T
  have h2 := hs S X (Y ∩ T)
  have h3 := ht (S \ X) T Y
  rw [inter_comm S X] at h1 h2
  rw [inter_comm T Y] at h3
  linarith only [h1,h2,h3,hu,hv,hs X S Y,hs X S (Y ∩ T),ht (X \ S) Y T]

private theorem rcross_le (L U : V → V → ℝ) (h : ∀ i j, L i j ≤ U i j)
    (X Y S T : Finset V) (a b : V) (ha : a ∈ X) (hb : b ∈ Y) (hna : a ∉ S) (hnb : b ∉ T) :
    U a b - L a b ≤
      (rect U X Y - rect L Xᶜ Yᶜ) + (rect U S T - rect L Sᶜ Tᶜ)
      - (rect U (X ∪ S) (Y ∩ T) - rect L (X ∪ S)ᶜ (Y ∩ T)ᶜ)
      - (rect U (X ∩ S) (Y ∪ T) - rect L (X ∩ S)ᶜ (Y ∪ T)ᶜ) := by
  let D := fun i j => U i j - L i j
  have hd (A B : Finset V) : rect D A B = rect U A B - rect L A B := by
    simp [rect, D, sum_sub_distrib]
  have hn (i j : V) : 0 ≤ D i j := sub_nonneg.mpr (h i j)
  have h1 : U a b - L a b ≤ rect D (X \ S) (Y \ T) :=
    le_trans (single_le_sum (f := D a) (fun j _ => hn a j) (mem_sdiff.mpr ⟨hb,hnb⟩))
      (single_le_sum (f := fun i => ∑ j ∈ Y \ T, D i j)
        (fun i _ => sum_nonneg fun j _ => hn i j) (mem_sdiff.mpr ⟨ha,hna⟩))
  have h2 : 0 ≤ rect D (S \ X) (T \ Y) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
  rw [hd] at h1 h2
  have hl := rcross L Xᶜ Yᶜ Sᶜ Tᶜ
  have hh (A B : Finset V) : Aᶜ \ Bᶜ = B \ A := by ext; simp [and_comm]
  simp only [hh] at hl
  rw [compl_union, compl_inter, compl_inter, compl_union]
  linarith only [h1,h2,hl,rcross U X Y S T]

private def tweak (M : V → V → ℝ) (a b : V) (v : ℝ) :=
  fun i j => M i j + if i = a then (if j = b then v - M a b else 0) else 0

omit [Fintype V] in
private theorem tweak_rect (M : V → V → ℝ) (a b : V) (v : ℝ) (X Y : Finset V) :
    rect (tweak M a b v) X Y = rect M X Y + if a ∈ X ∧ b ∈ Y then v - M a b else 0 := by
  unfold rect tweak
  simp only [sum_add_distrib]
  congr 1
  have hh (i : V) : (∑ j ∈ Y, if i = a then (if j = b then v - M a b else 0) else 0)
      = if i = a then (if b ∈ Y then v - M a b else 0) else 0 := by
    by_cases hi : i = a <;> simp [hi]
  simp [hh, ite_and]

theorem transport (r c : V → ℝ) (L U : V → V → ℝ)
    (heq : ∑ i, r i = ∑ i, c i) (hLU : ∀ i j, L i j ≤ U i j)
    (hcut : ∀ X Y : Finset V, (∑ i ∈ X, r i) + (∑ j ∈ Y, c j) - (∑ i, r i)
      ≤ rect U X Y - rect L Xᶜ Yᶜ) :
    ∃ P : V → V → ℝ, (∀ i j, L i j ≤ P i j ∧ P i j ≤ U i j) ∧
      (∀ i, ∑ j, P i j = r i) ∧ (∀ j, ∑ i, P i j = c j) := by
  have h : ∀ i j, (i,j) ∉ (univ : Finset (V × V)) → L i j = U i j := by simp
  generalize (univ : Finset (V × V)) = E at h
  induction E using Finset.induction_on generalizing L U with
  | empty =>
    have hlu : L = U := by funext i j; exact h i j (by simp)
    subst U
    refine ⟨L, fun i j => ⟨le_rfl,le_rfl⟩, ?_, ?_⟩
    · intro i
      have h1 := hcut {i} univ
      have h2 := hcut {i}ᶜ ∅
      have h3 := sum_add_sum_compl {i} r
      simp [rect] at h1 h2 h3
      linarith only [h1,h2,h3,heq]
    · intro j
      have h1 := hcut univ {j}
      have h2 := hcut ∅ {j}ᶜ
      have h3 := sum_add_sum_compl {j} c
      simp [rect] at h1 h2 h3
      linarith only [h1,h2,h3,heq]
  | @insert e E _ ih =>
    obtain ⟨a,b⟩ := e
    let W : Finset (Finset V × Finset V) := univ.filter fun p => a ∈ p.1 ∧ b ∈ p.2
    have hW : W.Nonempty := ⟨(univ,univ), by simp [W]⟩
    let d (p : Finset V × Finset V) := (∑ i ∈ p.1, r i) + (∑ j ∈ p.2, c j) -
      (∑ i, r i) - rect U p.1 p.2 + rect L p.1ᶜ p.2ᶜ + U a b
    obtain ⟨⟨X,Y⟩,hm,hmax⟩ := exists_max_image W d hW
    simp only [W,mem_filter,mem_univ,true_and] at hm
    let v := max (L a b) (d (X,Y))
    have hv : v ≤ U a b := by
      apply max_le (hLU a b)
      dsimp [d]
      linarith only [hcut X Y]
    have hl : L a b ≤ v := le_max_left _ _
    have hh (S T : Finset V) (ha : a ∉ S) (hb : b ∉ T) :
        (∑ i ∈ S, r i) + (∑ j ∈ T, c j) - (∑ i, r i) + v ≤
          rect U S T - rect L Sᶜ Tᶜ + L a b := by
      rw [add_comm, ← le_sub_iff_add_le]
      apply max_le
      · linarith only [hcut S T]
      · dsimp [d]
        have hr : (∑ i ∈ X ∪ S, r i) + (∑ i ∈ X ∩ S, r i) =
            (∑ i ∈ X, r i) + (∑ i ∈ S, r i) := sum_union_inter
        have hc : (∑ j ∈ Y ∪ T, c j) + (∑ j ∈ Y ∩ T, c j) =
            (∑ j ∈ Y, c j) + (∑ j ∈ T, c j) := sum_union_inter
        linarith only [rcross_le L U hLU X Y S T a b hm.1 hm.2 ha hb,
          hr,hc,hcut (X ∪ S) (Y ∩ T),hcut (X ∩ S) (Y ∪ T)]
    have ht (M : V → V → ℝ) (i j : V) :
        tweak M a b v i j = if (i,j) = (a,b) then v else M i j := by
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [tweak,hi,hj]
    have hbounds (i j : V) : L i j ≤ tweak L a b v i j ∧
        tweak L a b v i j ≤ tweak U a b v i j ∧ tweak U a b v i j ≤ U i j := by
      rw [ht,ht]
      split
      · rename_i hp
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
        exact ⟨hl,le_rfl,hv⟩
      · exact ⟨le_rfl,hLU i j,le_rfl⟩
    have hfixed (i j : V) (he : (i,j) ∉ E) :
        tweak L a b v i j = tweak U a b v i j := by
      rw [ht,ht]
      split
      · rfl
      · rename_i hp
        exact h i j (by simp [he,hp])
    have hnew (S T : Finset V) :
        (∑ i ∈ S, r i) + (∑ j ∈ T, c j) - (∑ i, r i) ≤
          rect (tweak U a b v) S T - rect (tweak L a b v) Sᶜ Tᶜ := by
      rw [tweak_rect,tweak_rect]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;> simp only [mem_compl,ha,hb,
          not_true_eq_false,not_false_eq_true,and_true,and_false,
          ite_false,ite_true,add_zero]
      · have hz := (hmax (S,T) (by simp [W,ha,hb])).trans (le_max_right (L a b) _)
        change d (S,T) ≤ v at hz
        dsimp only [d] at hz
        linarith only [hz]
      · exact hcut S T
      · exact hcut S T
      · linarith only [hh S T ha hb]
    obtain ⟨P,hP,hr,hc⟩ := ih _ _ (fun i j => (hbounds i j).2.1) hnew hfixed
    exact ⟨P,fun i j => ⟨(hbounds i j).1.trans (hP i j).1,
      (hP i j).2.trans (hbounds i j).2.2⟩,hr,hc⟩

#print axioms transport
#check @transport
end
end Astra
