import B.Graph

namespace Astra
open Finset AstraA
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Graph V} {w : V → ℝ} {θ : ℝ}

omit [DecidableEq V] in
private theorem row_bound (hw : 0 ≤ w) (hm : M w = 1) (hf : Fail G w) (i : V) :
    ∑ j, edge G w i j ≤ 2*w i/5 := by
  obtain ⟨a,ha⟩ := existsMaxI G hw
  have hd := (degree ha hw i).trans (bounds ha hm hw hf).2.le
  rw [edge_row]
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ w i from hw i)]

private theorem complement_bound (hw : 0 ≤ w) (hm : M w = 1) (hf : Fail G w) (X Y : Finset V) :
    rect (edge G w) Xᶜ Yᶜ ≤ 2*(mass w (X \ Y)+mass w (X ∪ Y)ᶜ)/5 := by
  rw [rect_swap (edge_symm G w)]
  have he : mass w (X \ Y) + mass w (X ∪ Y)ᶜ = mass w Yᶜ := by
    have h1 := mass_split w Y X
    rw [inter_comm Y X] at h1
    have h2 : mass w Y + mass w Yᶜ = ∑ i, w i := sum_add_sum_compl _ _
    linarith only [partition_mass w X Y,h1,h2]
  rw [he]
  unfold mass rect
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro i _
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => edge_nonneg G hw i j)
    (row_bound hw hm hf i)

omit [DecidableEq V] in
private theorem witness (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w)
    {S : Finset V} {a v B : ℝ} (hs : mass w S < 1)
    (ha : MaxI G (piece w S) a) (hp : Price (mass w S) a v B) :
    ∃ u, box S u ∧ wt w u = mass w S/2+v ∧ cost (edge G w) u ≤ B := by
  rw [← piece_mass] at hp ⊢
  exact as_fraction hw (priceWitness (cut0 _ (fun i => (hw i).le : 0 ≤ w)) ha
    (proper_half hw hm hh hs) hp)

private theorem sorted (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w)
    (hf : Fail G w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (X Y : Finset V)
    (ho : mass w (X \ Y) ≤ mass w (Y \ X)) :
    budget θ w X Y + (1-θ)*rect (edge G w) Xᶜ Yᶜ/8 ≤ 50*rect (edge G w) X Y ∧
    (0 < budget 1 w X Y ∨
      (mass w (X ∩ Y) < mass w (X ∪ Y)ᶜ ∧ 0 ≤ budget 1 w X Y) →
      budget 1 w X Y < 50*rect (edge G w) X Y) := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  have hn (S : Finset V) : 0 ≤ mass w S := sum_nonneg fun i _ => hw0 i
  have hT := (partition_mass w X Y).trans hm
  have he := edge_nonneg G hw0
  have hen : 0 ≤ rect (edge G w) X Y := sum_nonneg fun i _ => sum_nonneg fun j _ => he i j
  have hco := @combine V _ _ w (edge G w) he (edge_symm G w) (row_bound hw0 hm hf)
    (strict_half hw0 hf) X Y
  obtain ⟨a,ha⟩ := existsMaxI G (show 0 ≤ piece w (X \ Y) from cut0 _ hw0)
  obtain ⟨b,hb⟩ := existsMaxI G (show 0 ≤ piece w (Y \ X) from cut0 _ hw0)
  unfold budget
  simp only [min_eq_left ho,one_mul]
  apply scalarCut (a := a) (hn _) ho (hn _) (hn _) hT hen (complement_bound hw0 hm hf X Y)
    _ (deletion_bound hw hm hf X Y hb) _ hθ hθ'
  · intro hy
    obtain ⟨u,hu,hu',hu''⟩ := witness hw hm hh (ho.trans_lt hy) ha .half
    obtain ⟨v,hv,hv',hv''⟩ := witness hw hm hh hy hb .half
    have hp := hn (X ∩ Y)
    have hc := hn (X ∪ Y)ᶜ
    rw [max_def]
    split
    · have h := hco hu hv hp le_rfl (show 0 ≤ (mass w (X ∪ Y)ᶜ - mass w (X ∩ Y))/2 by linarith)
        (by linarith) (by linarith)
      linarith only [h,hu'',hv'']
    · have h := hco hu hv (show 0 ≤ (mass w (X ∪ Y)ᶜ + mass w (X ∩ Y))/2 by linarith)
        (by linarith) le_rfl hc (by linarith)
      linarith only [h,hu'',hv'']
  · intro hy v t E F hvt hX hY
    obtain ⟨u,hu,hu',hu''⟩ := witness hw hm hh (ho.trans_lt hy) ha hX
    obtain ⟨s,hs,hs',hs''⟩ := witness hw hm hh hy hb hY
    have h := hco hu hs (hn _) le_rfl le_rfl (hn _) (by linarith)
    linarith only [h,hu'',hs'']

private theorem swap_budget (θ : ℝ) (w : V → ℝ) (X Y : Finset V) :
    budget θ w X Y = budget θ w Y X := by
  unfold budget
  rw [inter_comm X Y,union_comm X Y,min_comm (mass w (X \ Y)) (mass w (Y \ X)),
    add_comm (mass w (X \ Y)) (mass w (Y \ X))]

/-- Equation (2), with its strict θ = 1 endpoint. -/
theorem rectangle (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w)
    (hf : Fail G w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (X Y : Finset V) :
    budget θ w X Y + (1-θ)*rect (edge G w) Xᶜ Yᶜ/8 ≤ 50*rect (edge G w) X Y ∧
    (0 < budget 1 w X Y ∨
      (mass w (X ∩ Y) < mass w (X ∪ Y)ᶜ ∧ 0 ≤ budget 1 w X Y) →
      budget 1 w X Y < 50*rect (edge G w) X Y) := by
  rcases le_total (mass w (X \ Y)) (mass w (Y \ X)) with h|h
  · exact sorted hw hm hh hf hθ hθ' X Y h
  · rw [swap_budget θ w X Y,swap_budget 1 w X Y,inter_comm X Y,union_comm X Y,
      rect_swap (edge_symm G w) X Y,rect_swap (edge_symm G w) Xᶜ Yᶜ]
    exact sorted hw hm hh hf hθ hθ' Y X h

/-- Equation (1) for the exact same probability weights and every allowed profile. -/
theorem boundedTransport (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w)
    (hf : Fail G w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (f : V → ℝ)
    (h : ∀ i, |f i - w i/2| ≤ θ*w i/8) (he : ∑ i, f i = 1/2) :
    ∃ P : V → V → ℝ, (∀ i j, (1-θ)*edge G w i j/8 ≤ P i j ∧ P i j ≤ 50*edge G w i j) ∧
      (∀ i, ∑ j, P i j = f i) ∧ (∀ j, ∑ i, P i j = w j - f j) :=
  profileTransport θ w f (edge G w) hθ hm he h (edge_nonneg G (fun i => (hw i).le))
    fun X Y => (rectangle hw hm hh hf hθ hθ' X Y).1

#print AstraA.Graph
#print AstraA.M
#print AstraA.Has
#print AstraA.Hered
#print AstraA.Fail
#print AstraA.Q
#print AstraA.E
#print AstraA.D
#print AstraA.cut
#print rect
#print edge
#print mass
#print budget
#check @rectangle
#print axioms rectangle
#check @boundedTransport
#print axioms boundedTransport
end
end Astra
