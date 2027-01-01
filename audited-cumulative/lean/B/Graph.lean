import Quota
import B.Restore

namespace Astra
open Finset AstraA
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def edge (G : Graph V) (w : V → ℝ) (i j : V) := if G.adj i j then w i*w j else 0
def piece (w : V → ℝ) (X : Finset V) := cut (· ∈ X) w
def del (G : Graph V) (X Y : Finset V) : Graph V where
  adj i j := G.adj i j ∧ ¬((i ∈ X ∧ j ∈ Y) ∨ (i ∈ Y ∧ j ∈ X))
  symm := by
    intro i j h
    exact ⟨G.symm h.1, by tauto⟩
  free := fun h1 h2 h3 => G.free h1.1 h2.1 h3.1

variable {G : Graph V} {w : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem edge_nonneg (G : Graph V) (hw : 0 ≤ w) (i j : V) : 0 ≤ edge G w i j := by
  unfold edge
  split
  · exact mul_nonneg (hw i) (hw j)
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem edge_symm (G : Graph V) (w : V → ℝ) (i j : V) : edge G w i j = edge G w j i := by
  simp [edge, show G.adj i j ↔ G.adj j i from ⟨G.symm,G.symm⟩, mul_comm]

omit [DecidableEq V] in
theorem edge_row (G : Graph V) (w : V → ℝ) (i : V) :
    (∑ j, edge G w i j) = w i * D G w i := by simp [edge,D,M,cut,mul_sum]

omit [DecidableEq V] in
theorem cost_eq (G : Graph V) (w s : V → ℝ) :
    cost (edge G w) s = Q G (fun i => s i*w i) := by
  simp only [cost,edge,Q,E,D,M,cut,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

omit [DecidableEq V] in
theorem strict_half (hw : 0 ≤ w) (hf : Fail G w) : noHalf w (edge G w) := by
  intro s hb he
  rw [cost_eq]
  apply lt_of_not_ge
  intro h
  exact hf ⟨fun i => s i*w i,fun i => mul_nonneg (hb i).1 (hw i),
    fun i => mul_le_of_le_one_left (hw i) (hb i).2.1,he,h⟩

omit [DecidableEq V] in
theorem piece_mass (w : V → ℝ) (X : Finset V) : M (piece w X) = mass w X := by
  have h : (∑ i ∈ X, piece w X i) = M (piece w X) := sum_subset (subset_univ X) (by intro i _ hi; simp [piece,cut,hi])
  rw [← h]
  exact sum_congr rfl fun i hi => by simp [piece,cut,hi]

omit [DecidableEq V] in
theorem as_fraction (hw : ∀ i, 0 < w i) {h E : ℝ} {X : Finset V}
    (hh : Has G (piece w X) h E) :
    ∃ s, box X s ∧ wt w s = h ∧ cost (edge G w) s ≤ E := by
  obtain ⟨u,h0,h1,h2,h3⟩ := hh
  let s i := u i/w i
  have he : (fun i => s i*w i) = u := by funext i; exact div_mul_cancel₀ _ (hw i).ne'
  refine ⟨s,?_,?_,?_⟩
  · intro i
    have hi := h1 i
    simp only [piece,cut] at hi
    refine ⟨div_nonneg (h0 i) (hw i).le,(div_le_one (hw i)).mpr ?_,?_⟩
    · split at hi
      · exact hi
      · exact hi.trans (hw i).le
    · intro h
      rw [ite_eq_right h] at hi
      simp [s,le_antisymm hi (show 0 ≤ u i from h0 i)]
  · change M (fun i => s i*w i) = h
    rw [he,h2]
  · rw [cost_eq,he]
    exact h3

omit [DecidableEq V] in
theorem proper_half (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w) {X : Finset V}
    (hx : mass w X < 1) :
    Has G (piece w X) (M (piece w X)/2) (M (piece w X)^2/50) := by
  have h0 : 0 ≤ w := fun i => (hw i).le
  apply hh _ (cut0 _ h0) (cutle _ h0)
  by_contra h
  have he : piece w X = w := by
    funext i
    by_cases hi : i ∈ X
    · simp [piece,cut,hi]
    · exact False.elim (h ⟨i,by simp [cut,hi],hw i⟩)
  rw [← piece_mass,he,hm] at hx
  exact lt_irrefl _ hx


omit [DecidableEq V] in
theorem priceWitness {a v B : ℝ} (hw : 0 ≤ w)
    (ha : MaxI G w a) (hh : Has G w (M w/2) (M w^2/50))
    (hp : Price (M w) a v B) : Has G w (M w/2+v) B := by
  have hn := M0 hw
  cases hp with
  | half => simpa using hh
  | full =>
    rw [show M w/2+M w/2 = M w by ring]
    exact ⟨w,hw,le_rfl,rfl,by unfold Q; nlinarith only [AstraA.mantel G hw]⟩
  | deg v lo hi =>
    exact (quota hw hh (Ebound hw (fun i _ => degree ha hw i)) lo hi).weaken (by nlinarith)
  | mantel v lo hi =>
    exact (quota hw hh (AstraA.mantel G hw) lo hi).weaken (by nlinarith)
  | large v lo hi =>
    exact (quota5 (h := M w/2+v) hw hh (by linarith) (by linarith)).weaken (by nlinarith)
  | thin v lo hi =>
    rcases hn.eq_or_lt with he|he
    · have hz : v = 0 := by linarith
      simpa [← he,hz] using hh
    obtain ⟨s,h0,h1,h2,h3⟩ := quota5 hw hh le_rfl (by linarith)
    let t := (M w/2+v)/(3*M w/5)
    have ht : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    obtain ⟨ht0,ht1⟩ := scale01 h0 (show 0 ≤ t by unfold t; positivity) ht
    refine ⟨_,ht0,ht1.trans h1,?_,?_⟩
    · rw [Mscale,h2,div_mul_cancel₀ _ (by positivity)]
    · rw [Qscale]
      apply (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans
      apply le_of_eq
      unfold t
      field_simp
      ring

omit [Fintype V] in
private theorem ind_extend {X Y : Finset V} {u : V → ℝ}
    (hu : u ≤ piece w (Y \ X)) (hi : Ind G u) :
    Ind (del G X Y) (u + piece w (X ∩ Y)) := by
  have hh (i : V) (h : 0 < (u + piece w (X ∩ Y)) i) :
      i ∈ Y ∧ (i ∉ X → 0 < u i) := by
    have h' := hu i
    simp only [piece,cut,mem_inter,mem_sdiff,Pi.add_apply] at h h'
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx,hy] at h h' ⊢ <;> linarith
  intro i j h1 h2 h3
  obtain ⟨h4,h5⟩ := hh i h1
  obtain ⟨h6,h7⟩ := hh j h2
  exact hi i j (h5 fun h => h3.2 (.inl ⟨h,h6⟩)) (h7 fun h => h3.2 (.inr ⟨h4,h⟩)) h3.1

/-- Specialize the quantitative bound to the same deleted graph and restore.
    Only the independent mass of the larger exclusive piece is used. -/
theorem deletion_bound (hw : ∀ i, 0 < w i) (hm : M w = 1)
    (hf : Fail G w) (X Y : Finset V) {b : ℝ} (hb : MaxI G (piece w (Y \ X)) b) :
    1 < 50*rect (edge G w) X Y ∨ 3*(b+mass w (X ∩ Y)-2/5) ≤ 20*rect (edge G w) X Y := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  have he := edge_nonneg G hw0
  have hn : 0 ≤ rect (edge G w) X Y := sum_nonneg fun i _ => sum_nonneg fun j _ => he i j
  by_cases h : b+mass w (X ∩ Y) ≤ 2/5
  · exact Or.inr (by linarith)
  obtain ⟨a,ha⟩ := existsMaxI (del G X Y) hw0
  obtain ⟨u,hu,huw,hui,hum⟩ := hb.1
  have hc : u + piece w (X ∩ Y) ≤ w := by
    intro i
    have h1 := huw i
    have h2 := hw i
    simp only [Pi.add_apply,piece,cut,mem_sdiff,mem_inter] at h1 ⊢
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx,hy] at h1 ⊢ <;> linarith
  have hu0 : 0 ≤ u + piece w (X ∩ Y) := fun i => add_nonneg (hu i) (cut0 (· ∈ X ∩ Y) hw0 i)
  have hmax := ha.2 (u + piece w (X ∩ Y)) hu0 hc (ind_extend huw hui)
  rw [Madd,hum,piece_mass] at hmax
  let r := min (b+mass w (X ∩ Y)) (1/2)
  have hq := razborov (b := r) ha hm (le_min (by linarith) (by norm_num))
    (min_le_right _ _) ((min_le_left _ _).trans hmax)
  have hu' : piece w univ = w := by funext i; simp [piece,cut]
  have hq' : Has (del G X Y) (piece w univ) (1/2) (r*(1/2-r)/2) := by rwa [hu']
  obtain ⟨s,hb',hm',hs⟩ := as_fraction hw hq'
  have hd : edge (del G X Y) w = deleted (edge G w) X Y := by
    funext i j
    unfold edge deleted
    simp only [del]
    by_cases h1 : i ∈ X ∧ j ∈ Y ∨ i ∈ Y ∧ j ∈ X <;> simp [h1]
  rw [hd] at hs
  have hcost := strict_half hw0 hf s hb' hm'
  have hr := restore he (edge_symm G w) X Y hb'
  unfold r at hs
  rw [min_def] at hs
  split at hs
  · right
    nlinarith only [hcost,hs,hr,sq_nonneg (b+mass w (X ∩ Y)-2/5)]
  · left
    linarith only [hcost,hs,hr]

#print edge
#print del
#print axioms priceWitness
#print axioms deletion_bound
end
end Astra
