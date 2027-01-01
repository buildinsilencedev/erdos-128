import Saturation
import ExcessPieces
import InsertionLaw
import PackingGap
noncomputable section
namespace Slots
open AstraA Finset Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w s : V → ℝ} {β : ℝ}
abbrev Pos (w : V → ℝ) := {i // 0 < w i}
def induced (G : Graph V) (w : V → ℝ) : Graph (Pos w) where
  adj i j := G.adj i.val j.val
  symm := fun h => G.symm h
  free := fun h => G.free h
def res (w s : V → ℝ) (i : Pos w) := s i.val
def up (x : Pos w → ℝ) (i : V) := if h : 0 < w i then x ⟨i,h⟩ else 0
omit [Fintype V] in
theorem back (x : Pos w → ℝ) : res w (up x) = x := by
  funext i
  simp [res,up,i.property]
omit [Fintype V] in
theorem back' (h : 0 ≤ s) (hu : s ≤ w) : up (res w s) = s := by
  funext i
  unfold up
  split
  · rfl
  · next e => exact le_antisymm (h i) ((hu i).trans (le_of_not_gt e))


theorem sum_pos (w f : V → ℝ) (h : ∀ i, ¬ 0 < w i → f i = 0) :
    (∑ i : Pos w, f i.val) = ∑ i, f i := by
  have z : (∑ i : {j // ¬ 0 < w j}, f i.val) = 0 := sum_eq_zero fun i _ => h i.val i.property
  have t := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f
  rw [z,add_zero] at t
  exact t

theorem mass_up (x : Pos w → ℝ) : M (up x) = M x := by
  exact (sum_pos w (up x) (by intro i hi; simp [up,hi])).symm.trans (congrArg M (back x))

theorem mass_res (h : 0 ≤ s) (hu : s ≤ w) : M (res w s) = M s := by
  rw [←mass_up,back' h hu]

theorem degree_res (G : Graph V) (h : 0 ≤ s) (hu : s ≤ w) (i : Pos w) :
    D (induced G w) (res w s) i = D G s i.val := by
  apply sum_pos w (cut (G.adj i.val) s)
  intro j hj
  have e := le_antisymm ((hu j).trans (le_of_not_gt hj)) (h j)
  simp [cut,e]

theorem cost_res (G : Graph V) (h : 0 ≤ s) (hu : s ≤ w) :
    Q (induced G w) (res w s) = Q G s := by
  unfold Q E
  simp only [degree_res G h hu]
  congr 1
  apply sum_pos w (fun i => s i * D G s i)
  intro j hj
  have e := le_antisymm ((hu j).trans (le_of_not_gt hj)) (h j)
  simp [e]

omit [Fintype V] in
theorem up_box {x : Pos w → ℝ} (hw : 0 ≤ w) (h : 0 ≤ x) (hu : x ≤ res w w) :
    0 ≤ up x ∧ up x ≤ w := by
  constructor <;> intro i <;> simp only [up,Pi.zero_apply] <;> split
  · next p => exact h ⟨i,p⟩
  · exact le_rfl
  · next p => exact hu ⟨i,p⟩
  · exact hw i

theorem lower_res (hd : Domain G (w,β)) :
    Excess.Lower (induced G w) (res w w) (β-1/50) := by
  intro x h u m
  obtain ⟨p,q⟩ := up_box hd.1 h u
  have e := hd.2.2.2 (up x) ⟨fun i => ⟨p i,q i⟩,(mass_up x).trans m⟩
  have c := cost_res G p q
  rw [back] at c
  change β ≤ Q G (up x) at e
  linarith

omit [Fintype V] in
theorem sat_res (h : Full G w) : Checkpoint.Saturated (induced G w) := by
  intro i j ne e
  obtain ⟨k,p,a,b⟩ := h _ _ i.property j.property (fun eq => ne (Subtype.ext eq)) e
  exact ⟨⟨k,p⟩,a,b⟩

variable {N : Finset V} {δ : ℝ}
theorem pieces (hd : Domain G (w,β)) (ho : Insertion.Optimal G w N β δ)
    (hp : 0 < δ) (hg : 1/50 + δ < β) :
    Excess.Pieces (induced G w) (res w w) (β-1/50) := by
  intro x h u _ r t
  obtain ⟨p,q⟩ := up_box hd.1 h u
  obtain ⟨z,hz,zu,e,c⟩ := Insertion.strict_subweight ho hp.le hg p q
    ((mass_up x).symm ▸ r : 0 < M (up x)) (by rw [mass_up]; exact t)
  rw [mass_up] at e c
  refine ⟨res w z,fun i => hz i.val,?_,(mass_res hz (zu.trans q)).trans e,?_⟩
  · intro i
    exact (zu i.val).trans (congrFun (back x) i).le
  · rw [cost_res G hz (zu.trans q)]
    exact c

theorem base {V : Type} [Fintype V] {G : Graph V} {w : V → ℝ} {N' : Finset V}
    (hd : Domain G (w,β)) (ho : Insertion.Optimal G w N' β δ)
    (hp : 0 < δ) (hg : 1/50 + δ < β) (f : Full G w) :
    PackingGap.Base (induced G w) (res w w) := by
  have hw : ∀ i, 0 < res w w i := fun i => i.property
  have hw0 : 0 ≤ res w w := fun i => (hw i).le
  have hm : M (res w w) = 1 := (mass_res hd.1 le_rfl).trans hd.2.1
  have g : 0 < β-1/50 := by linarith
  have l := lower_res hd
  have hh := pieces hd ho hp hg
  obtain ⟨a,ha⟩ := existsMaxI (induced G w) hw0
  obtain ⟨lo,hi⟩ := bounds ha hm hw0 (Excess.failure g l)
  exact ⟨sat_res f,hw,hm,a,ha,lo,hi,
    fun _ h k => Excess.boundedTransportE hw hm g l hh h k,
    fun _ => Excess.expansionE ha hm hw0 g l hh⟩

theorem cost_corner (G : Graph V) (s : Insertion.Corner G w β) :
    Q (induced G w) (res w s.val) = β :=
  (cost_res G (show 0 ≤ s.val from fun i => (s.property.1.1 i).1)
    (fun i => (s.property.1.1 i).2)).trans s.property.2.2

section Law
variable {W : Type} [Fintype W] {H : Graph W} {u : W → ℝ} {J : Finset W}
    {L : (Pos u → ℝ) → ℝ}

theorem restrict_corner (hd : Domain H (u,β)) (s : Insertion.Corner H u β) :
    PackingGap.Corner (induced H u) (res u u) (res u s.val) := by
  have h := s.property.1
  have z : 0 ≤ s.val := fun i => (h.1 i).1
  have y : s.val ≤ u := fun i => (h.1 i).2
  refine ⟨⟨fun i => h.1 i.val,(mass_res z y).trans h.2⟩,?_,?_⟩
  · apply card_le_one.mpr
    intro i hi j hj
    apply Subtype.ext
    exact card_le_one.mp s.property.2.1 i.val (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
      j.val (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
  · intro x hx
    rw [cost_corner]
    have e := lower_res hd x (fun i => (hx.1 i).1) (fun i => (hx.1 i).2) hx.2
    linarith

theorem lift_price (hd : Domain H (u,β)) (hl : PackingGap.Upper (induced H u) (res u u) L)
    (s : Insertion.Corner H u β) : Insertion.valid H u s.val (L (res u s.val)) := by
  have hm := (mass_res hd.1 le_rfl).trans hd.2.1
  have p := PackingGap.upper_valid hm hl (restrict_corner hd s)
  have h := s.property.1
  have z : 0 ≤ s.val := fun i => (h.1 i).1
  have y : s.val ≤ u := fun i => (h.1 i).2
  constructor
  · intro i hi
    let j : Pos u := ⟨i,hi.trans_le (y i)⟩
    exact (degree_res H z y j).ge.trans (p.1 j hi)
  · intro i hi
    let j : Pos u := ⟨i,lt_of_le_of_lt (z i) hi⟩
    exact (p.2 j hi).trans (degree_res H z y j).le

def mark (u : W → ℝ) (J : Finset W) := univ.filter (fun i : Pos u => i.val ∈ J)
def imagePos (I : Finset (Pos u)) := I.image Subtype.val

theorem mark_mass (hu : 0 ≤ u) (J : Finset W) :
    ∑ i ∈ mark u J, res u u i = ∑ i ∈ J, u i := by
  rw [mark,sum_filter,← univ_inter J,← filter_mem_eq_inter,sum_filter]
  simp only [mem_filter,mem_univ,true_and,res]
  apply sum_pos u (fun i => if i ∈ J then u i else 0)
  intro i h
  have e : u i = 0 := le_antisymm (le_of_not_gt h) (hu i)
  simp [e]

omit [Fintype W] in
theorem image_sum (I : Finset (Pos u)) (s : W → ℝ) :
    ∑ i ∈ imagePos I, s i = ∑ i ∈ I, res u s i := by
  rw [imagePos,sum_image (fun _ _ _ _ e => Subtype.ext e)]
  rfl

theorem image_inter (I : Finset (Pos u)) (J : Finset W) :
    imagePos I ∩ J = imagePos (I ∩ mark u J) := by
  ext i
  simp only [imagePos,mark,mem_inter,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,e⟩
    exact ⟨j,⟨hj,e⟩,rfl⟩
  · rintro ⟨j,⟨hj,e⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,e⟩

theorem game_law (hd : Domain H (u,β)) (ho : Insertion.Optimal H u J β δ)
    (a : Insertion.Assigned H u J) (mass : (∑ i ∈ J, u i) < δ^2)
    (hl : PackingGap.Upper (induced H u) (res u u) L) :
    PackingGap.Insertion (induced H u) (res u u) L δ := by
  let Y := fun s : Insertion.Corner H u β => res u s.val
  obtain ⟨p,hp,h1,_,_,ineq⟩ := Insertion.insertion hd.1 hd.2.1 ho hd.2.2.2 a
    (fun s => L (Y s)) (lift_price hd hl)
  refine ⟨mark u J,Insertion.Corner H u β,inferInstance,p,Y,
    (mark_mass hd.1 J).trans_lt mass,⟨hp,h1⟩,restrict_corner hd,?_⟩
  intro I hi
  have hi' : Insertion.Indep H (imagePos I) := by
    intro i h j k
    obtain ⟨i,hi1,rfl⟩ := mem_image.mp h
    obtain ⟨j,hi2,rfl⟩ := mem_image.mp k
    exact hi i hi1 j hi2
  have h := ineq _ hi' (by
    intro i he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact j.property)
  have e (s : Insertion.Corner H u β) :
      PackingGap.price (induced H u) (res u u) L (Y s) = L (Y s)/2 - 2*β := by
    rw [PackingGap.price_formula ((mass_res hd.1 le_rfl).trans hd.2.1) hl (restrict_corner hd s)]
    rw [cost_corner]
  have m : ∑ i ∈ imagePos I ∩ J, Insertion.avg p i =
      ∑ j, p j * ∑ i ∈ I ∩ mark u J, Y j i := by
    unfold Insertion.avg
    rw [sum_comm,image_inter]
    simp only [←mul_sum,image_sum,Y]
  rw [m] at h
  simp only [Insertion.κ,image_sum] at h
  simp only [e,mark_mass hd.1,PackingGap.hinge]
  have P : (fun a b : Pos u => Subtype.instDecidableEq a b) = (fun a b : Pos u => propDecidable (a = b)) := by
    funext a b
    exact Subsingleton.elim _ _
  rw [P] at h
  exact h
end Law

end Slots
