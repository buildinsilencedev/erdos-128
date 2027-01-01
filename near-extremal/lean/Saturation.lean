import CompactSlots
import InsertionBase
noncomputable section
namespace Slots
open AstraA Finset Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w : V → ℝ}
def On (w : V → ℝ) (G H : Graph V) :=
  ∀ i j, 0 < w i → 0 < w j → G.adj i j → H.adj i j
def Full (G : Graph V) (w : V → ℝ) :=
  ∀ i j, 0 < w i → 0 < w j → i ≠ j → ¬ G.adj i j →
  ∃ k, 0 < w k ∧ G.adj i k ∧ G.adj j k
def visible (G : Graph V) (w : V → ℝ) :=
  univ.filter fun ij : V × V => 0 < w ij.1 ∧ 0 < w ij.2 ∧ G.adj ij.1 ij.2

omit [Fintype V] in
lemma loop (G : Graph V) (i : V) : ¬G.adj i i := fun e => G.free e e e

omit [Fintype V] in
def extra (G : Graph V) (w : V → ℝ) (a b : V) (ab : a ≠ b)
    (no : ¬ ∃ k, 0 < w k ∧ G.adj a k ∧ G.adj b k) : Graph V where
  adj i j := 0 < w i ∧ 0 < w j ∧ (G.adj i j ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a))
  symm := by
    rintro i j ⟨p,q,e⟩
    refine ⟨q,p,?_⟩
    rcases e with e|e|e
    · exact Or.inl (G.symm e)
    · exact .inr (.inr e.symm)
    · exact .inr (.inl e.symm)
  free := by
    rintro i j k ⟨p,q,e⟩ ⟨_,r,f⟩ ⟨_,_,g⟩
    have symm (i j) : G.adj i j → G.adj j i := fun h => G.symm h
    have no' (i) (h : 0 < w i) (e : G.adj a i) (f : G.adj b i) := no ⟨i,h,e,f⟩
    have tri : G.adj i j → G.adj i k → G.adj j k → False := fun h => G.free h
    grind [loop]

theorem completion (G : Graph V) (w : V → ℝ) :
    ∃ H, On w G H ∧ Full H w := by
  let _ : Finite (Graph V) := Finite.of_injective Graph.adj (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    change a = d at h
    subst d
    rfl)
  let _ : Fintype (Graph V) := Fintype.ofFinite _
  let F := univ.filter fun H => On w G H
  have ne : F.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ e => e⟩⟩
  obtain ⟨H,hH,maxH⟩ := exists_max_image F (fun H => (visible H w).card) ne
  have onH := (mem_filter.mp hH).2
  refine ⟨H,onH,?_⟩
  intro a b p q d e
  by_contra no
  let K := extra H w a b d no
  have k : K ∈ F := mem_filter.mpr ⟨mem_univ _,fun i j x y z =>
    ⟨x,y,Or.inl (onH i j x y z)⟩⟩
  apply not_lt_of_ge (maxH K k)
  apply card_lt_card
  constructor
  · intro ij h
    obtain ⟨_,x,y,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,x,y,x,y,Or.inl z⟩
  · intro sub
    have h : (a,b) ∈ visible K w :=
      mem_filter.mpr ⟨mem_univ _,p,q,p,q,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    exact e (mem_filter.mp (sub h)).2.2.2

variable {U : Type*} [Fintype U]
def link (H : Graph (Host U)) (v : Host U → ℝ) : Host U → Host U → Prop
  | .inr S, .inl i => i ∈ S ∧ independent H S ∧ ∀ j ∈ S, 0 < v (.inl j)
  | _, _ => False

omit [Fintype U] in
lemma leaf (H : Graph (Host U)) (v : Host U → ℝ) {k i j}
    (a : link H v k i) (b : link H v k j) : ¬ H.adj i j := by
  cases k <;> cases i <;> cases j <;> simp only [link] at a b
  exact a.2.1 _ a.1 _ b.1

omit [Fintype U] in
lemma live (H : Graph (Host U)) (v : Host U → ℝ) {k i}
    (a : link H v k i) : 0 < v i := by
  cases k <;> cases i <;> simp only [link] at a
  exact a.2.2 _ a.1

def fixGraph (H : Graph (Host U)) (v : Host U → ℝ) : Graph (Host U) where
  adj i j := (0 < v i ∧ 0 < v j ∧ H.adj i j) ∨
    (¬ 0 < v i) ∧ link H v i j ∨ (¬ 0 < v j) ∧ link H v j i
  symm := by
    rintro i j (⟨p,q,e⟩|e|e)
    · exact .inl ⟨q,p,H.symm e⟩
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  free := by
    intro i j k a b c
    have tri : H.adj i j → H.adj i k → H.adj j k → False := fun h => H.free h
    have l : ∀ i j, link H v i j → 0 < v j := fun _ _ => live H v
    have f : ∀ i j k, link H v i j → link H v i k → ¬ H.adj j k := fun _ _ _ => leaf H v
    grind

omit [Fintype U] in
lemma active (H : Graph (Host U)) (v : Host U → ℝ) {i j} (p : 0 < v i) (q : 0 < v j) :
    (fixGraph H v).adj i j ↔ H.adj i j := by simp [fixGraph,p,q]

theorem saturate (G : Graph (Host U)) (v : Host U → ℝ) (a : Assigned G v) :
    ∃ K, On v G K ∧ Full K v ∧ Assigned K v := by
  obtain ⟨H,h,f⟩ := completion G v
  refine ⟨fixGraph H v,fun i j p q e => (active H v p q).mpr (h i j p q e),?_,?_⟩
  · intro i j p q d e
    obtain ⟨k,r,b,c⟩ := f i j p q d (mt (active H v p q).mpr e)
    exact ⟨k,r,(active H v p r).mpr b,(active H v q r).mpr c⟩
  intro S hi hp i hmem
  have ind : independent H S := fun j hj k hk =>
    mt (active H v (hp j hj) (hp k hk)).mpr (hi j hj k hk)
  by_cases p : 0 < v (.inr S)
  · have indG : independent G S := fun j hj k hk =>
      mt (h _ _ (hp j hj) (hp k hk)) (ind j hj k hk)
    exact (active H v p (hp i hmem)).mpr (h _ _ p (hp i hmem) (a S indG hp i hmem))
  exact Or.inr (Or.inl ⟨p,hmem,ind,hp⟩)

theorem mono {G H : Graph V} {b : ℝ} (h : Domain G (w,b)) (e : On w G H) :
    Domain H (w,b) := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun s hs => (h.2.2.2 s hs).trans ?_⟩
  unfold Q E
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  rcases (hs.1 i).1.eq_or_lt with z|p
  · simp [←z]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply Mmono
  intro j
  rcases (hs.1 j).1.eq_or_lt with z|q
  · simp [cut,←z]
  by_cases hij : G.adj i j
  · simp [cut,hij,e i j (p.trans_le (hs.1 i).2) (q.trans_le (hs.1 j).2) hij]
  simp [cut,hij]
  split <;> first | exact q.le | exact le_rfl

theorem optimal {K : Graph (Host U)} {v : Host U → ℝ} {β δ : ℝ}
    (bestV : Best δ (v,β)) (a : Assigned K v) :
    Insertion.Optimal K v (newSlots U) β δ := by
  intro u hu hm hf
  obtain ⟨b,d,r⟩ := attained K hu hm
  have au : Assigned K u := by
    intro S hi hp
    apply a S hi
    intro i h
    have h0 : 0 ≤ v (.inl i) := by
      obtain ⟨H,hH⟩ := Set.mem_iUnion.mp bestV.1
      exact hH.1.1 (.inl i)
    exact lt_of_le_of_ne h0 (fun eq => (hp i h).ne' (hf (.inl i) (by simp [newSlots]) eq.symm))
  have e := (bestV.2 (u,b) (Set.mem_iUnion.mpr ⟨K,d,au⟩)).1
  apply r.weaken
  simp only [objective,marked] at e
  rw [sum_sub_distrib]
  linarith

def Values := {b : ℝ | ∃ (U : Type) (_ : Fintype U) (G : Graph U) (w : U → ℝ), Domain G (w,b)}
def B := sSup Values
theorem bounded : BddAbove Values := by
  refine ⟨1,?_⟩
  rintro b ⟨V,f,G,w,h⟩
  obtain ⟨_,_,s,hs,hu,he,_⟩ := attained G h.1 h.2.1
  have q := h.2.2.2 s ⟨fun i => ⟨hs i,hu i⟩,he⟩
  change b ≤ Q G s at q
  unfold Q at q
  nlinarith [mantel G hs]

theorem near (ne : Values.Nonempty) {δ : ℝ} (hp : 0 < δ) :
    ∃ (U : Type) (_ : Fintype U) (G : Graph (Host U)) (w : Host U → ℝ) (β : ℝ),
      Domain G (w,β) ∧ Assigned G w ∧ Full G w ∧ Best δ (w,β) ∧
      Insertion.Optimal G w (newSlots U) β δ ∧ marked w < δ^2 ∧ B-δ^3 < β := by
  obtain ⟨b,⟨U,f,H,v,h⟩,hb⟩ := exists_lt_of_lt_csSup ne
    (show B-δ^3 < sSup Values from sub_lt_self _ (by positivity))
  obtain ⟨ok,zero⟩ := initial_ok h
  obtain ⟨⟨w,β⟩,bm⟩ := best δ ⟨_,ok⟩
  obtain ⟨G,dom,ass⟩ := Set.mem_iUnion.mp bm.1
  obtain ⟨K,onK,full,a⟩ := saturate G w ass
  have d := mono dom onK
  have e := (bm.2 _ ok).1
  simp only [objective,zero,mul_zero,sub_zero] at e
  have le : β ≤ B := le_csSup bounded (show β ∈ Values from ⟨Host U, inferInstance,K,w,d⟩)
  have nn : 0 ≤ marked w := sum_nonneg fun i _ => d.1 i
  refine ⟨U,f,K,w,β,d,a,full,bm,optimal bm a,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  · linarith [mul_nonneg hp.le nn]

end Slots
