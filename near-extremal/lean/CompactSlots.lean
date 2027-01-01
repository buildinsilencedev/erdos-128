import Bridge
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
noncomputable section
namespace Slots
open Finset AstraA Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w s : V → ℝ}

def trunc (s w : V → ℝ) (i : V) := min (s i) (w i)
def refill (s w : V → ℝ) (i : V) :=
  let x := trunc s w
  x i + (1/2-M x) / max (1/2) (1-M x) * (w i - x i)

theorem feasible (hw : 0 ≤ w) (hm : M w = 1) (hs : 0 ≤ s) (he : M s = 1/2) :
    Exchange.Half w (refill s w) := by
  let x := trunc s w
  have hx : 0 ≤ x := fun i => le_min (hs i) (hw i)
  have l : x ≤ w := fun i => min_le_right _ _
  have u : M x ≤ 1/2 := (Mmono (show x ≤ s from fun i => min_le_left _ _)).trans he.le
  let t := (1/2-M x) / max (1/2) (1-M x)
  have p : 0 < 1-M x := by linarith
  have et : t = (1/2-M x)/(1-M x) := by unfold t; rw [max_eq_right (by linarith)]
  have ht : 0 ≤ t := by rw [et]; exact div_nonneg (sub_nonneg.mpr u) p.le
  have kt : t ≤ 1 := by rw [et]; exact (div_le_iff₀ p).mpr (by linarith)
  constructor
  · intro i
    change 0 ≤ x i + t*(w i-x i) ∧ x i + t*(w i-x i) ≤ w i
    have h := sub_nonneg.mpr (l i)
    exact ⟨add_nonneg (hx i) (mul_nonneg ht h),by linarith [mul_le_of_le_one_left h kt]⟩
  · change M (x + t • (w-x)) = 1/2
    rw [Madd,Mscale,Msub,hm,et,div_mul_cancel₀ _ p.ne']
    ring

theorem fixed (h : Exchange.Half w s) : refill s w = s := by
  have e : trunc s w = s := funext fun i => min_eq_left (h.1 i).2
  funext i
  simp [refill,e,show M s = 1/2 from h.2]

theorem continuousQ (G : Graph V) : Continuous (Q G) := by
  rw [← funext (Checkpoint.eqCost G)]
  unfold Exchange.Q Exchange.B Exchange.dot Exchange.deg
  fun_prop

theorem cont (s : V → ℝ) : Continuous (refill s) := by
  unfold refill trunc M
  fun_prop (disch := intro; exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)))


abbrev Pt (V : Type*) := (V → ℝ) × ℝ
def Domain (G : Graph V) (p : Pt V) :=
  0 ≤ p.1 ∧ M p.1 = 1 ∧ 0 ≤ p.2 ∧ ∀ s, Exchange.Half p.1 s → p.2 ≤ Q G s

theorem attained (G : Graph V) (hw : 0 ≤ w) (hm : M w = 1) :
    ∃ b, Domain G (w,b) ∧ Has G w (1/2) b := by
  obtain ⟨s,h,_,o⟩ := Exchange.attained (Checkpoint.ms G) (Checkpoint.md G) (Checkpoint.mn G)
    (fun i => hw i) hm
  simp only [Checkpoint.eqCost] at o
  exact ⟨Q G s,⟨hw,hm,negQ G (fun i => (h.1 i).1 : 0 ≤ s),o⟩,
    s,fun i => (h.1 i).1,fun i => (h.1 i).2,h.2,le_rfl⟩

theorem compact (G : Graph V) : IsCompact {p | Domain G p} := by
  let T := {s : V → ℝ // 0 ≤ s ∧ M s = 1/2}
  have eq : {p | Domain G p} = {p : Pt V | 0 ≤ p.1 ∧ M p.1 = 1 ∧ 0 ≤ p.2} ∩
      ⋂ s : T, {p : Pt V | p.2 ≤ Q G (refill s.val p.1)} := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · rintro ⟨hw,hm,hb,h⟩
      exact ⟨⟨hw,hm,hb⟩,fun s => h _ (feasible hw hm s.property.1 s.property.2)⟩
    · rintro ⟨⟨hw,hm,hb⟩,h⟩
      refine ⟨hw,hm,hb,fun s hs => ?_⟩
      have q := h ⟨s,fun i => (hs.1 i).1,hs.2⟩
      simpa only [fixed hs] using q
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=((0,0) : Pt V)) (b:=((1,1) : Pt V)))
  · rw [eq]
    apply IsClosed.inter
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_eq (show Continuous (fun p : Pt V => M p.1) by unfold M; fun_prop) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
    exact isClosed_iInter fun s => isClosed_le continuous_snd
      ((continuousQ G).comp ((cont s.val).comp continuous_fst))
  · intro p hp
    obtain ⟨hw,hm,hb,h⟩ := hp
    refine ⟨⟨hw,hb⟩,?_,?_⟩
    · intro i
      change p.1 i ≤ 1
      exact (single_le_sum (f:=p.1) (fun j _ => hw j) (mem_univ i)).trans hm.le
    · obtain ⟨b,_,s,hs,hu,he,_⟩ := attained G hw hm
      have hh := h s ⟨fun i => ⟨hs i,hu i⟩,he⟩
      have hq := mantel G hs
      change p.2 ≤ 1
      unfold Q at hh
      nlinarith

abbrev Host (U : Type*) := U ⊕ Finset U
variable {U : Type*} [Fintype U]
def independent (G : Graph (Host U)) (S : Finset U) :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ G.adj (.inl i) (.inl j)
def Assigned (G : Graph (Host U)) (w : Host U → ℝ) :=
  ∀ S : Finset U, independent G S → (∀ i ∈ S, 0 < w (.inl i)) →
    ∀ i ∈ S, G.adj (.inr S) (.inl i)
theorem closedAssigned (G : Graph (Host U)) : IsClosed {p : Pt (Host U) | Assigned G p.1} := by
  let T := {S : Finset U // independent G S ∧ ¬ ∀ i ∈ S, G.adj (.inr S) (.inl i)}
  have eq : {p : Pt (Host U) | Assigned G p.1} =
      ⋂ S : T, (⋂ i ∈ S.val, {p : Pt (Host U) | 0 < p.1 (.inl i)})ᶜ := by
    ext p
    simp only [Set.mem_iInter,Set.mem_compl_iff,Set.mem_ofPred_eq]
    constructor
    · exact fun h S e => S.property.2 (h _ S.property.1 e)
    intro h S hi hp
    by_contra bad
    exact h ⟨S,hi,bad⟩ hp
  rw [eq]
  exact isClosed_iInter fun S => IsOpen.isClosed_compl
    (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
      ((continuous_apply _).comp continuous_fst))

def region (U : Type*) [Fintype U] :=
  ⋃ G : Graph (Host U), {p | Domain G p} ∩ {p | Assigned G p.1}

theorem compact_region (U : Type*) [Fintype U] : IsCompact (region U) := by
  let _ : Finite (Graph (Host U)) := Finite.of_injective Graph.adj (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    change a = d at h
    subst d
    rfl)
  exact isCompact_iUnion fun G => (compact G).inter_right (closedAssigned G)

def newSlots (U : Type*) [Fintype U] : Finset (Host U) := univ.image Sum.inr
def marked (w : Host U → ℝ) := ∑ i ∈ newSlots U, w i
def objective (δ : ℝ) (p : Pt (Host U)) := p.2 - δ*marked p.1
def normSq (p : Pt V) := ∑ i, (p.1 i)^2
def Best (δ : ℝ) (p : Pt (Host U)) :=
  p ∈ region U ∧ ∀ q ∈ region U, objective δ q ≤ objective δ p ∧
    (objective δ q = objective δ p → normSq q ≤ normSq p)

theorem best (δ : ℝ) (hne : (region U).Nonempty) : ∃ p : Pt (Host U), Best δ p := by
  have hc : Continuous (objective (U:=U) δ) := by unfold objective marked; fun_prop
  obtain ⟨x,hx,o⟩ := (compact_region U).exists_isMaxOn hne hc.continuousOn
  have hs := (compact_region U).inter_right
    (isClosed_eq hc (continuous_const (y:=objective δ x)))
  obtain ⟨y,hy,f⟩ := hs.exists_isMaxOn ⟨x,hx,rfl⟩ (f:=normSq)
    (by unfold normSq; fun_prop)
  refine ⟨y,hy.1,fun q hq => ?_⟩
  have e : objective δ y = objective δ x := hy.2
  exact ⟨(o hq).trans e.ge,fun eq => f ⟨hq,eq.trans e⟩⟩

def seedAdj (G : Graph U) : Host U → Host U → Prop
  | .inl i, .inl j => G.adj i j
  | .inl i, .inr S | .inr S, .inl i => i ∈ S ∧ ∀ j ∈ S, ∀ k ∈ S, ¬ G.adj j k
  | .inr _, .inr _ => False

def seed (G : Graph U) : Graph (Host U) where
  adj := seedAdj G
  symm := by rintro (i|i) (j|j) h <;> first | exact h | exact G.symm h
  free := by
    rintro (i|i) (j|j) (k|k) a b c
    all_goals simp only [seedAdj] at a b c
    · exact G.free a b c
    · exact b.2 i b.1 j c.1 a
    · exact a.2 i a.1 k c.1 b
    · exact a.2 j a.1 k b.1 c

def initial (w : U → ℝ) : Host U → ℝ := Sum.elim w (fun _ => 0)
theorem initial_cost (G : Graph U) (w : U → ℝ) : Q (seed G) (initial w) = Q G w := by
  simp [Q,E,D,M,cut,Fintype.sum_sum_type,initial]
  apply sum_congr rfl
  intro i _
  congr 1
theorem initial_mass (w : U → ℝ) : M (initial w) = M w := by
  simp [M,Fintype.sum_sum_type,initial]
theorem initial_ok {G : Graph U} {w : U → ℝ} {b : ℝ} (h : Domain G (w,b)) :
    (initial w,b) ∈ region U ∧ marked (initial w) = 0 := by
  have hw : 0 ≤ initial w := by
    rintro (i|S)
    · exact h.1 i
    · exact le_rfl
  constructor
  · apply Set.mem_iUnion.mpr
    refine ⟨seed G,⟨hw,(initial_mass w).trans h.2.1,h.2.2.1,?_⟩,?_⟩
    · intro s hs
      let y := fun i => s (.inl i)
      have sy : s = initial y := by
        funext i
        cases i with
        | inl i => rfl
        | inr S => exact le_antisymm (hs.1 (.inr S)).2 (hs.1 (.inr S)).1
      rw [sy,initial_cost]
      refine h.2.2.2 y ⟨fun i => hs.1 (.inl i),?_⟩
      have e : M s = 1/2 := hs.2
      rw [sy,initial_mass] at e
      exact e
    · intro S hi _ i hmem
      exact ⟨hmem,hi⟩
  · unfold marked
    apply sum_eq_zero
    intro i hi
    obtain ⟨S,_,rfl⟩ := mem_image.mp hi
    rfl

end Slots
