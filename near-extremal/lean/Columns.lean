import Exchange
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
noncomputable section
namespace Exchange
open Finset Classical
variable {V : Type*} [Fintype V]
def free (c x : Vec V) := univ.filter fun i => 0 < x i ∧ x i < c i
def move (x : Vec V) (i j : V) (u : ℝ) : Vec V :=
  fun k => x k + u * ((if k = i then 1 else 0) - (if k = j then 1 else 0))
def dist (c x : Vec V) (i j : V) := min (c i - x i) (x j)
def face (c x y : Vec V) :=
  Box c y ∧ (∑ k, y k) = ∑ k, x k ∧ ∀ k, k ∉ free c x → y k = x k
variable {c x : Vec V} {i j : V}
theorem endpoint (h : Box c x) (hi : i ∈ free c x) (hj : j ∈ free c x) (hne : i ≠ j) :
    0 < dist c x i j ∧ face c x (move x i j (dist c x i j)) ∧
    (free c (move x i j (dist c x i j))).card < (free c x).card := by
  let u := dist c x i j
  have hu : 0 < u := lt_min (sub_pos.mpr (mem_filter.mp hi).2.2) (mem_filter.mp hj).2.1
  have ei : move x i j u i = x i + u := by simp [move,hne]
  have ej : move x i j u j = x j - u := by simp [move,hne.symm,sub_eq_add_neg]
  have hf : ∀ k, k ∉ free c x → move x i j u k = x k := by
    intro k hk
    simp [move,show k ≠ i by rintro rfl; contradiction,show k ≠ j by rintro rfl; contradiction]
  refine ⟨hu,⟨?_,?_,hf⟩,?_⟩
  · intro k
    by_cases a : k = i
    · subst k
      rw [ei]
      constructor <;> linarith [(h i).1, show u ≤ c i - x i from min_le_left _ _]
    by_cases b : k = j
    · subst k
      rw [ej]
      constructor <;> linarith [(h j).2, show u ≤ x j from min_le_right _ _]
    simpa [move,a,b] using h k
  · simp [move,sum_add_distrib,← mul_sum,sum_sub_distrib]
  · apply card_lt_card
    constructor
    · intro k hk
      by_contra he
      have e := (mem_filter.mp hk).2
      rw [hf k he] at e
      exact he (mem_filter.mpr ⟨mem_univ _,e⟩)
    · intro sub
      have a := (mem_filter.mp (sub hi)).2.2
      have b := (mem_filter.mp (sub hj)).2.1
      rw [ei] at a
      rw [ej] at b
      rcases le_total (c i-x i) (x j) with l|l
      · linarith [show u = c i-x i from min_eq_left l]
      · linarith [show u = x j from min_eq_right l]

def L (v : Vec (V ⊕ V)) : Vec V := fun i => v (.inl i)
def R (c v : Vec (V ⊕ V)) : Vec V := fun i => c (.inr i) - v (.inr i)
def score (A : V → V → ℝ) (c v : Vec (V ⊕ V)) := B A (L v) (R c v)

theorem bend {A : V → V → ℝ} (ha : ∀ i j, 0 ≤ A i j) (c v : Vec (V ⊕ V))
    (i j : V ⊕ V) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    (u+t)*score A c v ≤ t*score A c (move v i j u) + u*score A c (move v j i t) := by
  unfold score B dot deg
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro m _
  let d (a : V ⊕ V) : ℝ := (if a = i then (1:ℝ) else 0) - (if a = j then 1 else 0)
  have sign : 0 ≤ -d (.inl k)*d (.inr m) := by
    unfold d
    split_ifs <;> norm_num <;> grind
  have nn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu.le ht.le)
    (add_pos hu ht).le) (ha k m)) sign
  have mv (a) : move v j i t a = v a - t * d a := by unfold move d; split_ifs <;> ring
  have mu (a) : move v i j u a = v a + u * d a := by unfold move d; split_ifs <;> ring
  unfold L R
  rw [mv,mv,mu,mu]
  linarith only [nn]

def vertices (c : Vec V) (m : ℝ) := {v : Vec V // Box c v ∧ ∑ i, v i = m ∧ (free c v).card ≤ 1}
theorem finite_vertices (c : Vec V) (m : ℝ) : Finite (vertices c m) := by
  let code (v : vertices c m) := (free c v.val,univ.filter fun i => v.val i = 0)
  apply Finite.of_injective code
  intro a b eq
  have e := congrArg Prod.fst eq
  have f := congrArg Prod.snd eq
  dsimp only [code] at e f
  have fixed (i) (hi : i ∉ free c a.val) : a.val i = b.val i := by
    have z : a.val i = 0 ↔ b.val i = 0 := by
      simpa using (show i ∈ (univ.filter fun i => a.val i = 0) ↔ i ∈ (univ.filter fun i => b.val i = 0) by rw [f])
    by_cases h : a.val i = 0
    · rw [h,z.mp h]
    have hb := hi
    rw [e] at hb
    simp [free] at hi hb
    have hx := a.property.1 i
    have hy := b.property.1 i
    linarith [hi (lt_of_le_of_ne hx.1 (Ne.symm h)),hb (lt_of_le_of_ne hy.1 (Ne.symm (mt z.mpr h)))]
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ free c a.val
  · have ee : ∑ j ∈ univ.erase i, a.val j = ∑ j ∈ univ.erase i, b.val j := by
      apply sum_congr rfl
      intro j hj
      apply fixed
      intro h
      exact (mem_erase.mp hj).1 (card_le_one.mp a.property.2.2 j h i hi)
    linarith [univ.sum_erase_add a.val (mem_univ i),univ.sum_erase_add b.val (mem_univ i),
      a.property.2.1,b.property.2.1]
  exact fixed i hi

def encode (a b : Vec V) := Sum.elim a b
variable {s t a b : Vec V} {A : V → V → ℝ} {v y : Vec (V ⊕ V)}
theorem inside (e : Legal A s t (L v) (R (encode s t) v)) : Box (encode s t) v := by
  rintro (i|i)
  · exact e.left i
  · have h := e.right i
    simp [R,encode] at h ⊢
    constructor <;> linarith

theorem face_legal (e : Legal A s t (L v) (R (encode s t) v)) (f : face (encode s t) v y) :
    Legal A s t (L y) (R (encode s t) y) := by
  have left (i) (h : L y i ≠ 0) : L v i ≠ 0 := by
    intro z
    apply h
    exact (f.2.2 (.inl i) (by simp [free,show v (.inl i) = 0 from z])).trans z
  have right (i) (h : R (encode s t) y i ≠ 0) : R (encode s t) v i ≠ 0 := by
    intro z
    apply h
    unfold R at *
    rw [f.2.2 (.inr i) (by simp [free,sub_eq_zero.mp z])]
    exact z
  refine ⟨fun i => f.1 (.inl i),?_,?_,fun i j h g => e.ia i j (left i h) (left j g),
    fun i j h g => e.ib i j (right i h) (right j g)⟩
  · intro i
    have q := f.1 (.inr i)
    simp [R,encode] at q ⊢
    constructor <;> linarith
  · have q := f.2.1
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at q
    have eq := e.eq
    simp only [L,R,sum_sub_distrib] at eq ⊢
    linarith

/-- A finite tree. At a split the children have weights d/(u+d), u/(u+d). -/
inductive Mix (A : V → V → ℝ) (s t : Vec V) : Vec V → Vec V → Prop
  | leaf (a b : Vec V) (e : Legal A s t a b)
      (h : (free (encode s t) (encode a (t-b))).card ≤ 1) : Mix A s t a b
  | split (a b a₁ b₁ a₂ b₂ : Vec V) (u d : ℝ) (hu : 0 < u) (hd : 0 < d)
      (xa : ∀ i, (u+d)*a i = d*a₁ i + u*a₂ i)
      (xb : ∀ i, (u+d)*b i = d*b₁ i + u*b₂ i)
      (g : (u+d)*B A a b ≤ d*B A a₁ b₁ + u*B A a₂ b₂)
      (one : Mix A s t a₁ b₁) (two : Mix A s t a₂ b₂) : Mix A s t a b

theorem split_all {v : Vec (V ⊕ V)} (ha : ∀ i j, 0 ≤ A i j) (e : Legal A s t (L v) (R (encode s t) v)) :
    Mix A s t (L v) (R (encode s t) v) := by
  let c := encode s t
  by_cases h : (free c v).card ≤ 1
  · apply Mix.leaf _ _ e
    have eq : encode (L v) (t - R (encode s t) v) = v := by
      funext i
      cases i <;> simp [encode,L,R]
    rw [eq]
    exact h
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge h)
  obtain ⟨hu,fu,cu⟩ := endpoint (inside e) hi hj ne
  obtain ⟨hd,fd,cd⟩ := endpoint (inside e) hj hi ne.symm
  have one := split_all ha (face_legal e fu)
  have two := split_all ha (face_legal e fd)
  refine Mix.split _ _ _ _ _ _ _ _ hu hd ?_ ?_ (bend ha c v i j hu hd) one two
  · intro k
    unfold L move
    ring
  · intro k
    unfold R move
    ring
termination_by (free (encode s t) v).card
decreasing_by all_goals assumption

theorem reduce_column (ha : ∀ i j, 0 ≤ A i j) (e : Legal A s t a b) : Mix A s t a b := by
  have q : R (encode s t) (encode a (t-b)) = b := by funext i; simp [R,encode]
  have z : Legal A s t (L (encode a (t-b))) (R (encode s t) (encode a (t-b))) := by
    rw [q]
    exact e
  have y := split_all ha z
  rw [q] at y
  exact y

def Column (A : V → V → ℝ) (s t : Vec V) := {ab : Vec V × Vec V //
  Legal A s t ab.1 ab.2 ∧ (free (encode s t) (encode ab.1 (t-ab.2))).card ≤ 1}

theorem finite_columns (A : V → V → ℝ) (s t : Vec V) : Finite (Column A s t) := by
  let f : Column A s t → vertices (encode s t) (∑ i, t i) := fun ab =>
    ⟨encode ab.val.1 (t-ab.val.2),by
      have e := ab.property.1
      refine ⟨?_,?_,ab.property.2⟩
      · rintro (i|i)
        · exact e.left i
        · change 0 ≤ t i - ab.val.2 i ∧ t i - ab.val.2 i ≤ t i
          constructor <;> linarith [(e.right i).1,(e.right i).2]
      · rw [Fintype.sum_sum_type]
        simp [encode,sum_sub_distrib,e.eq]⟩
  let _ := finite_vertices (encode s t) (∑ i, t i)
  apply Finite.of_injective f
  intro a b h
  have e := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrFun e (.inl i)
  · funext i
    simpa [f,encode] using congrFun e (.inr i)

theorem lift_dual (ha : ∀ i j, 0 ≤ A i j) (e : Legal A s t a b)
    (u v : Vec V) (q : ℝ) (h : ∀ ab : Column A s t,
      B A ab.val.1 ab.val.2 ≤ dot ab.val.1 u + dot ab.val.2 v + q) :
    B A a b ≤ dot a u + dot b v + q := by
  have aux (a b : Vec V) (m : Mix A s t a b) :
      B A a b ≤ dot a u + dot b v + q := by
    induction m with
    | leaf a b e h' => exact h ⟨(a,b),e,h'⟩
    | split a b a₁ b₁ a₂ b₂ x y hx hy ea eb g _ _ ih jh =>
      have linear (r s t w : Vec V) (eq : ∀ i, (x+y)*r i = y*s i + x*t i) :
          (x+y)*dot r w = y*dot s w + x*dot t w := by
        simp only [dot,mul_sum,← sum_add_distrib,← mul_assoc,eq,add_mul]
      apply le_of_mul_le_mul_left _ (add_pos hx hy)
      linarith only [g,linear _ _ _ u ea,linear _ _ _ v eb,
        mul_le_mul_of_nonneg_left ih hy.le,mul_le_mul_of_nonneg_left jh hx.le]
  exact aux a b (reduce_column ha e)

end Exchange
