import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Exchange
open Finset
variable {V K : Type*} [Fintype V] [Fintype K]
abbrev Vec (V : Type*) := V → ℝ
def dot (x y : Vec V) := ∑ i, x i * y i
def deg (A : V → V → ℝ) (x : Vec V) : Vec V := fun i => ∑ j, A i j * x j
def B (A : V → V → ℝ) (x y : Vec V) := dot x (deg A y)
def Q (A : V → V → ℝ) (x : Vec V) := B A x x / 2
def Half (w s : Vec V) := (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ ∑ i, s i = 1/2
def Box (s a : Vec V) := ∀ i, 0 ≤ a i ∧ a i ≤ s i
def Ind (A : V → V → ℝ) (a : Vec V) := ∀ i j, a i ≠ 0 → a j ≠ 0 → A i j = 0
structure Legal (A : V → V → ℝ) (s t a b : Vec V) : Prop where
  left : Box s a
  right : Box t b
  eq : ∑ i, a i = ∑ i, b i
  ia : Ind A a
  ib : Ind A b
def OrderedAt (A : V → V → ℝ) (s t : Vec V) (l : ℝ) :=
  (∀ i, 0 < s i → deg A s i ≤ l) ∧ (∀ i, 0 < t i → l ≤ deg A s i)
variable {A : V → V → ℝ} {w s t a b : Vec V} {l : ℝ}
def p (A : V → V → ℝ) (s : Vec V) (l : ℝ) : Vec V := fun i => max (l - deg A s i) 0
def r (A : V → V → ℝ) (s : Vec V) (l : ℝ) : Vec V := fun i => max (deg A s i - l) 0
theorem symm (h : ∀ i j, A i j = A j i) (x y : Vec V) : B A x y = B A y x := by
  unfold B dot deg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]; ring

theorem zero (h : Ind A a) : B A a a = 0 := by
  unfold B dot deg
  simp only [mul_sum]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases hi : a i = 0
  · simp [hi]
  by_cases hj : a j = 0
  · simp [hj]
  simp [h i j hi hj]

theorem subadd (A : V → V → ℝ) (s a b y : Vec V) :
    B A (s-a+b) y = B A s y - B A a y + B A b y := by
  simp [B, dot, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib]

theorem raw (h : ∀ i j, A i j = A j i) (ia : Ind A a) (ib : Ind A b) (s : Vec V) :
    Q A (s-a+b) - Q A s = B A b s - B A a s - B A a b := by
  unfold Q
  rw [subadd, symm h s (s-a+b), symm h a (s-a+b), symm h b (s-a+b),
    subadd, subadd, subadd, zero ia, zero ib, symm h s a, symm h s b, symm h b a]
  ring

theorem prices (o : OrderedAt A s t l) (ha : Box s a) (hb : Box t b)
    (eq : ∑ i, a i = ∑ i, b i) :
    dot a (p A s l) + dot b (r A s l) = B A b s - B A a s := by
  have hp : dot a (p A s l) = l * ∑ i, a i - B A a s := by
    unfold B dot
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (ha i).1.eq_or_lt with e|e
    · simp [← e]
    · unfold p
      rw [max_eq_left (sub_nonneg.mpr (o.1 i (e.trans_le (ha i).2)))]
      ring
  have hr : dot b (r A s l) = B A b s - l * ∑ i, b i := by
    unfold B dot
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (hb i).1.eq_or_lt with e|e
    · simp [← e]
    · unfold r
      rw [max_eq_left (sub_nonneg.mpr (o.2 i (e.trans_le (hb i).2)))]
      ring
  rw [hp,hr,eq]
  ring

theorem identity (h : ∀ i j, A i j = A j i) (o : OrderedAt A s t l)
    (e : Legal A s t a b) :
    Q A (s-a+b) - Q A s = dot a (p A s l) + dot b (r A s l) - B A a b := by
  rw [prices o e.left e.right e.eq, raw h e.ia e.ib]

theorem feasible (hs : Half w s) (e : Legal A s (w-s) a b) : Half w (s-a+b) := by
  constructor
  · intro i
    have hb := e.right i
    simp only [Pi.sub_apply, Pi.add_apply] at hb ⊢
    constructor <;> linarith [(hs.1 i).2,(e.left i).1,(e.left i).2]
  · simp only [Pi.add_apply, Pi.sub_apply,sum_add_distrib,sum_sub_distrib,hs.2,e.eq]
    ring

def Fits (s : Vec V) (z : Vec K) (a : K → Vec V) := ∀ i, ∑ k, z k * a k i ≤ s i
theorem budget {z : Vec K} {x : K → Vec V} (f : Fits s z x) {u : Vec V} (hu : ∀ i, 0 ≤ u i) :
    ∑ k, z k * dot (x k) u ≤ dot s u := by
  unfold dot
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp only [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (f i) (hu i)

structure Pack (A : V → V → ℝ) (s t : Vec V) (z : Vec K) (x y : K → Vec V) : Prop where
  pos : ∀ k, 0 ≤ z k
  legal : ∀ k, Legal A s t (x k) (y k)
  left : Fits s z x
  right : Fits t z y

variable {z : Vec K} {x y : K → Vec V}
def gain (A : V → V → ℝ) (z : Vec K) (x y : K → Vec V) := ∑ k, z k * B A (x k) (y k)
theorem dual (f : Pack A s t z x y) {u v : Vec V} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (d : ∀ k, B A (x k) (y k) ≤ dot (x k) u + dot (y k) v) :
    gain A z x y ≤ dot s u + dot t v := by
  apply le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (d k) (f.pos k))
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (budget f.left hu) (budget f.right hv)

theorem total (h : ∀ i j, A i j = A j i) (hw : ∑ i, w i = 1)
    (hs : Half w s) (o : OrderedAt A s (w-s) l) :
    dot s (p A s l) + dot (w-s) (r A s l) = B A s w - 4*Q A s := by
  have eq : ∑ i, s i = ∑ i, (w-s) i := by
    simp only [Pi.sub_apply,sum_sub_distrib,hw,hs.2]
    norm_num
  rw [prices o (a:=s) (b:=w-s) (fun i => ⟨(hs.1 i).1,le_rfl⟩)
    (fun i => ⟨sub_nonneg.mpr (hs.1 i).2,le_rfl⟩) eq, symm h s w]
  have e : B A (w-s) s = B A w s - B A s s := by simp [B,dot,sub_mul,sum_sub_distrib]
  rw [e,Q]
  ring

theorem packing (h : ∀ i j, A i j = A j i) (hw : ∑ i, w i = 1)
    (hs : Half w s) (o : OrderedAt A s (w-s) l) (f : Pack A s (w-s) z x y) :
    ∑ k, z k * (Q A (s-x k+y k) - Q A s) ≤ B A s w - 4*Q A s - gain A z x y := by
  rw [← total h hw hs o]
  simp only [fun k => identity h o (f.legal k), mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  exact sub_le_sub (add_le_add (budget f.left (u := p A s l) (fun _ => le_max_right _ _))
    (budget f.right (u := r A s l) (fun _ => le_max_right _ _))) le_rfl

open Classical in
def spike (i : V) (m : ℝ) : Vec V := fun j => if j = i then m else 0

omit [Fintype V] in
theorem spike_ind (d : ∀ i, A i i = 0) (i : V) (m : ℝ) : Ind A (spike i m) := by
  classical
  intro u v hu hv
  have e : u = i := by by_contra hn; simp [spike,hn] at hu
  have g : v = i := by by_contra hn; simp [spike,hn] at hv
  rw [e,g,d]

omit [Fintype V] in
theorem spike_box (h : ∀ i, 0 ≤ s i) {i : V} {m : ℝ} (hm : 0 ≤ m) (e : m ≤ s i) :
    Box s (spike i m) := by
  classical
  intro j
  by_cases hj : j = i
  · subst j
    simpa [spike] using And.intro hm e
  simp [spike,hj,h]

theorem order (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (nonneg : ∀ i j, 0 ≤ A i j) (hw : ∑ i, w i = 1) (hs : Half w s)
    (opt : ∀ u, Half w u → Q A s ≤ Q A u) :
    ∃ l, OrderedAt A s (w-s) l := by
  classical
  let F := univ.filter fun i => 0 < (w-s) i
  have ne : F.Nonempty := by
    by_contra hn
    have e : ∀ i, w i ≤ s i := by
      intro i
      by_contra! hi
      exact hn ⟨i,mem_filter.mpr ⟨mem_univ _, sub_pos.mpr hi⟩⟩
    linarith [sum_le_sum (s := univ) (fun i _ => e i),hs.2]
  obtain ⟨j,hj,least⟩ := exists_min_image F (deg A s) ne
  refine ⟨deg A s j, ?_, fun i hi => least i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  intro i hi
  let m := min (s i) ((w-s) j)
  have hm : 0 < m := lt_min hi (mem_filter.mp hj).2
  have legal : Legal A s (w-s) (spike i m) (spike j m) :=
    ⟨spike_box (fun k => (hs.1 k).1) hm.le (min_le_left _ _),
     spike_box (fun k => sub_nonneg.mpr (hs.1 k).2) hm.le (min_le_right _ _),
     by simp [spike],spike_ind d i m,spike_ind d j m⟩
  have e := sub_nonneg.mpr (opt _ (feasible hs legal))
  rw [raw h legal.ia legal.ib] at e
  have spikeB (k : V) (v : Vec V) : B A (spike k m) v = m * deg A v k := by
    simp [B,dot,spike,ite_mul]
  rw [spikeB,spikeB,spikeB] at e
  have z0 : 0 ≤ deg A (spike j m) i := sum_nonneg fun k _ =>
    mul_nonneg (nonneg i k) (legal.right k).1
  exact le_of_mul_le_mul_left (by linarith [mul_nonneg hm.le z0]) hm

theorem optimum_bound (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (nonneg : ∀ i j, 0 ≤ A i j) (hw : ∑ i, w i = 1) (hs : Half w s)
    (opt : ∀ u, Half w u → Q A s ≤ Q A u) (f : Pack A s (w-s) z x y) :
    gain A z x y ≤ B A s w - 4*Q A s := by
  obtain ⟨l,o⟩ := order h d nonneg hw hs opt
  exact sub_nonneg.mp ((sum_nonneg fun k _ => mul_nonneg (f.pos k)
    (sub_nonneg.mpr (opt _ (feasible hs (f.legal k))))).trans (packing h hw hs o f))

theorem gate_min (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (nonneg : ∀ i j, 0 ≤ A i j) (hw : ∑ i, w i = 1) (hs : Half w s)
    (opt : ∀ u, Half w u → Q A s ≤ Q A u) (f : Pack A s (w-s) z x y)
    (g : B A s w - 2/25 ≤ gain A z x y) : Q A s ≤ 1/50 := by
  linarith [optimum_bound h d nonneg hw hs opt f]

theorem gate_four (h : ∀ i j, A i j = A j i) (hw : ∑ i, w i = 1)
    (hs : Half w s) (o : OrderedAt A s (w-s) l) (f : Pack A s (w-s) z x y)
    (g : B A s w - 2/25 ≤ gain A z x y) (cap : ∑ k, z k ≤ 4) :
    ∃ u, Half w u ∧ Q A u ≤ 1/50 := by
  classical
  by_contra! bad
  have hs' := bad s hs
  have t := packing h hw hs o f
  have E (k : K) : 1/50 - Q A s < Q A (s-x k+y k) - Q A s := by
    linarith [bad _ (feasible hs (f.legal k))]
  have L (k : K) (_ : k ∈ univ) := mul_le_mul_of_nonneg_left (E k).le (f.pos k)
  rcases cap.eq_or_lt with he|hl
  · have ne : ∃ k, 0 < z k := by
      by_contra! hz
      linarith [sum_nonpos (s:=univ) fun k _ => hz k]
    obtain ⟨j,hj⟩ := ne
    have strict := sum_lt_sum L ⟨j,mem_univ _,mul_lt_mul_of_pos_left (E j) hj⟩
    rw [← sum_mul,he] at strict
    linarith
  · have e := sum_le_sum L
    rw [← sum_mul] at e
    linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hs')]

end Exchange
