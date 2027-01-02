import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXI
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

def Indep (A : V → V → Prop) (s : Finset V) := ∀ i ∈ s, ∀ j ∈ s, ¬A i j
def jump (A : V → V → Prop) (s : Finset V) (v : V) :=
  insert v (s.filter fun j => ¬A v j)

theorem propagate (A : V → V → Prop) (sym : ∀ i j,A i j → A j i)
    (irr : ∀ i,¬A i i)
    (conn : ∀ P : V → Prop,(∀ i j,P i → A i j → P j) → ∀ i j,P i → P j)
    (side : Finset V → Prop)
    (move : ∀ s,Indep A s → ∀ i ∈ s,∀ j,A i j → (side s ↔ side (jump A s j)))
    (v : V) (start : side {v}) :
    ∀ s,Indep A s → s.Nonempty → side s := by
  have one (i : V) : side {i} := by
    refine conn (fun j => side {j}) ?_ v i start
    intro a b ha e
    have h : Indep A {a} := by simpa [Indep] using irr a
    have eq : jump A {a} b={b} := by
      ext k
      simp [jump]
      have z := sym a b e
      grind
    simpa only [eq] using (move _ h a (mem_singleton_self a) b e).mp ha
  by_contra! h
  obtain ⟨s,hs,ne,bad⟩ := h
  let F := univ.filter fun u : Finset V => Indep A u ∧ u.Nonempty ∧ ¬side u
  obtain ⟨u,hu,mi⟩ := exists_min_image F card ⟨s,mem_filter.mpr ⟨mem_univ _,hs,ne,bad⟩⟩
  obtain ⟨iu,⟨z,hz⟩,bu⟩ := (mem_filter.mp hu).2
  obtain ⟨x,hx,xz⟩ : ∃ x ∈ u,x≠z := by
    by_contra! e
    have eq : u={z} := by ext a;simp;exact ⟨e a,fun h => h.symm ▸ hz⟩
    exact bu (eq.symm ▸ one z)
  let P := fun i => ∃ r ∈ F,r.card=u.card ∧ z ∈ r ∧ i ∈ r ∧ i≠z
  have step (i j : V) (hi : P i) (e : A i j) : P j := by
    obtain ⟨r,hr,cr,zr,ir,iz⟩ := hi
    obtain ⟨ind,_,bs⟩ := (mem_filter.mp hr).2
    have jr : j ∉ r := fun t => ind i ir j t e
    let t := r.filter fun k => ¬A j k
    have sub : t ⊆ r.erase i := by
      intro k hk
      obtain ⟨a,b⟩ := mem_filter.mp hk
      exact mem_erase.mpr ⟨fun eq => b (eq.symm ▸ sym i j e),a⟩
    have jt : j ∉ t := fun h => jr (mem_filter.mp h).1
    have ok : Indep A (insert j t) := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact irr _
      · exact (mem_filter.mp hb).2
      · exact fun h => (mem_filter.mp ha).2 (sym _ _ h)
      exact ind _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    have f : insert j t ∈ F := mem_filter.mpr ⟨mem_univ _,ok,insert_nonempty _ _,fun h =>
      bs ((move _ ind i ir j e).mpr h)⟩
    have l := mi _ f
    rw [card_insert_of_notMem jt,←cr] at l
    have a := card_erase_add_one ir
    have b := card_le_card sub
    have eq : t=r.erase i := eq_of_subset_of_card_le sub (by omega)
    refine ⟨_,f,by rw [card_insert_of_notMem jt];omega,mem_insert_of_mem ?_,mem_insert_self _ _,fun h => jr (h.symm ▸ zr)⟩
    rw [eq];exact mem_erase.mpr ⟨Ne.symm iz,zr⟩
  obtain ⟨_,_,_,_,_,n⟩ := conn P step x z ⟨u,hu,rfl,hz,hx,xz⟩
  exact n rfl

omit [Fintype V] in
theorem emptyList (a w : ℝ) (low high : V → ℝ) (L : Finset V)
    (small : ∀ j ∈ L,w≤high j-low j) (wp : 0<w)
    (l : ∑ j ∈ L, high j < a) (u : a<w+∑ j ∈ L,low j) : L=∅ := by
  by_contra e
  obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr e
  have z := single_le_sum (f:=fun j => high j-low j)
    (fun j hj => wp.le.trans (small j hj)) h
  rw [sum_sub_distrib] at z
  linarith [small i h]

theorem PATH3 (p x y z : V → ℝ) (c w : ℝ)
    (law : (∀ i,0≤p i) ∧ ∑ i,p i=1)
    (row : ∑ i,p i*x i=c) (col : ∑ i,p i*y i=c)
    (disjoint : ∀ i,x i+y i≤z i) (window : ∀ i,z i<w) : 2*c<w := by
  obtain ⟨i,h⟩ : ∃ i,0<p i := by
    by_contra! e
    linarith [sum_nonpos (s:=univ) fun j _ => e j,law.2]
  have a : ∑ j,p j*(x j+y j)<∑ j,p j*w := by
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ((disjoint j).trans (window j).le) (law.1 j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((disjoint i).trans_lt (window i)) h⟩
  simp only [mul_add,sum_add_distrib,row,col,←sum_mul,law.2,one_mul] at a
  linarith

theorem pathExclusion (w q t c Q cross : ℝ)
    (pos : 0<w) (center : 2*w≤t) (spare : t≤1/4)
    (pressure : c=t/2-2*q) (window : 2*c<w)
    (proper : Q≤1/50*(1-3*w)^2) (inc : cross≤3*t*w-4*w^2)
    (test : q≤2*w^2+Q+cross-t*(3*w/2)) : q<1/50 := by
  by_contra! e
  linarith [mul_pos pos pos,mul_nonneg (sub_nonneg.mpr e) (show 0≤1-6*w by linarith),
    mul_lt_mul_of_pos_right window pos,congrArg (fun x => x*w) pressure]

theorem isolation (i j a b n : ℝ) (bit : i=0 ∨ i=1) (bj : j≤1)
    (nn : 0<n) (ha : 0≤a) (hb : 0≤b) (diff : i=0 ∨ 0<a+b) :
    0<a+b-(n-1)*(1-i)+n*(1-i*j) := by
  rcases bit with rfl|rfl
  · linarith
  rcases diff with h|h
  · linarith
  linarith [mul_nonneg nn.le (sub_nonneg.mpr bj)]

theorem orient (i j : ℝ) (a : i=0 ∨ i=1) (_b : j=0 ∨ j=1) :
    i*(1-j)=0 ∨ j*(1-i)=0 := by
  rcases a with rfl|rfl <;> simp

theorem twoQuota (f y h δ : ℝ) (a : f=h) (b : y=h) (d : 0<δ) :
    f-δ<h-δ/2 ∧ h-δ/2<y := by constructor <;> linarith

theorem nearScale (p B L : ℝ) (p0 : 0<p) (strict : p<B) (gap : L<B) :
    ∃ k : ℝ,0<k ∧ k≤1 ∧ k*L<p ∧ p<k*B := by
  have bp := p0.trans strict
  have m := max_lt strict gap
  have a := le_max_left p L
  have b := le_max_right p L
  have z : 0<B+max p L := by linarith
  refine ⟨2*p/(B+max p L),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ z];linarith
  · rw [div_mul_eq_mul_div,div_lt_iff₀ z];linarith [mul_lt_mul_of_pos_left m p0,mul_le_mul_of_nonneg_left b p0.le]
  rw [div_mul_eq_mul_div,lt_div_iff₀ z];linarith [mul_lt_mul_of_pos_left m p0]

theorem restored (p d z : V → ℝ) (t c : ℝ) (law : (∀ i,0≤p i) ∧ ∑ i,p i=1)
    (row : ∑ i,p i*(t-d i)=c) (upper : ∀ i,z i≤t)
    (strict : ∀ i, z i<t ∨ ∀ j,z j=t) :
    (∑ i,p i*(z i-d i))≤c ∧ ((∃ i,z i<t) → (∑ i,p i*(z i-d i))<c) := by
  rw [←row]
  have le (i : V) (_ : i ∈ univ) := mul_le_mul_of_nonneg_left (sub_le_sub_right (upper i) (d i)) (law.1 i)
  refine ⟨sum_le_sum le,?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨i,h⟩ : ∃ i,0<p i := by
    by_contra! e
    linarith [sum_nonpos (s:=univ) fun k _ => e k,law.2]
  have l := (strict i).resolve_right fun e => hj.ne (e j)
  exact sum_lt_sum le ⟨i,mem_univ _,mul_lt_mul_of_pos_left (sub_lt_sub_right l _) h⟩

theorem opposite (a b c : ℝ) (n : 0<a) (z : b<0)
    (noLow : ¬ (c<0 ∧ 0<a)) (noHigh : ¬ (b<0 ∧ 0<c)) : c=0 := by
  rcases lt_trichotomy c 0 with h|h|h
  · exact False.elim (noLow ⟨h,n⟩)
  · exact h
  exact False.elim (noHigh ⟨z,h⟩)

omit [Fintype V] in
theorem toggle (m : Finset V → ℝ) (h : ℝ)
    (miss : ∀ s,m s≠h) (big : V → Prop)
    (cross : ∀ s i,i ∉ s → big i → ¬ ((m s-h)*(m (insert i s)-h)<0))
    (eligible : ∀ s i,i ∉ s → ¬big i → ¬ ((m s-h)*(m (insert i s)-h)<0))
    (s : Finset V) : (m s<h ↔ m ∅<h) := by
  induction s using Finset.induction_on with
  | empty => exact Iff.rfl
  | @insert i s n ih =>
    have a := if b : big i then cross s i n b else eligible s i n b
    rw [←ih]
    constructor
    · intro x
      rcases lt_or_gt_of_ne (miss s) with l|l
      · exact l
      exact False.elim (a (mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr x)))
    intro x
    rcases lt_or_gt_of_ne (miss (insert i s)) with l|l
    · exact l
    exact False.elim (a (mul_neg_of_neg_of_pos (sub_neg.mpr x) (sub_pos.mpr l)))

theorem maxContradiction (p x y z : V → ℝ) (q t c Q e w : ℝ) (L : Finset V)
    (low high : V → ℝ) (a : ℝ) (wp : 0<w)
    (large : ∀ i ∈ L,w≤high i-low i) (l : ∑ i ∈ L,high i<a)
    (u : a<w+∑ i ∈ L,low i)
    (prop : ∀ i,z i<w ↔ a<w)
    (law : (∀ i,0≤p i) ∧ ∑ i,p i=1)
    (row : ∑ i,p i*x i=c) (col : ∑ i,p i*y i=c)
    (disjoint : ∀ i,x i+y i≤z i)
    (center : 2*w≤t) (spare : t≤1/4) (pressure : c=t/2-2*q)
    (proper : Q≤1/50*(1-3*w)^2) (inc : e≤3*t*w-4*w^2)
    (test : q≤2*w^2+Q+e-t*(3*w/2)) : q<1/50 := by
  have f := emptyList a w low high L large wp l u
  subst L
  simp only [sum_empty,add_zero] at u
  exact pathExclusion w q t c Q e wp center spare pressure
    (PATH3 p x y z c w law row col disjoint fun i => (prop i).mpr u) proper inc test

end AuditXXI
