import Mathlib.Topology.Order.IntermediateValue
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

theorem firstTie (g : V → ℝ → ℝ) (b : ℝ) (bp : 0<b)
    (ct : ∀ i,Continuous (g i)) (start : ∀ i,0<g i 0) (stop : ∃ i,g i b<0) :
    ∃ t,0<t ∧ t<b ∧ (∀ s : ℝ,0≤s → s<t → ∀ i,0<g i s) ∧
    (∀ i,0≤g i t) ∧ ∃ i,g i t=0 := by
  let S := Set.Icc 0 b ∩ ⋃ i,{x | g i x=0}
  have comp : IsCompact S := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_eq (ct i) continuous_const)
  have hit (i : V) (s : ℝ) (l : 0≤s) (u : s≤b) (n : g i s≤0) :
      ∃ r ∈ S,r≤s ∧ g i r=0 := by
    obtain ⟨r,hr,e⟩ := intermediate_value_Icc' l (ct i).continuousOn ⟨n,(start i).le⟩
    exact ⟨r,⟨⟨hr.1,hr.2.trans u⟩,Set.mem_iUnion.mpr ⟨i,e⟩⟩,hr.2,e⟩
  obtain ⟨i,neg⟩ := stop
  obtain ⟨r,hr,u,e⟩ := hit i b bp.le le_rfl neg.le
  obtain ⟨t,ht,min⟩ := comp.exists_isLeast ⟨r,hr⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht.2
  change g j t=0 at hj
  have lt : r<b := lt_of_le_of_ne u (by intro a;rw [a] at e;linarith)
  refine ⟨t,lt_of_le_of_ne ht.1.1 (by intro a;rw [←a] at hj;linarith [start j]),
    lt_of_le_of_lt (min hr) lt,?_,?_,j,hj⟩
  · intro s a c k
    by_contra! h
    obtain ⟨x,hx,y,_⟩ := hit k s a (c.le.trans ht.1.2) h
    exact c.not_ge ((min hx).trans y)
  intro k
  by_contra! h
  obtain ⟨x,hx,y,z⟩ := hit k t ht.1.1 ht.1.2 h.le
  rw [le_antisymm y (min hx)] at z
  linarith

theorem directed (x y : ℝ) (hx : 0≤x) (hy : y≤1) (t ε : ℝ)
    (tp : 0<t) (ep : 0<ε) :
    0≤ε*x*(1-y) ∧ -ε*x*y-t*(-ε/t*x)=ε*x*(1-y) := by
  exact ⟨mul_nonneg (mul_nonneg ep.le hx) (sub_nonneg.mpr hy),by field_simp;ring⟩

theorem noIndependentExterior (h a q t x y : ℝ)
    (small : a<h) (price : 0<t) (lower : x<q) (free : y≤x)
    (support : q≤y+t*(h-(2*h-a))) : False := by
  linarith [mul_lt_mul_of_pos_left small price]

omit [Fintype V] in
theorem firstConnected (o : V) (C : Finset (Finset V)) (disj : ∀ a ∈ C,∀ b ∈ C,a≠b → Disjoint a b)
    (meet : ∀ a ∈ C,o ∈ a) (ne : C.Nonempty) : C.card=1 := by
  obtain ⟨a,ha⟩ := ne
  apply card_eq_one.mpr
  refine ⟨a,?_⟩
  ext b
  rw [mem_singleton]
  exact ⟨fun hb => Classical.byContradiction fun e => disjoint_left.mp (disj b hb a ha e) (meet b hb) (meet a ha),
    fun e => e.symm ▸ ha⟩

omit [Fintype V] in
theorem connectedArrival (o : V) (C : Finset (Finset V)) (slack : Finset V → ℝ)
    (disj : ∀ a ∈ C,∀ b ∈ C,a≠b → Disjoint a b)
    (ne : C.Nonempty) (nonneg : ∀ a ∈ C,0≤slack a)
    (tie : ∑ a ∈ C,slack a=0)
    (old : ∀ a ∈ C,o∉a → 0<slack a)
    (singleton : 0<slack {o}) :
    ∃ a,C={a} ∧ o ∈ a ∧ 2≤a.card := by
  have z (a : Finset V) (ha : a ∈ C) : slack a=0 :=
    le_antisymm ((single_le_sum nonneg ha).trans tie.le) (nonneg a ha)
  have meet (a : Finset V) (ha : a ∈ C) : o∈a := by
    by_contra e
    exact (old a ha e).ne (z a ha).symm
  obtain ⟨a,r⟩ := card_eq_one.mp (firstConnected o C disj meet ne)
  have ha : a ∈ C := r.symm ▸ mem_singleton_self a
  have m := meet a ha
  refine ⟨a,r,m,?_⟩
  by_contra! e
  have p := card_pos.mpr (show a.Nonempty from ⟨o,m⟩)
  obtain ⟨j,ej⟩ := card_eq_one.mp (show a.card=1 by omega)
  have b := z a ha
  rw [ej] at m b
  rw [mem_singleton.mp m,b] at singleton
  exact lt_irrefl _ singleton

theorem bothLose (f g : ℝ) (n : ℕ) (d : ℝ) (size : (n:ℝ)=f+g) :
    (f-1)*d-((n:ℝ)-1)*d= -g*d := by rw [size];ring

theorem seamChange (q y t ε : ℝ) (tpos : 0<t) (small : 0<ε) (bound : ε<2*t*|y|)
    (nz : y≠0) (tie : q=0) :
    (q-ε/(2*t)<0 ∧ 0<y-ε/(2*t)) ∨
    (y+ε/(2*t)<0 ∧ 0<q+ε/(2*t)) := by
  have h : ε/(2*t) < |y| := by rw [div_lt_iff₀ (by positivity)];linarith
  have p : 0<ε/(2*t) := by positivity
  rcases lt_or_gt_of_ne nz with e|e
  · rw [abs_of_neg e] at h
    right;constructor <;> linarith
  rw [abs_of_pos e] at h
  left;constructor <;> linarith

end AuditXXI
