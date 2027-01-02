import Alternative
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXX
open Finset Classical Filter Topology
set_option maxHeartbeats 2000000
variable {V E : Type} [Fintype V] [Fintype E]

theorem firstContact (s r : V → ℝ) (start : ∀ i,0≤s i)
    (gap : ∀ i,0<r i → 0<s i) (fail : ∃ i,s i<r i) :
    ∃ t : ℝ,0<t ∧ t<1 ∧ (∀ i,t*r i≤s i) ∧ ∃ i,0<r i ∧ t*r i=s i := by
  obtain ⟨j,h⟩ := fail
  have p := (start j).trans_lt h
  let F := univ.filter fun i => 0<r i
  have m : j∈F := mem_filter.mpr ⟨mem_univ _,p⟩
  obtain ⟨i,u,v⟩ := exists_min_image F (fun k => s k/r k) ⟨j,m⟩
  have a := (mem_filter.mp u).2
  have pos := div_pos (gap i a) a
  refine ⟨s i/r i,pos,(v j m).trans_lt ((div_lt_one p).mpr h),fun k => ?_,
    i,a,div_mul_cancel₀ _ a.ne'⟩
  rcases le_or_gt (r k) 0 with b|b
  · exact (mul_nonpos_of_nonneg_of_nonpos pos.le b).trans (start k)
  exact (le_div_iff₀ b).mp (v k (mem_filter.mpr ⟨mem_univ _,b⟩))

theorem M8 (s r : V → ℝ) (window : V → Prop) (start : ∀ i,0≤s i)
    (gap : ∀ i,0<r i → 0<s i)
    (component : ∀ t : ℝ,0<t → t<1 → (∀ i,t*r i≤s i) →
      (∃ i,0<r i ∧ t*r i=s i) → ∃ i,window i ∧ 0<r i ∧ t*r i=s i)
    (pass : ∀ i,window i → r i≤s i) : ∀ i,r i≤s i := by
  by_contra! bad
  obtain ⟨t,h,u,g,e⟩ := firstContact s r start gap bad
  obtain ⟨i,w,p,a⟩ := component t h u g e
  linarith [mul_lt_mul_of_pos_right u p,pass i w]

theorem capDual (u r : V → ℝ) (n : ∀ i,0≤u i) (bit : ∀ i,r i=0 ∨ 1≤r i)
    (bound : 1≤∑ i,u i*r i) : 1≤∑ i,min (u i) 1*r i := by
  by_cases h : ∃ i,1≤u i ∧ 1≤r i
  · obtain ⟨i,a,b⟩ := h
    have d (j : V) : 0≤min (u j) 1*r j :=
      mul_nonneg (le_min (n j) zero_le_one) (by rcases bit j with l|l <;> linarith)
    have g := single_le_sum (f:=fun j => min (u j) 1*r j) (fun j _ => d j) (mem_univ i)
    rw [min_eq_right a,one_mul] at g
    exact b.trans g
  refine bound.trans (sum_le_sum fun i _ => ?_)
  rcases bit i with e|e
  · simp [e]
  rw [min_eq_left (le_of_not_ge fun a => h ⟨i,a,e⟩)]

theorem exactDual [Nonempty E] (R : E → V → ℝ) (w : V → ℝ) (C : ℝ)
    (nw : ∀ i,0≤w i) (bit : ∀ e i,R e i=0 ∨ 1≤R e i)
    (bound : ∀ z : E → ℝ,(∀ e,0≤z e) → (∀ i,(∑ e,z e*R e i)≤w i) → (∑ e,z e)≤C) :
    ∃ u : V → ℝ,(∀ i,0≤u i) ∧ (∀ e,1≤∑ i,u i*R e i) ∧ (∑ i,u i*w i)≤C := by
  let S := Set.Icc (0:V → ℝ) 1 ∩ {u : V → ℝ | ∀ e,1≤∑ i,u i*R e i}
  have cp : IsCompact S := isCompact_Icc.inter_right
    (by rw [Set.ofPred_forall];exact isClosed_iInter fun e => isClosed_le continuous_const (by fun_prop))
  have approx (t : ℝ) (h : C<t) : ∃ u ∈ S,(∑ i,u i*w i)<t := by
    have nr (e : E) (i : V) : 0≤R e i := by rcases bit e i with a|a <;> linarith
    obtain ⟨u,n,a,b⟩ := Slots.alternative R w (fun _ => 1) t nw nr (by
      rintro ⟨z,hz,hc,ht⟩
      simp only [mul_one] at ht
      exact h.not_ge (ht.trans (bound z hz hc)))
    refine ⟨fun i => min (u i) 1,⟨⟨fun i => le_min (n i) zero_le_one,
      fun i => min_le_right _ _⟩,fun e => capDual u (R e) n (bit e) (a e)⟩,?_⟩
    exact lt_of_le_of_lt (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (nw i)) b
  obtain ⟨v,hv,_⟩ := approx (C+1) (by linarith)
  obtain ⟨u,hu,l⟩ := cp.exists_isMinOn ⟨v,hv⟩
    (show Continuous (fun z : V → ℝ => ∑ i,z i*w i) by fun_prop).continuousOn
  refine ⟨u,hu.1.1,hu.2,?_⟩
  by_contra! h
  obtain ⟨y,hy,k⟩ := approx _ h
  exact k.not_ge (l hy)

theorem M9 [Nonempty E] (R : E → V → ℝ) (s : V → ℝ) (m : E → ℝ) (C : ℝ)
    (ns : ∀ i,0≤s i) (nm : ∀ e,0≤m e) (bit : ∀ e i,R e i=0 ∨ 1≤R e i)
    (bound : ∀ z : E → ℝ,(∀ e,0≤z e) → (∀ e,z e≤m e) →
       (∀ i,(∑ e,z e*R e i)≤s i) → (∑ e,z e)≤C) :
    ∃ u : V → ℝ,(∀ i,0≤u i) ∧
     (∑ i,u i*s i)+(∑ e,m e*max (1-∑ i,u i*R e i) 0)≤C := by
  let A := fun e => Sum.elim (R e) (fun j => if e=j then (1:ℝ) else 0)
  let w := Sum.elim s m
  obtain ⟨u,n,g,h⟩ := exactDual A w C (by
    rintro (i|e);exact ns i;exact nm e) (by
    intro e
    rintro (i|j)
    · exact bit e i
    by_cases h : e=j <;> simp [A,h]) (by
    intro z hz hh
    exact bound z hz (fun e => by simpa [A,w] using hh (.inr e)) (fun i => hh (.inl i)))
  rw [Fintype.sum_sum_type] at h
  refine ⟨fun i => u (.inl i),fun i => n _,le_trans (add_le_add le_rfl (sum_le_sum ?_)) h⟩
  intro e _
  have t := g e
  rw [Fintype.sum_sum_type] at t
  simp [A] at t
  change _≤u (.inr e)*m e
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith) (n _)) (nm e)

theorem M2 (h U X w : ℝ) (hi : h<U) (lo : U-w<h)
    (nb : X≠h) (na : X-w≠h)
    (first : ¬ (X<h ∧ h<U)) (next : ¬ (U-w<h ∧ h<X-w)) :
    0<X-h ∧ X-h<w := by
  have a := lt_of_le_of_ne (le_of_not_gt fun e => first ⟨e,hi⟩) (Ne.symm nb)
  have b := lt_of_le_of_ne (le_of_not_gt fun e => next ⟨lo,e⟩) na
  constructor <;> linarith

theorem M5 (x y cross same : ℝ) (hx : 0≤x) (hy : 0≤y)
    (joint : x+y+same-cross=0) : same≤cross := by linarith

theorem edgeWindow (S m J : ℝ) (test : J≤m-S) : S≤m-J := by linarith

end AuditXX
