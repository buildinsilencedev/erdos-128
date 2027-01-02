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

def disagree (x y : ℝ) := x*(1-y)+y*(1-x)

theorem edgeZero (x y : ℝ) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1) :
    0≤disagree x y ∧ (disagree x y=0 ↔ (x=0 ∧ y=0) ∨ (x=1 ∧ y=1)) := by
  have u := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
  have v := mul_nonneg hy.1 (sub_nonneg.mpr hx.2)
  unfold disagree
  refine ⟨add_nonneg u v,?_⟩
  constructor
  · intro e
    have a : x*(1-y)=0 := by linarith
    have b : y*(1-x)=0 := by linarith
    rcases mul_eq_zero.mp a with h|h <;> rcases mul_eq_zero.mp b with g|g
    · exact Or.inl ⟨h,g⟩
    · linarith
    · linarith
    exact Or.inr ⟨by linarith,by linarith⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

omit [Fintype V] [Fintype E] in
theorem edgeSync (a b : E → V) (conn : ∀ S : V → Prop,
    (∀ e,S (a e) ↔ S (b e)) → ∀ i j,S i → S j)
    (f : V → ℝ) (eq : ∀ e,f (a e)=f (b e)) : ∀ i j,f i=f j := by
  intro i j
  exact conn (fun k => f i=f k) (fun e => by rw [eq e]) i j rfl

omit [Fintype V] in
theorem penalty [Nonempty E] {U : Type} [Fintype U] (a b : E → V)
    (conn : ∀ S : V → Prop,(∀ e,S (a e) ↔ S (b e)) → ∀ i j,S i → S j)
    (f : V → ℝ) (g : U → ℝ) (hf : ∀ i,0≤f i ∧ f i≤1) (hg : ∀ i,0≤g i) :
    let R := (∑ i,g i)+∑ e,disagree (f (a e)) (f (b e))
    0≤R ∧ (R=0 ↔ (∀ i,g i=0) ∧ ((∀ i,f i=0) ∨ (∀ i,f i=1))) := by
  have n (e : E) := (edgeZero _ _ (hf (a e)) (hf (b e))).1
  have p := sum_nonneg (s:=univ) fun i _ => hg i
  have q := sum_nonneg (s:=univ) fun e _ => n e
  dsimp only
  refine ⟨add_nonneg p q,?_⟩
  constructor
  · intro z
    have h (e : E) : disagree (f (a e)) (f (b e))=0 := by
      have l := single_le_sum (f:=fun j => disagree (f (a j)) (f (b j))) (fun j _ => n j) (mem_univ e)
      linarith [n e]
    have d (e : E) := (edgeZero _ _ (hf (a e)) (hf (b e))).2.mp (h e)
    have same := edgeSync a b conn f (fun e => by rcases d e with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r])
    refine ⟨fun i => ?_,?_⟩
    · linarith [hg i,single_le_sum (f:=g) (fun j _ => hg j) (mem_univ i)]
    let e := Classical.arbitrary E
    rcases d e with h0|h1
    · exact Or.inl fun i => (same i (a e)).trans h0.1
    exact Or.inr fun i => (same i (a e)).trans h1.1
  rintro ⟨u,v|v⟩ <;> simp [disagree,u,v]

def priced (a b : E → V) (w : V → ℝ) (K : E → ℝ) (t : ℝ) (x : V → ℝ) :=
  (∑ e,K e*w (a e)*w (b e)*x (a e)*x (b e))+t*((∑ i,w i)/2-∑ i,w i*x i)

theorem M1 (a b : E → V) (w v r x : V → ℝ) (K L s : E → ℝ) (t ε c : ℝ)
    (ht : 0<t) (hv : ∀ i,0<v i) (shift : ∀ i,v i=w i-ε*r i/t)
    (rates : ∀ e,L e=(K e*w (a e)*w (b e)+ε*s e)/(v (a e)*v (b e))) :
    priced a b v L t x=priced a b w K t x+
      ε*(c+(∑ i,r i*x i)+∑ e,s e*x (a e)*x (b e))+
      t*((∑ i,v i)/2-(∑ i,w i)/2)-ε*c := by
  have h (e : E) : L e*v (a e)*v (b e)*x (a e)*x (b e)=
      K e*w (a e)*w (b e)*x (a e)*x (b e)+ε*(s e*x (a e)*x (b e)) := by
    have u := hv (a e)
    have y := hv (b e)
    rw [rates];field_simp
  have z (i : V) : v i*x i=w i*x i-ε/t*(r i*x i) := by rw [shift];ring
  unfold priced
  simp only [h,z,sum_add_distrib,sum_sub_distrib,←mul_sum]
  field_simp
  ring

theorem headroom (x y k a b c : ℝ) (hx : 0<x) (hy : 0<y) (hk : 0<k) (hu : k<1) :
    ∀ᶠ ε : ℝ in 𝓝 0,0<x+ε*a ∧ 0<y+ε*b ∧
       0<(k*x*y+ε*c)/((x+ε*a)*(y+ε*b)) ∧ (k*x*y+ε*c)/((x+ε*a)*(y+ε*b))<1 := by
  have u : Continuous (fun e : ℝ => x+e*a) := by fun_prop
  have v : Continuous (fun e : ℝ => y+e*b) := by fun_prop
  have w : Continuous (fun e : ℝ => k*x*y+e*c) := by fun_prop
  have g : Continuous (fun e : ℝ => (x+e*a)*(y+e*b)-(k*x*y+e*c)) := by fun_prop
  have h : 0<x*y-k*x*y := by linarith [mul_lt_mul_of_pos_right hu (mul_pos hx hy)]
  filter_upwards [u.continuousAt.eventually (lt_mem_nhds (by simpa using hx : 0<x+(0:ℝ)*a)),
    v.continuousAt.eventually (lt_mem_nhds (by simpa using hy : 0<y+(0:ℝ)*b)),
    w.continuousAt.eventually (lt_mem_nhds (by simp;positivity : 0<k*x*y+(0:ℝ)*c)),
    g.continuousAt.eventually (lt_mem_nhds (by simpa using h : 0<(x+0*a)*(y+0*b)-(k*x*y+0*c)))] with e l r n d
  exact ⟨l,r,div_pos n (mul_pos l r),(div_lt_one (mul_pos l r)).mpr (sub_pos.mp d)⟩

theorem strictQuotaOpen {X : Type} [TopologicalSpace X] (S : Set X) (hs : IsCompact S)
    (massGap costGap : ℝ × X → ℝ) (cm : Continuous massGap) (cc : Continuous costGap)
    (strict : ∀ x ∈ S,massGap (0,x)=0 → 0<costGap (0,x)) :
    ∀ᶠ t : ℝ in 𝓝 0,∀ x ∈ S,massGap (t,x)=0 → 0<costGap (t,x) := by
  let U := {z | massGap z≠0} ∪ {z | 0<costGap z}
  have o : IsOpen U := (isClosed_eq cm continuous_const).isOpen_compl.union (isOpen_lt continuous_const cc)
  have sub : ({0} : Set ℝ) ×ˢ S ⊆ U := by
    rintro ⟨t,x⟩ ⟨h,hx⟩
    change t=0 at h
    subst t
    by_cases a : massGap (0,x)=0
    · exact Or.inr (strict x hx a)
    exact Or.inl a
  obtain ⟨u,v,ou,_,a,b,d⟩ := generalized_tube_lemma isCompact_singleton hs o sub
  filter_upwards [ou.mem_nhds (a (Set.mem_singleton 0))] with t ht
  intro x hx eq
  exact (show massGap (t,x)≠0 ∨ 0<costGap (t,x) from d ⟨ht,b hx⟩).resolve_left (not_not.mpr eq)

theorem expose {X : Type} (P R : X → ℝ) (L U : X) (q ε c : ℝ)
    (ep : 0<ε) (support : ∀ x,q≤P x) (l : P L=q) (u : P U=q)
    (pos : ∀ x,0≤R x) (zeros : ∀ x,R x=0 ↔ x=L ∨ x=U) :
    ∀ x,q+c≤P x+ε*R x+c ∧ (P x+ε*R x+c=q+c ↔ x=L ∨ x=U) := by
  intro x
  have v := mul_nonneg ep.le (pos x)
  refine ⟨by linarith [support x],?_⟩
  constructor
  · intro h
    exact (zeros x).mp ((mul_eq_zero.mp (show ε*R x=0 by linarith [support x])).resolve_left ep.ne')
  intro h
  rw [(zeros x).mpr h]
  rcases h with rfl|rfl <;> linarith

theorem discount (p L B : ℝ) (pp : 0<p) (bp : p<B) (gap : L<B) :
    ∃ k : ℝ,0<k ∧ k≤1 ∧ k*L<p ∧ p<k*B := by
  let m := max p L
  have a : 0<m := pp.trans_le (le_max_left _ _)
  have b : m<B := max_lt bp gap
  have bp0 := pp.trans bp
  refine ⟨2*p/(B+m),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)];linarith [show p≤m from le_max_left _ _]
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left b pp,mul_le_mul_of_nonneg_left (show L≤m from le_max_right _ _) pp.le]
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_left b pp]

theorem crossing (x y h : ℝ) (a : x<h) (b : h<y) :
    ∃ t : ℝ,0<t ∧ t<1 ∧ (1-t)*x+t*y=h := by
  have d : 0<y-x := by linarith
  refine ⟨(h-x)/(y-x),div_pos (by linarith) d,(div_lt_one d).mpr (by linarith),?_⟩
  field_simp; ring

theorem cheapScale {X : Type} [TopologicalSpace X] (S : Set X) (hs : IsCompact S)
    (m Q : X → ℝ) (h p l t : ℝ) (hp : 0<p) (left right : X)
    (ql : m left<h) (qr : h<m right)
    (line : ∀ x ∈ S,l≤Q x+t*(h-m x))
    (only : ∀ x ∈ S,Q x+t*(h-m x)=l ↔ x=left ∨ x=right)
    (hl : left ∈ S) (hr : right ∈ S)
    (cont : Continuous Q) (cm : Continuous m)
    (strict : ∀ x ∈ S,m x=h → p<Q x) :
    ∃ k a : ℝ,0<k ∧ k≤1 ∧ 0<a ∧ a<1 ∧ (1-a)*m left+a*m right=h ∧
      (1-a)*(k*Q left)+a*(k*Q right)<p ∧ ∀ x ∈ S,m x=h → p<k*Q x := by
  obtain ⟨a,u,v,mix⟩ := crossing _ _ _ ql qr
  have hit : (1-a)*Q left+a*Q right=l := by
    have x := (only left hl).mpr (Or.inl rfl)
    have y := (only right hr).mpr (Or.inr rfl)
    linarith [show (1-a)*(Q left+t*(h-m left))=(1-a)*l by rw [x],
      show a*(Q right+t*(h-m right))=a*l by rw [y],
      show t*((1-a)*m left+a*m right)=t*h by rw [mix]]
  by_cases h0 : (S ∩ {x | m x=h}).Nonempty
  · obtain ⟨x,⟨hx,ex⟩,le⟩ := (hs.inter_right (isClosed_eq cm continuous_const)).exists_isMinOn h0 cont.continuousOn
    change m x=h at ex
    have gap : l<Q x := by
      have n := line x hx
      rw [ex] at n
      by_contra! w
      rcases (only x hx).mp (by rw [ex];linarith) with rfl|rfl <;> linarith
    obtain ⟨k,hk,ku,low,up⟩ := discount p l (Q x) hp (strict x hx ex) gap
    refine ⟨k,a,hk,ku,u,v,mix,?_,fun y hy ey => up.trans_le (mul_le_mul_of_nonneg_left (le ⟨hy,ey⟩) hk.le)⟩
    rw [←hit] at low
    linarith
  obtain ⟨k,hk,ku,low,_⟩ := discount p l (max p l+1) hp
    (by linarith [le_max_left p l]) (by linarith [le_max_right p l])
  refine ⟨k,a,hk,ku,u,v,mix,?_,fun y hy ey => False.elim (h0 ⟨y,hy,ey⟩)⟩
  rw [←hit] at low
  linarith

theorem componentCrossing (mass cost : Finset E → ℝ) (inc : E → ℝ) (h : ℝ)
    (additive : ∀ s,cost s=cost ∅+∑ i ∈ s,inc i)
    (minimal : ∀ s,cost ∅≤cost s) (tie : cost univ=cost ∅)
    (left : mass ∅<h) (right : h<mass univ)
    (miss : ∀ s,cost s=cost ∅ → mass s≠h) :
    ∃ s i,i∉s ∧ cost s=cost ∅ ∧ cost (insert i s)=cost ∅ ∧ mass s<h ∧ h<mass (insert i s) := by
  have nonneg (i : E) : 0 ≤ inc i := by
    have t := minimal {i}
    rw [additive {i},sum_singleton] at t
    linarith
  have same (s : Finset E) : cost s=cost ∅ := by
    have t := sum_le_sum_of_subset_of_nonneg (subset_univ s) (f:=inc) (fun i _ _ => nonneg i)
    linarith [minimal s,additive s,additive univ]
  suffices ∀ u : Finset E,h<mass u → ∃ s i,i∉s ∧ cost s=cost ∅ ∧ cost (insert i s)=cost ∅ ∧ mass s<h ∧ h<mass (insert i s) from this univ right
  intro u
  induction u using Finset.induction_on with
  | empty => intro t;linarith
  | @insert i s n ih =>
    intro t
    rcases lt_or_gt_of_ne (miss s (same s)) with a|a
    · exact ⟨s,i,n,same _,same _,a,t⟩
    exact ih a

theorem signedCut (c x y z cross same : ℝ) (lx : c≤x) (ly : c≤y)
    (tie : z=c) (expand : x+y-c-z=cross-same) (_nn : 0≤same)
    (sep : 0<cross+same) : 0<cross := by linarith

end AuditXX
