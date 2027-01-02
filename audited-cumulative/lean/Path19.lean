import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Return18
noncomputable section
namespace AuditXIX
open Finset Classical CenterXI AuditXIII AuditXVI AuditXVIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem pathEquation (E l h F N p g s v : ℝ) (start : E+l*(h-F)=p*N^2) :
    E+g*s+l*(h+v/2-F)-p*(N+v)^2=g*s+(l/2-2*p*N)*v-p*v^2 := by
  linarith

theorem pathDirection (g s v k p : ℝ) (gp : 0<g) (sp : 0<s)
    (_kp : 0<k) (np : 0≤p) (localRoot : p*v<k) (wall : g*s+k*v-p*v^2=0) :
    v<0 ∧ k≤k-2*p*v := by
  have h : v<0 := by
    by_contra! u
    linarith [mul_nonneg (sub_nonneg.mpr localRoot.le) u,mul_pos gp sp]
  exact ⟨h,by linarith [mul_nonpos_of_nonneg_of_nonpos np h.le]⟩

theorem activePrice (E0 E1 l d t a : ℝ) (pt : 0<t) (pa : 0<a)
    (lower : 0≤E0) (upper : 0≤E1) (line : E1=E0+(a+t)*(d-l))
    (hit : E0+t*(d-l)=0) : E0=0 ∧ E1=0 ∧ d=l := by
  have e : d=l := by
    rcases lt_trichotomy d l with h|h|h
    · linarith [mul_lt_mul_of_pos_left h pa]
    · exact h
    linarith [mul_lt_mul_of_pos_left h pt]
  rw [e] at line hit
  exact ⟨by linarith,by linarith,e⟩

theorem activeZ (E l h F N p v : ℝ) :
    E+l*v+l*(h+v/2-(F+v))-p*(N+v)^2-(E+l*(h-F)-p*N^2)=
    (l/2-2*p*N)*v-p*v^2 := by ring

theorem rootGraph {I : Type} (r : I → ℝ) (cost : I → ℝ → ℝ) (lo hi : ℝ)
    (roots : ∀ i,cost i (r i)=0) (inside : ∀ i,lo≤r i ∧ r i≤hi)
    (strict : ∀ i x y,lo≤x → x<y → y≤hi → cost i x<cost i y)
    (x : ℝ) (hx : lo≤x ∧ x≤hi) :
    ((∀ i,0≤cost i x) ∧ (∃ i,cost i x=0)) ↔ ((∀ i,r i≤x) ∧ ∃ i,r i=x) := by
  have neg (i : I) (lt : x<r i) : cost i x<0 := (strict i _ _ hx.1 lt (inside i).2).trans_eq (roots i)
  have pos (i : I) (lt : r i<x) : 0<cost i x := (roots i).symm.trans_lt (strict i _ _ (inside i).1 lt hx.2)
  constructor
  · rintro ⟨u,i,e⟩
    exact ⟨fun j => le_of_not_gt fun h => (neg j h).not_ge (u j),i,
      le_antisymm (le_of_not_gt fun h => by linarith [neg i h]) (le_of_not_gt fun h => by linarith [pos i h])⟩
  rintro ⟨u,i,e⟩
  refine ⟨fun j => ?_,i,by rw [←e,roots]⟩
  rcases (u j).eq_or_lt with h|h
  · rw [←h,roots]
  exact (pos j h).le

theorem debtBound (t err : ℕ → ℝ) (events : ℕ → ℝ) (a : ℝ)
    (step : ∀ i,t i+a*events i≤t (i+1)+err i) (n : ℕ) :
    t 0+a*(∑ i ∈ range n,events i)≤t n+∑ i ∈ range n,err i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ];linarith [step n]

theorem stableOrder (a b x y e : ℝ) (gap : 2*e<b-a)
    (u : x-a≤e) (v : b-y≤e) : x<y := by linarith

theorem switchRise (x y s : ℝ) (p : 0<s) (fall : s*(x-y)<0) : x<y := by
  by_contra! h
  exact fall.not_ge (mul_nonneg p.le (sub_nonneg.mpr h))

theorem persistence (a b t : ℝ) (p : 0≤t) (sign : 0≤b) (old : 0≤a)
    (hit : a+t*b=0) : a=0 := by linarith [mul_nonneg p sign]

theorem reflectedStep (t j r θ h F : ℝ) (eq : t=h-F) :
    (j-θ)-(h-(F-j+(r+θ)))=r-t := by linarith

omit [Fintype V] in
theorem twoSignatures (a : ℝ) (bit : 1+a=0 ∨ 1+a=1) :
    (∀ i : V, ∀ x y : V → ℝ,x i+a*(x i-y i)=x i) ∨
    (∀ i : V, ∀ x y : V → ℝ,x i+a*(x i-y i)=y i) := by
  rcases bit with h|h
  · right
    have u : a= -1 := by linarith
    intro i x y;rw [u];ring
  left
  have u : a=0 := by linarith
  intro i x y;rw [u];ring

theorem knotExclusion (p : ℝ) (hp : p=1/50) : 1-16*p≠0 ∧ -4*p≠0 := by
  rw [hp];norm_num

theorem alongTransfer (l g N s p k d : ℝ) (kp : 0<k)
    (hp : 0≤p) (np : 0≤N) (wall : k=l/2-2*p*N)
    (gp : 0<g) (dp : 0≤d) (root : s= -g/k) :
    -d+g+l*s<0 := by
  rw [root]
  have e : k*g=(l/2-2*p*N)*g := by rw [wall]
  field_simp
  linarith [mul_pos gp kp,mul_nonneg dp kp.le,mul_nonneg (mul_nonneg hp np) gp.le]

theorem finiteExceptions {I : Type} [Fintype I] (event : ℕ → I → Prop)
    (finite : ∀ i,∃ n,∀ m,n≤m → ¬event m i) :
    ∃ n,∀ m,n≤m → ∀ i,¬event m i := by
  choose n h using finite
  refine ⟨∑ i,n i,fun m hm i => h i m ?_⟩
  exact le_trans (single_le_sum (f:=n) (fun j _ => Nat.zero_le _) (mem_univ i)) hm

theorem noInfiniteRise (t err count : ℕ → ℝ) (a M : ℝ) (ap : 0<a)
    (step : ∀ i,t i+a*count i≤t (i+1)+err i)
    (bound : ∀ n,t n+∑ i ∈ range n,err i≤M) :
    ¬∀ L : ℝ,∃ n,L<∑ i ∈ range n,count i := by
  intro h
  obtain ⟨n,e⟩ := h ((M-t 0)/a)
  have g := (div_lt_iff₀ ap).mp e
  linarith [debtBound t err count a step n,bound n]

theorem regain (sees : ℕ → Prop) (n m : ℕ) (nm : n<m) (miss : ¬sees n) (hit : sees m) :
    ∃ j,n≤j ∧ j<m ∧ ¬sees j ∧ sees (j+1) := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : sees m
    · have a : n<m := by
        by_contra! u
        have e : n=m := by omega
        exact miss (e.symm ▸ h)
      obtain ⟨j,u,v,w,x⟩ := ih a h
      exact ⟨j,u,by omega,w,x⟩
    exact ⟨m,by omega,by omega,h,hit⟩

theorem projectionTrap (K : Set ℝ) (closed : ∀ a ∈ K,∀ b ∈ K,a+b∈K)
    (w c : ℝ) (free : w∉K) (rational : c∈K) :
    w-c∉K ∧ w-(w-c)∈K := by
  refine ⟨fun h => free ?_,by rwa [sub_sub_cancel]⟩
  simpa using closed _ h _ rational

theorem projectionRepair (K : Set ℝ) (closed : ∀ a ∈ K,∀ b ∈ K,a-b∈K)
    (w s : ℝ) (old : w∈K) (fresh : s∉K) : w-s∉K := by
  intro h
  exact fresh (by simpa using closed _ old _ h)

theorem fullSignature (A : V → V → ℝ) (W X : V → ℝ) (z : V)
    (pos : ∀ i,0≤A z i) (box : box18 W X)
    (e : T A X z=T A W z) : ∀ i,0<A z i → X i=W i := by
  intro i h
  by_contra ne
  have lt := sum_lt_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (box j).2 (pos j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (box i).2 ne) h⟩
  exact lt.ne e

theorem P3excluded (a b r : ℝ) (z : a=0) (miss : 0<b)
    (divides : b=r*a) : False := by rw [z] at divides;linarith

theorem P3switch (m n u v : ℝ) (diff : m-n=u-v) (mn : m<n) : u<v := by linarith

theorem partnerConflict (R b q : ℝ) (lost : 1-b=R)
    (gained : q-1= -R) (sees : b=1) (miss : q=0) : False := by linarith

theorem quotaDerivative (t l k g : ℝ) (kp : 0<k)
    (wall : g+2*k*t=0) (z : l=2*t) :
    t= -g/(2*k) ∧ l= -g/k := by
  rw [z]
  constructor <;> field_simp <;> linarith

theorem continuation {I : Type} [Fintype I] [Nonempty I]
    (cost : I → ℝ → ℝ) (lo hi : ℝ) (ord : lo≤hi)
    (cont : ∀ i,ContinuousOn (cost i) (Set.Icc lo hi))
    (left : ∀ i,cost i lo<0) (right : ∀ i,0<cost i hi)
    (strict : ∀ i x y,lo≤x → x<y → y≤hi → cost i x<cost i y) :
    ∃! x,x∈Set.Icc lo hi ∧ (∀ i,0≤cost i x) ∧ ∃ i,cost i x=0 := by
  have hit (i : I) : ∃ t,t∈Set.Icc lo hi ∧ cost i t=0 :=
    intermediate_value_Icc ord (cont i) ⟨(left i).le,(right i).le⟩
  choose r h e using hit
  obtain ⟨i,_,m⟩ := exists_max_image univ r univ_nonempty
  have graph := rootGraph r cost lo hi e h strict
  refine ⟨r i,⟨h i,(graph _ (h i)).mpr ⟨fun j => m j (mem_univ _),i,rfl⟩⟩,?_⟩
  rintro x ⟨hx,u⟩
  obtain ⟨v,j,eq⟩ := (graph x hx).mp u
  exact le_antisymm (eq ▸ m j (mem_univ _)) (v i)

theorem monotoneExcess (q k p hi : ℝ) (np : 0≤p) (room : 2*p*hi<k)
    (x y : ℝ) (u : x<y) (v : y≤hi) :
    q+k*x-p*x^2<q+k*y-p*y^2 := by
  have h : p*(x+y)<k := by linarith [mul_le_mul_of_nonneg_left (show x+y≤2*hi by linarith) np]
  linarith [mul_pos (sub_pos.mpr u) (sub_pos.mpr h)]

theorem shiftBound (x t a θ : ℝ) (_tx : 0<t) (aa : 0≤a) (xp : 0<x)
    (p : x<θ) : 0<a+x ∧ 0<θ-x ∧ a+x+(θ-x)=a+θ ∧ t≤t+a+x := by
  exact ⟨by linarith,by linarith,by ring,by linarith⟩

end AuditXIX
