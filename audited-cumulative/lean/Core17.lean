import Wall16
import Reserve16
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

omit [Fintype V] in
theorem commonDonor (H D : Finset V) (w : V → ℝ) (nw : ∀ i,0≤w i)
    (h a l : ℝ) (a0 : a<l) (hm : ∑ i ∈ H,w i=h-a)
    (dm : ∑ i ∈ D,w i<h-l) : ∃ i∈H,i∉D := by
  by_contra! c
  have e := sum_le_sum_of_subset_of_nonneg (f:=w) (show H ⊆ D from fun i hi => c i hi)
    (fun i _ _ => nw i)
  linarith

theorem sameTime (a b m n : ℝ) (mp : 0<m) (np : 0<n)
    (left : 0≤m*(a-b)) (right : 0≤n*(b-a)) : a=b := by
  linarith [nonneg_of_mul_nonneg_right left mp,nonneg_of_mul_nonneg_right right np]

theorem mixedEntries (x y : ℝ) (xb : x=0 ∨ x=1) (yb : y=0 ∨ y=1)
    (coeff : 1-x=x-y) : x=1 ∧ y=1 := by
  rcases xb with h|h <;> rcases yb with k|k <;> constructor <;> linarith

theorem firstZero (a b c t : ℝ) (pos : 0<a) (conc : c≤0) (time : 0<t)
    (tie : a+b*t+c*t^2=0) : b+2*c*t<0 := by
  apply lt_of_mul_lt_mul_right _ time.le
  linarith [mul_nonpos_of_nonpos_of_nonneg conc (sq_nonneg t)]

theorem coreK2 (b x y u v h l a t : ℝ) (lx : u=l-x) (ly : v=l-y)
    (bb : b=h+a+t-2*l) (edge : 2*l<x+y+b) (small : a+t<min u v) :
    u+v<b ∧ 2*l+max u v<h := by
  rw [max_def]
  obtain ⟨ha,hb⟩ := lt_min_iff.mp small
  split <;> constructor <;> linarith

theorem coreK5 (s : ∀ i j,A i j=A j i) (C X Y U D J : V → ℝ) (l t : ℝ)
    (core : Q A C=l*(l-t)-(mass X*mass Y-B A X Y))
    (size : mass C=2*l-t) (ui : Q A U=0) (di : Q A D=0)
    (u : B A U C=(l-mass Y-t)*mass U+B A U Y)
    (d : B A D C=(l-mass X)*mass D+B A X D)
    (j : B A J C=B A J (X+Y)) :
    l*mass (C-(U+D)+J)-Q A (C-(U+D)+J)-l^2=
      mass X*mass Y-B A X Y+(l*mass J-B A J (X+Y)-Q A J)+B A (U+D) J-
      (mass U*mass Y-B A U Y)-(mass X*mass D-B A X D)-B A U D-t*mass U := by
  rw [massAdd16,massSub16,massAdd16,size,qadd s,diffQ s,qadd s,core,ui,di,
      symmetry s (C-(U+D)) J,bsub16,j,symmetry s J (U+D),badd,symmetry s C U,
      symmetry s C D,u,d]
  ring

theorem neighborK9 (l u v x y a b k : ℝ) (i : u=l-x) (z : v=l-y) :
    l*(u+v+a+b+k)-(u*v+v*a+u*b)-l^2=l*k+y*a+x*b-x*y := by
  rw [i,z];ring

theorem replacementK10 (a u v t n : ℝ) (low : 0≤a+n) (high : a+n+t≤min u v) :
    -a≤n ∧ n≤min u v-a-t := by constructor <;> linarith

theorem returnQuota (t n q d h w : ℝ) (start : d+t=h) :
    (∃ z : ℝ,0≤z ∧ z≤w ∧ d+n-q+z=h) ↔ 0≤t-n+q ∧ t-n+q≤w := by
  constructor
  · rintro ⟨z,e,f,k⟩;constructor <;> linarith
  intro e
  exact ⟨_,e.1,e.2,by linarith⟩

theorem lowerJ1 (p t x a b : ℝ) (xp : 0<x) (xt : x<t)
    (lo : p≤a) (hi : p≤a+b*t-t^2) :
    p+x*(t-x)≤a+b*x-x^2 ∧ (p<a → p+x*(t-x)<a+b*x-x^2) := by
  have tp := xp.trans xt
  constructor
  · apply le_of_mul_le_mul_left _ tp
    linarith [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr xt.le),
      mul_le_mul_of_nonneg_left hi xp.le]
  intro lt
  apply lt_of_mul_lt_mul_left _ tp.le
  linarith [mul_lt_mul_of_pos_left lt (sub_pos.mpr xt),mul_le_mul_of_nonneg_left hi xp.le]

theorem upperJ1 (p t x a : ℝ) (ap : 0≤a) :
    min (p+x*(a+t-x)) (p+(a+x)*(t-x))=p+x*(t-x)+a*min x (t-x) := by
  rcases le_total x (t-x) with e|e
  · rw [min_eq_left e,min_eq_left (by linarith [mul_le_mul_of_nonneg_left e ap])];ring
  rw [min_eq_right e,min_eq_right (by linarith [mul_le_mul_of_nonneg_left e ap])];ring

theorem rowK3 (X Y C : V → ℝ) (n : ∀ i,0≤X i)
    (row : ∀ i,0<X i → T A C i≤mass Y-T A Y i) :
    B A X C≤mass X*mass Y-B A X Y := by
  unfold B
  rw [show mass X=∑ i,X i from rfl,sum_mul,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_sub]
  rcases (n i).eq_or_lt with e|e
  · simp [←e]
  exact mul_le_mul_of_nonneg_left (row i e) e.le

theorem incidenceK4 (s : ∀ i j,A i j=A j i) (X Y C : V → ℝ)
    (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (rowX : ∀ i,0<X i → T A C i≤mass Y-T A Y i)
    (rowY : ∀ i,0<Y i → T A C i≤mass X-T A X i) :
    B A C (X+Y)≤2*(mass X*mass Y-B A X Y) := by
  have a := rowK3 X Y C nx rowX
  have b := rowK3 Y X C ny rowY
  rw [symmetry s Y X] at b
  rw [badd,symmetry s C X,symmetry s C Y]
  linarith

theorem rewardK4 (s : ∀ i j,A i j=A j i) (R C X Y : V → ℝ) (l t p h : ℝ)
    (size : mass R=2*l-t) (core : Q A R=l*(l-t)-(mass X*mass Y-B A X Y))
    (rows : B A C R=B A C (X+Y))
    (contact : Q A (R+C)+l*(h-mass (R+C))=p) :
    l*(h-l)-p=(mass X*mass Y-B A X Y)+(l*mass C-B A C (X+Y)-Q A C) := by
  rw [qadd s,massAdd16,symmetry s R C,core,size,rows] at contact
  linarith

theorem strictNeighborK6 (l x y a b j c d k : ℝ)
    (keepX : l*j-c<k) (keepY : l*j-d<k)
    (dx : c≤j*(x-a)) (dy : d≤j*(y-b)) :
    j*max (l-x+a) (l-y+b)<k := by
  rw [max_def];split <;> linarith

theorem swapInterval (a b c x y z : ℝ) (conc : c≤0) (lo : x≤y) (hi : y≤z) :
    min (a+b*x+c*x^2) (a+b*z+c*z^2)≤a+b*y+c*y^2 := by
  by_cases e : x=z
  · have k : x=y := by linarith
    rw [←k];exact min_le_left _ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) e))
  have p := mul_le_mul_of_nonneg_left (min_le_left (a+b*x+c*x^2) (a+b*z+c*z^2))
    (sub_nonneg.mpr hi)
  have q := mul_le_mul_of_nonneg_left (min_le_right (a+b*x+c*x^2) (a+b*z+c*z^2))
    (sub_nonneg.mpr lo)
  linarith only [p,q,mul_nonpos_of_nonpos_of_nonneg conc
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)) (sub_nonneg.mpr (lo.trans hi)))]

omit [Fintype V] in
theorem partnerSingleton (adj : V → V → Prop) (sym : ∀ i j,adj i j → adj j i)
    (tri : ∀ i j k,adj i j → adj i k → adj j k → False)
    (sat : ∀ i j,i≠j → ¬adj i j → ∃ k,adj i k ∧ adj j k)
    (twins : ∀ i j,(∀ k,adj i k ↔ adj j k) → i=j)
    (i j : V) (miss : ¬adj i j) (sub : ∀ k,adj i k → adj j k) : i=j := by
  apply twins i j
  intro k
  refine ⟨sub k,fun h => ?_⟩
  by_contra e
  have ne : i≠k := by
    intro a
    subst k
    exact miss (sym j i h)
  obtain ⟨v,hv,kv⟩ := sat i k ne e
  exact tri j k v h (sub v hv) kv

end AuditXVII
