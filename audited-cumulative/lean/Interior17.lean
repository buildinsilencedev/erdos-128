import Wall16
import Reserve16
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem gapG2 (g l u v c : ℝ) (gp : 0<g) (up : 0<u) (vp : 0<v)
    (small : l<1/50+g/2)
    (scale : (1/50+g)*(1+2*v)^2≤l+c*v)
    (fill : 1/50+g≤l-c*u+u/2) :
    0<c ∧ c<1/2 ∧ g<u ∧ g<v ∧ g<c/2-2*l := by
  have h : 4*(1/50+g)*v+(1/50+g-l)<c*v := by
    linarith [mul_pos (show 0<1/50+g by linarith) (sq_pos_of_pos vp)]
  have cp : 4*(1/50+g)<c := by
    apply lt_of_mul_lt_mul_right _ vp.le
    linarith
  have cu : c<1/2 := by
    apply lt_of_mul_lt_mul_right _ up.le
    linarith
  have pos : 0<c := by linarith
  refine ⟨pos,cu,?_,?_,?_⟩
  · linarith [mul_pos pos up]
  · linarith [mul_lt_mul_of_pos_right cu vp,mul_pos pos vp,mul_pos gp vp]
  linarith

theorem smallProbability (u v a b : ℝ) (up : 0<u) (uv : u≤v)
    (ap : 0≤a) (au : a<u) (bmin : -a≤b) :
    (u-a)/(u-a+(v+b))≤u/(u+v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left uv ap,mul_le_mul_of_nonneg_left bmin up.le]

theorem pureDirection (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x : V → ℝ) (hx : ∀ i,0≤x i) (mx : 0<mass x) (cap : mass x≤1)
    (cost : 3/200<Q A x) :
    ∃ r : V → ℝ,mass r=0 ∧ (∀ j,|r j|≤x j) ∧ 4*(3/200:ℝ)^3< -Q A r := by
  have nn := qn a0 hx
  obtain ⟨r,m,b,g⟩ := scaledReserve s diag a0 a1 tri x hx mx 1 (by norm_num)
    (sub_le_self _ (by positivity))
  rw [one_pow,div_one] at g
  refine ⟨r,m,b,lt_of_lt_of_le ?_ g⟩
  rw [lt_div_iff₀ (by positivity)]
  have o := pow_le_pow_left₀ mx.le cap 4
  have k := pow_lt_pow_left₀ cost (by norm_num) (show (3:ℕ)≠0 by decide)
  norm_num at o
  linarith

theorem masksUnchanged (x y r : V → ℝ) (a g : ℝ) (m : mass r=0)
    (mean : (1-a)*mass x+a*mass y=1/2) :
    (1-a)*mass x+a*mass (step y r g)=1/2 := by rw [stepMass,m];linarith

omit [Fintype V] in
theorem strictBox (x r : V → ℝ) (w : ∀ i,0<W i) (bound : ∀ i,x i≤W i)
    (b : ∀ i,|r i|≤x i) (g : ℝ) (hg : |g|<1) (i : V) :
    0<step W r g i := by
  have u : |g*r i|<W i := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((b i).trans (bound i)) (abs_nonneg g)).trans_lt
      (mul_lt_of_lt_one_left (w i) hg)
  unfold step
  linarith [(abs_lt.mp u).1]

theorem bothSignsG (s : ∀ i j,A i j=A j i) (x y r : V → ℝ) (a g : ℝ)
    (pos : 0<g) (ap : 1/8<a) (save : 4*(3/200:ℝ)^3< -Q A r)
    (law : ∀ t : ℝ, |t|=g → 1/50≤(1-a)*Q A x+a*Q A (step y r t)) :
    1/50+g^2/1000000<(1-a)*Q A x+a*Q A y := by
  have p := law g (abs_of_pos pos)
  have n := law (-g) (by rw [abs_neg,abs_of_pos pos])
  rw [stepQ s] at p n
  have h : 1/1000000<a*(-Q A r) := by
    linarith [mul_lt_mul_of_pos_left save (show 0<a by linarith)]
  linarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos pos)]

theorem interiorG (g l G q a : ℝ) (gp : 0<g) (gc : g≤1/16-1/50) (lp : 1/50≤l)
    (buffer : l<1/50+g/2 → g<G)
    (outside : 1/100≤q → l<1/50+g/2 →
      1/50≤l-g/5*(1+g/5)*G-(g/5)^2*l)
    (small : a≤1/8 → l<1/50+g/2 → ∃ a' : ℝ,a'≤a ∧
      1/50≤l-(1-2*a')*g*G+g^2/2)
    (inside : q<1/100 → 1/8<a → l<1/50+g/2 →
      ∃ z : ℝ,4*(3/200:ℝ)^3<z ∧ 1/50≤l-a*g^2*z) :
    1/50+g^2/1000000<l := by
  by_cases h : l<1/50+g/2
  · have gt := buffer h
    have pp : 0<G := gp.trans gt
    rcases le_or_gt (1/100) q with u|u
    · linarith [outside u h,mul_pos gp (sub_pos.mpr gt),mul_pos (sq_pos_of_pos gp) pp,
        mul_pos (sq_pos_of_pos gp) (show 0<l by linarith),sq_pos_of_pos gp]
    rcases le_or_gt a (1/8) with v|v
    · obtain ⟨a',e,f⟩ := small v h
      linarith [mul_pos gp (sub_pos.mpr gt),mul_nonneg (show 0≤1/8-a' by linarith)
        (mul_pos gp pp).le,sq_pos_of_pos gp]
    obtain ⟨z,k,f⟩ := inside u v h
    have m : 1/1000000<a*z := by
      linarith [mul_lt_mul_of_pos_left k (show 0<a by linarith)]
    linarith [mul_lt_mul_of_pos_left m (sq_pos_of_pos gp)]
  nlinarith

theorem outsideReweight (a b x y l c t p : ℝ)
    (first : x=l+c*(a-1/2)) (second : y=l+c*(b-1/2))
    (quota : (1-p)*((1+t)*a)+p*((1+t)*b)=1/2) :
    (1-p)*(1+t)^2*x+p*(1+t)^2*y=l-t*(1+t)*(c/2-2*l)-t^2*l := by
  rw [first,second]
  linarith only [congrArg (fun z => c*(1+t)*z) quota]

theorem perturbBound (s : ∀ i j,A i j=A j i) (lo : ∀ i j,0≤A i j) (hi : ∀ i j,A i j≤1)
    (y r : V → ℝ) (cap : ∀ i,|r i|≤y i) (m : mass y≤1)
    (c t : ℝ) (tp : 0≤t) (deficit : ∀ i,r i*(T A y i-c)≤y i*(c-T A y i)) :
    Q A (step y r t)-c*mass (step y r t)≤Q A y-c*mass y+
      t*(c*mass y-2*Q A y)+t^2/2 := by
  have lin : B A r y-c*mass r≤c*mass y-2*Q A y := by
    have h := sum_le_sum (s:=univ) fun i _ => deficit i
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at h
    unfold B mass Q
    unfold B
    linarith
  have bound : Q A r≤1/2 := by
    have each (i : V) : r i*T A r i≤y i := by
      have e : |T A r i|≤1 := by
        refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ m)
        exact sum_le_sum fun j _ => by
          rw [abs_mul,abs_of_nonneg (lo i j)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hi i j)).trans (cap j)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) e).trans (cap i)
    have n : B A r r≤mass y := sum_le_sum fun i _ => each i
    unfold Q;linarith
  rw [stepQ s,stepMass]
  linarith [mul_le_mul_of_nonneg_left lin tp,mul_le_mul_of_nonneg_left bound (sq_nonneg t)]

theorem smallReweight (p g G a b l : ℝ) (pn : 0≤p) (pu : p≤1)
    (low : a≤l-g*G+g^2/2) (high : b≤l+g*G+g^2/2) :
    (1-p)*a+p*b≤l-(1-2*p)*g*G+g^2/2 := by
  linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr pu),mul_le_mul_of_nonneg_left high pn]

theorem fixedPair (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x y b : V → ℝ) (hb : ∀ i,0≤b i) (mb : 0<mass b) (cap : mass b≤1)
    (cost : 3/200<Q A b) (a g : ℝ) (gp : 0<g) (ap : 1/8<a)
    (law : ∀ r : V → ℝ,mass r=0 → (∀ j,|r j|≤b j) →
      1/50≤(1-a)*Q A x+a*Q A (step y r g)) :
    1/50+g^2/1000000<(1-a)*Q A x+a*Q A y := by
  obtain ⟨r,m,box,pr⟩ := pureDirection s diag a0 a1 tri b hb mb cap cost
  apply bothSignsG s x y r a g gp ap pr
  intro t ht
  rcases eq_or_eq_neg_of_abs_eq ht with h|h
  · rw [h];exact law r m box
  rw [h,show step y r (-g)=step y (-r) g by funext i;simp [step]]
  exact law (-r) (by simp [mass] at m ⊢;exact m) (fun j => by simpa using box j)

theorem threeTestsG (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (x y b : V → ℝ) (g l c u v q : ℝ)
    (gp : 0<g) (gc : g≤1/16-1/50) (up : 0<u) (vp : 0<v) (lp : 1/50≤l)
    (mx : mass x=1/2-u) (my : mass y=1/2+v)
    (cx : Q A x=l-c*u) (cy : Q A y=l+c*v) (qx : Q A x≤1/2) (yc : mass y≤1)
    (scale : (1/50+g)*(1+2*v)^2≤Q A y)
    (fill : 1/50+g≤Q A x+u/2)
    (out : 1/100≤q → g<u → ∃ p : ℝ,
      (1-p)*((1+g/5)*mass x)+p*((1+g/5)*mass y)=1/2 ∧
      1/50≤(1-p)*(1+g/5)^2*Q A x+p*(1+g/5)^2*Q A y)
    (small : u/(u+v)≤1/8 → g<u → g<v →
      ∃ (p : ℝ) (r : V → ℝ),0≤p ∧ p≤u/(u+v) ∧ (∀ i,|r i|≤y i) ∧
      (∀ i,r i*(T A y i-c)≤y i*(c-T A y i)) ∧
      (1-p)*((1+g)*mass x)+p*mass (step y r g)=1/2 ∧
      1/50≤(1-p)*(1+g)^2*Q A x+p*Q A (step y r g))
    (inside : q<1/100 → 1/8<u/(u+v) → (∀ i,0≤b i) ∧ 0<mass b ∧ mass b≤1 ∧
      3/200<Q A b ∧ (∀ r : V → ℝ,mass r=0 → (∀ j,|r j|≤b j) →
      1/50≤(1-u/(u+v))*Q A x+u/(u+v)*Q A (step y r g))) :
    1/50+g^2/1000000<l := by
  by_cases close : l<1/50+g/2
  · rw [cy] at scale
    rw [cx] at fill
    obtain ⟨cp,_,gu,gv,gt⟩ := gapG2 g l u v c gp up vp close scale fill
    rcases le_or_gt (1/100) q with h|h
    · obtain ⟨p,quota,law⟩ := out h gu
      rw [outsideReweight (mass x) (mass y) _ _ l c (g/5) p (by rw [mx,cx];ring)
        (by rw [my,cy];ring) quota] at law
      linarith [mul_pos gp (sub_pos.mpr gt),mul_pos (sq_pos_of_pos gp) (gp.trans gt),
        mul_pos (sq_pos_of_pos gp) (show 0<l by linarith),sq_pos_of_pos gp]
    rcases le_or_gt (u/(u+v)) (1/8) with h'|h'
    · obtain ⟨p,r,pn,pu,box,defi,quota,law⟩ := small h' gu gv
      let G := c/2-2*l
      have low : (1+g)^2*Q A x+c*(1/2-(1+g)*mass x)≤l-g*G+g^2/2 := by
        unfold G
        rw [mx]
        linarith only [mul_le_mul_of_nonneg_left qx (sq_nonneg g),cx,
          congrArg (fun z => g*z) cx,mul_pos (mul_pos gp cp) up]
      have high : Q A (step y r g)+c*(1/2-mass (step y r g))≤l+g*G+g^2/2 := by
        have e := perturbBound s a0 a1 y r box yc c g gp.le defi
        rw [cy,my] at e
        unfold G
        linarith only [e,mul_pos (mul_pos gp cp) vp]
      have pp := smallReweight p g G _ _ l pn (by linarith) low high
      have bd : 1/50≤l-(1-2*p)*g*G+g^2/2 := by
        linarith only [pp,law,congrArg (fun z => c*z) quota]
      unfold G at bd
      linarith only [bd,mul_pos gp (sub_pos.mpr gt),mul_nonneg (show 0≤1/8-p by linarith)
        (mul_pos gp (gp.trans gt)).le,sq_pos_of_pos gp]
    obtain ⟨nb,mb,cap,cost,law⟩ := inside h h'
    have a := fixedPair s diag a0 a1 tri x y b nb mb cap cost _ g gp h' law
    rw [cx,cy] at a
    convert a using 1
    have d : 0<u+v := by positivity
    field_simp
    ring
  nlinarith

end AuditXVII
