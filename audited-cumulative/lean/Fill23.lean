import Grow23
import Joint23
noncomputable section
namespace AuditXXIII
open Finset Classical Exchange
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {v s : Vec V}

def tot (s : Vec V) := ∑ i,s i
def part (v : Vec V) (p : V → Prop) : Vec V := fun i => if p i then v i else 0
def need (s : Vec V) := 1/2-tot s
def allow (t : ℝ) := (1/2-t)*t/2
def cheap (A : V → V → ℝ) (v s : Vec V) :=
  univ.filter fun i => s i<v i ∧ deg A s i<need s

theorem takeMass (v : Vec V) (n : ∀ i,0≤v i) (x : ℝ) (p : 0≤x) (u : x≤tot v) :
    ∃ y, Box v y ∧ tot y=x := by
  rcases (p.trans u).eq_or_lt with e|e
  · exact ⟨0,fun i => ⟨le_rfl,n i⟩,by simp [tot,show x=0 by linarith]⟩
  refine ⟨fun i => v i*(x/tot v),fun i => ⟨mul_nonneg (n i) (div_nonneg p e.le),
    mul_le_of_le_one_right (n i) ((div_le_one e).mpr u)⟩,?_⟩
  unfold tot
  rw [←sum_mul]
  exact mul_div_cancel₀ _ e.ne'

theorem totAdd (s t : Vec V) : tot (s+t)=tot s+tot t := by simp [tot,sum_add_distrib]
theorem totSub (s t : Vec V) : tot (s-t)=tot s-tot t := by simp [tot,sum_sub_distrib]
theorem totLe {x y : Vec V} (e : x≤y) : tot x≤tot y := sum_le_sum fun i _ => e i
omit [Fintype V] in
theorem below {x y : Vec V} (h : Box x y) : y≤x := fun i => (h i).2
omit [Fintype V] in
theorem boxPlus {x : Vec V} (h : Box v s) (k : Box (v-s) x) : Box v (s+x) := by
  intro i
  have e := k i
  simp only [Pi.add_apply,Pi.sub_apply] at *
  constructor <;> linarith [h i]
omit [Fintype V] in
theorem subInd {x y : Vec V} (e : Box x y) (h : Ind A x) : Ind A y := by
  intro i j p q
  exact h i j (fun z => p (le_antisymm ((e i).2.trans z.le) (e i).1))
    (fun z => q (le_antisymm ((e j).2.trans z.le) (e j).1))

theorem cheapFill (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) (v s : Vec V) (h : Box v s)
    (p : 0≤need s) (b : need s≤1/10) :
    ∃ r, Box v r ∧ 0≤need r ∧ need r≤need s ∧
      Q A r+allow (need r)≤Q A s+allow (need s) ∧
      ∀ i,r i<v i → need r≤deg A r i := by
  by_cases fin : ∀ i,s i<v i → need s≤deg A s i
  · exact ⟨s,h,p,le_rfl,le_rfl,fin⟩
  push Not at fin
  obtain ⟨i,hi,li⟩ := fin
  let a := min (v i-s i) (need s-deg A s i)
  have ap : 0<a := lt_min (by linarith) (by linarith)
  have al : a≤need s-deg A s i := min_le_right _ _
  have av : a≤v i-s i := min_le_left _ _
  have sp : Box (v-s) (spike i a) := spike_box (fun j => sub_nonneg.mpr (h j).2) ap.le av
  let r := s+spike i a
  have rb : Box v r := boxPlus h sp
  have eq : need r=need s-a := by
    unfold need r
    rw [totAdd,show tot (spike i a)=a by simp [tot,spike]]
    ring
  have dn : 0≤deg A s i := sum_nonneg fun j _ => mul_nonneg (nn i j) (h j).1
  have rn : 0≤need r := by linarith
  have inc (j : V) : deg A r j=deg A s j+A j i*a := by
    simp [r,deg,spike,mul_add,sum_add_distrib,mul_ite]
  have dec : (cheap A v r).card<(cheap A v s).card := by
    apply card_lt_card
    constructor
    · intro j hj
      obtain ⟨u,l⟩ := (mem_filter.mp hj).2
      have sr : s j≤r j := le_add_of_nonneg_right (sp j).1
      exact mem_filter.mpr ⟨mem_univ _,sr.trans_lt u,by linarith [inc j,mul_nonneg (nn j i) ap.le]⟩
    intro sub
    obtain ⟨u,l⟩ := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,hi,li⟩))).2
    simp [r,spike] at u
    rw [inc,diag] at l
    rcases min_choice (v i-s i) (need s-deg A s i) with e|e <;> unfold a at * <;> linarith
  obtain ⟨z,bz,nz,uz,qz,kz⟩ := cheapFill sym diag nn v r rb rn (by linarith)
  refine ⟨z,bz,nz,by linarith,qz.trans ?_,kz⟩
  rw [show r=s+spike i a from rfl,addQ sym _ _ (spike_ind diag i a)]
  have t : B A (spike i a) s=a*deg A s i := by simp [B,dot,spike,ite_mul]
  change _+_+allow (need r)≤_
  rw [t,eq]
  unfold allow
  linarith [sq_nonneg a,mul_le_mul_of_nonneg_left b ap.le,mul_le_mul_of_nonneg_left al ap.le]
termination_by (cheap A v s).card
decreasing_by assumption

theorem linLow (z x : Vec V) (h : Box z x)
    (lo : ∀ i,0<z i → deg A s i≤tot s/2) :
    B A x s≤tot x*(tot s/2) := by
  unfold B dot
  rw [show tot x=∑ i,x i from rfl,sum_mul]
  apply sum_le_sum
  intro i _
  rcases (h i).1.eq_or_lt with e|e
  · simp [←e]
  exact mul_le_mul_of_nonneg_left (lo i (e.trans_le (h i).2)) e.le

theorem crude (bd : ∀ i j,A i j≤1) (x y : Vec V) (nx : ∀ i,0≤x i)
    (ny : ∀ i,0≤y i) : B A x y≤tot x*tot y := by
  unfold B dot
  rw [show tot x=∑ i,x i from rfl,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_of_le_one_left (ny j) (bd i j)) (nx i)

theorem charge (sym : ∀ i j,A i j=A j i) (bd : ∀ i j,A i j≤1)
    (z n : Vec V) (nz : Box z n) (ind : Ind A n)
    (nzv : Box (v-s) z) (hs : Box v s) (u : ℝ) (un : 0≤u)
    (defu : u=need s) (mass : u≤tot z)
    (lo : ∀ i,0<z i → deg A s i≤tot s/2)
    (save : u*(u-tot n)≤tot n*(tot s/2)-B A n s) :
    ∃ t,Half v t ∧ Q A t≤Q A s+allow u := by
  have aux (x : Vec V) (bx : Box z x) (mx : tot x=u) :
      Half v (s+x) := by
    refine ⟨boxPlus hs (fun i => ⟨(bx i).1,(bx i).2.trans (nzv i).2⟩),?_⟩
    change tot (s+x)=_
    rw [totAdd,mx,defu,need];ring
  have goal : allow u=u*(tot s/2) := by rw [defu];unfold allow need;ring
  rcases le_total u (tot n) with h|h
  · obtain ⟨x,bx,mx⟩ := takeMass n (fun i => (nz i).1) u un h
    have bz : Box z x := fun i => ⟨(bx i).1,(bx i).2.trans (nz i).2⟩
    refine ⟨_,aux x bz mx,?_⟩
    rw [addQ sym _ _ (subInd bx ind),goal,←mx]
    exact add_le_add_right (linLow z x bz lo) _
  obtain ⟨y,by',my⟩ := takeMass (z-n) (fun i => sub_nonneg.mpr (nz i).2)
    (u-tot n) (sub_nonneg.mpr h) (by rw [totSub];linarith)
  have yn := fun i => (by' i).1
  have yz : Box z y := fun i => ⟨yn i,(by' i).2.trans (sub_le_self _ (nz i).1)⟩
  refine ⟨_,aux (n+y) (boxPlus nz by') (by rw [totAdd,my];ring),?_⟩
  rw [←add_assoc,mixedQ sym,addQ sym _ _ ind,goal]
  have e : B A y (s+n)=B A y s+B A y n := by
    simp [B,dot,deg,mul_add,sum_add_distrib]
  rw [e]
  have cy : Q A y≤tot y*tot y := by
    unfold Q
    linarith [crude bd y y yn yn,sq_nonneg (tot y)]
  have l := linLow (s:=s) z y yz lo
  have k := crude bd y n yn (fun i => (nz i).1)
  rw [my] at l cy k
  linarith

theorem chooseN (sym : ∀ i j,A i j=A j i) (z s : Vec V)
    (sn : ∀ i,0≤s i) (zn : ∀ i,0≤z i) (sp : 0<tot s)
    (u : ℝ) (un : 0≤u) (mass : 2*u≤tot z)
    (lo : ∀ i,0<z i → deg A s i≤tot s/2)
    (floor : ∀ i,0<z i → u≤deg A s i) :
    ∃ l, u*u≤∑ i,A l i*z i*(tot s/2+u-deg A s i) := by
  let f : Vec V := fun i => z i*(tot s/2+u-deg A s i)
  have ge : u*(tot z*(tot s/2))≤B A f s := by
    rw [show tot z=∑ i,z i from rfl,sum_mul,mul_sum]
    apply sum_le_sum
    intro i _
    unfold f
    rcases (zn i).eq_or_lt with e|e
    · simp [←e]
    linarith [mul_nonneg e.le (mul_nonneg (sub_nonneg.mpr (floor i e)) (sub_nonneg.mpr (lo i e)))]
  rw [Exchange.symm sym] at ge
  by_contra! fail
  have ne : (univ : Finset V).Nonempty := by
    by_contra! h
    simp [tot,h] at sp
  obtain ⟨l,_,top⟩ := exists_max_image univ (deg A f) ne
  have lt : deg A f l<u*u := by simpa [deg,f,mul_assoc] using fail l
  have cap : B A s f≤tot s*deg A f l := by
    unfold tot
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (top i (mem_univ _)) (sn i)
  linarith [mul_lt_mul_of_pos_left lt sp,mul_le_mul_of_nonneg_left mass (mul_nonneg un sp.le)]

theorem maxInd (A : V → V → ℝ) (v : Vec V) (nn : ∀ i,0≤v i) :
    ∃ m,Box v m ∧ Ind A m ∧ ∀ y,Box v y → Ind A y → tot y≤tot m := by
  let f (S : Finset V) := part v (· ∈ S)
  let F := univ.filter fun S => Ind A (f S)
  have e : (∅ : Finset V) ∈ F := by simp [F,f,Ind,part]
  obtain ⟨S,h,best⟩ := exists_max_image F (fun S => tot (f S)) ⟨_,e⟩
  refine ⟨f S,?_,(mem_filter.mp h).2,?_⟩
  · intro i
    simp only [f,part]
    split <;> simp [nn]
  intro y by' ind
  let R := univ.filter fun i => y i≠0
  have a (i : V) (hi : f R i≠0) : y i≠0 := by
    by_contra! z
    simp [f,R,part,z] at hi
  refine (totLe (y:=f R) ?_).trans (best R (mem_filter.mpr ⟨mem_univ _,?_⟩))
  · intro i
    by_cases z : y i=0
    · simp [f,R,part,z]
    simpa [f,R,part,z] using (by' i).2
  exact fun i j hi hj => ind i j (a i hi) (a j hj)

theorem finalFill (sym : ∀ i j,A i j=A j i) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (mass : tot v=1) (hs : Box v s) (p : 0≤need s) (b : need s≤1/10)
    (maxi : ∀ y,Box v y → Ind A y → tot y≤tot s)
    (fin : ∀ i,s i<v i → need s≤deg A s i) :
    ∃ t,Half v t ∧ Q A t≤Q A s+allow (need s) := by
  let z := part (v-s) (fun i => deg A s i≤tot s/2)
  have bz : Box (v-s) z := by
    intro i
    unfold z part
    split <;> simp [(hs i).2]
  have hi (i : V) (h : (v-s-z) i≠0) : tot s/2<deg A s i := by
    by_contra! k
    simp [z,part,k] at h
  have high : Ind A (v-s-z) := by
    intro i j a d
    by_contra e
    have g : deg A s i+deg A s j≤tot s := by
      unfold deg
      rw [←sum_add_distrib]
      exact sum_le_sum fun k _ => by
        rw [←add_mul]
        exact mul_le_of_le_one_left (hs k).1 (tri i j e k)
    linarith [hi i a,hi j d]
  have h := maxi (v-s-z) (fun i => ⟨sub_nonneg.mpr (bz i).2,
    (sub_le_self _ (bz i).1).trans (sub_le_self _ (hs i).1)⟩) high
  rw [totSub,totSub,mass] at h
  have m : 2*need s≤tot z := by unfold need;linarith
  have lo (i : V) (a : 0<z i) : deg A s i≤tot s/2 := by
    by_contra! e
    simp [z,part,not_le.mpr e] at a
  obtain ⟨l,g⟩ := chooseN sym z s (fun i => (hs i).1) (fun i => (bz i).1)
    (by unfold need at b;linarith) _ p m lo (fun i a => fin i (sub_pos.mp (a.trans_le (bz i).2)))
  let n : Vec V := fun i => A l i*z i
  have nz : Box z n := by
    intro i
    rcases bin l i with e|e <;> simp [n,e,(bz i).1]
  have ind : Ind A n := by
    intro i j a d
    have ai : A l i=1 := (bin l i).resolve_left (left_ne_zero_of_mul a)
    have aj : A l j=1 := (bin l j).resolve_left (left_ne_zero_of_mul d)
    by_contra e
    linarith [tri i j e l,sym i l,sym j l]
  refine charge sym (fun i j => by rcases bin i j with e|e <;> linarith)
    z n nz ind bz hs _ p rfl (by linarith) lo ?_
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at g
  unfold tot B dot n
  unfold tot at g
  linarith

theorem independentFill (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (mass : tot v=1) (y : Vec V) (hy : Half v y)
    (opt : ∀ t, Half v t → Q A y≤Q A t)
    (r : Vec V) (x : ℝ) (br : Box v r) (mr : ∑ i,r i=1/2+x)
    (ind : Ind A (v-r)) (p : 0≤x) (b : x≤1/10) :
    Q A y≤x*(1/2-x)/2 := by
  obtain ⟨m,bm,im,hm⟩ := maxInd A v (fun i => (hy.1 i).1.trans (hy.1 i).2)
  have h := hm (v-r) (fun i => ⟨sub_nonneg.mpr (br i).2,sub_le_self _ (br i).1⟩) ind
  change tot r=_ at mr
  rw [totSub,mass,mr] at h
  rcases le_total (1/2) (tot m) with e|e
  · obtain ⟨t,bt,mt⟩ := takeMass m (fun i => (bm i).1) _ (by norm_num) e
    have k := opt t ⟨fun i => ⟨(bt i).1,(bt i).2.trans (bm i).2⟩,mt⟩
    rw [show Q A t=0 by unfold Q;rw [Exchange.zero (subInd bt im)];norm_num] at k
    linarith [mul_nonneg p (show 0≤1/2-x by linarith)]
  have mn : 0≤need m := sub_nonneg.mpr e
  have mx : need m≤x := by unfold need;linarith
  obtain ⟨s,bs,ns,sm,qs,fin⟩ := cheapFill sym diag
    (fun i j => by rcases bin i j with z|z <;> linarith) v m bm mn (mx.trans b)
  have mm : tot m≤tot s := by unfold need at sm;linarith
  obtain ⟨t,ht,qt⟩ := finalFill sym bin tri mass bs ns (sm.trans (mx.trans b))
    (fun z bz iz => (hm z bz iz).trans mm) fin
  have l := ((opt t ht).trans qt).trans qs
  rw [show Q A m=0 by unfold Q;rw [Exchange.zero im];norm_num] at l
  unfold allow at l
  linarith [mul_nonneg (sub_nonneg.mpr mx) (show 0≤1/2-x-need m by linarith)]

theorem X1 (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y : Vec V) (mass : ∑ i,v i=1) (hy : Half v y)
    (opt : ∀ t, Half v t → Q A y≤Q A t) (base : Q A y≤1/50)
    (w : ℝ) (p : 0≤w) (b : w≤1/2) :
    ∃ r : Vec V,y≤r ∧ Box v r ∧ ∑ i,r i=1/2+w ∧ Q A r≤P w :=
  extend sym diag tri v y w mass hy base bin
    (independentFill sym diag bin tri mass y hy opt) p b

end AuditXXIII
