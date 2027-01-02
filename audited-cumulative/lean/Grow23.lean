import Quota23
import Corners
noncomputable section
namespace AuditXXIII
open Exchange Finset Classical
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ}
def spare (v s : Vec V) := univ.filter fun i => s i<v i

theorem addQ (sym : ∀ i j,A i j=A j i) (s r : Vec V) (ind : Ind A r) :
    Q A (s+r)=Q A s+B A r s := by
  have z : Ind A (0 : Vec V) := by simp [Ind]
  have h := raw sym z ind s
  rw [sub_zero] at h
  have t (x : Vec V) : B A 0 x=0 := by simp [B,dot]
  rw [t,t] at h
  linarith

theorem greedy (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y s : Vec V) (x w : ℝ) (le : y≤s) (box : Box v s)
    (mass : ∑ i,s i=1/2+x) (cost : Q A s≤Q A y+paid x)
    (xn : 0≤x) (up : x≤w) :
    ∃ (r : Vec V) (t : ℝ),y≤r ∧ Box v r ∧ ∑ i,r i=1/2+t ∧
      Q A r≤Q A y+paid t ∧ 0≤t ∧ t≤w ∧ (t=w ∨ Ind A (v-r)) := by
  by_cases stop : x=w ∨ Ind A (v-s)
  · exact ⟨s,x,le,box,mass,cost,xn,up,stop⟩
  have lt : x<w := lt_of_le_of_ne up (fun e => stop (.inl e))
  have edge : ¬Ind A (v-s) := fun e => stop (.inr e)
  unfold Ind at edge
  push Not at edge
  obtain ⟨i,j,a,b,h⟩ := edge
  simp only [Pi.sub_apply,sub_ne_zero] at a b
  have g : deg A s i+deg A s j≤1/2+x := by
    rw [←mass]
    unfold deg
    rw [←sum_add_distrib]
    exact sum_le_sum fun k _ => by
      rw [←add_mul]
      exact mul_le_of_le_one_left (box k).1 (tri i j h k)
  obtain ⟨k,p,d⟩ : ∃ k,s k<v k ∧ deg A s k≤(1/2+x)/2 := by
    rcases le_total (deg A s i) (deg A s j) with z|z
    · exact ⟨i,lt_of_le_of_ne (box i).2 (Ne.symm a),by linarith⟩
    exact ⟨j,lt_of_le_of_ne (box j).2 (Ne.symm b),by linarith⟩
  let u := min (w-x) (v k-s k)
  have pos : 0<u := lt_min (by linarith) (by linarith)
  have wu : x+u≤w := by linarith [show u≤w-x from min_le_left _ _]
  let r := s+spike k u
  have br : Box (v-s) (spike k u) := spike_box (fun i => sub_nonneg.mpr (box i).2) pos.le (min_le_right _ _)
  have sr : s≤r := fun i => le_add_of_nonneg_right (br i).1
  have vr : Box v r := fun i => ⟨(box i).1.trans (sr i),by
    change s i+spike k u i≤v i
    have h' := (br i).2
    rw [Pi.sub_apply] at h'
    linarith⟩
  have mr : ∑ i,r i=1/2+(x+u) := by
    simp only [r,Pi.add_apply,sum_add_distrib,mass]
    simp [spike,add_assoc]
  have qr : Q A r≤Q A y+paid (x+u) := by
    rw [show r=s+spike k u from rfl,addQ sym _ _ (spike_ind diag k u)]
    have e : B A (spike k u) s=u*deg A s k := by simp [B,dot,spike,ite_mul]
    rw [e]
    linarith [step x _ u d pos]
  have n : 0≤x+u := by linarith
  by_cases done : x+u=w
  · exact ⟨r,_,le.trans sr,vr,mr,qr,n,wu,.inl done⟩
  have fill : u=v k-s k := min_eq_right (by
    by_contra! e
    have l : u=w-x := min_eq_left e.le
    exact done (by linarith))
  have dec : (spare v r).card<(spare v s).card := by
    apply card_lt_card
    constructor
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (sr i) (mem_filter.mp hi).2⟩
    intro sub
    have q : r k<v k := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ k,p⟩))).2
    simp [r,spike] at q
    linarith
  exact greedy sym diag tri v y r _ w (le.trans sr) vr mr qr n wu
termination_by (spare v s).card
decreasing_by assumption

theorem mantel23 (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (v s : Vec V) (mass : ∑ i,v i=1) (box : Box v s) : Q A s≤1/4 := by
  have ne : (univ : Finset V).Nonempty := by
    by_contra! e
    simp [e] at mass
  obtain ⟨i,_,top⟩ := exists_max_image univ (deg A s) ne
  let d := deg A s i
  have sn : ∑ j,s j≤1 := (sum_le_sum fun j _ => (box j).2).trans mass.le
  have dn : 0≤d := sum_nonneg fun j _ => mul_nonneg (by
    rcases bin i j with z|z <;> linarith) (box j).1
  have le : ∑ j,s j*deg A s j≤∑ j,(s j*d+A i j*s j*(1-2*d)) := by
    apply sum_le_sum
    intro j _
    rcases bin i j with z|z
    · rw [z,zero_mul,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (top j (mem_univ j)) (box j).1
    have g : d+deg A s j≤1 := by
      apply le_trans _ sn
      unfold d deg
      rw [←sum_add_distrib]
      exact sum_le_sum fun k _ => by
        rw [←add_mul]
        exact mul_le_of_le_one_left (box k).1 (tri i j (by rw [z];norm_num) k)
    rw [z]
    linarith [mul_le_mul_of_nonneg_left g (box j).1]
  rw [sum_add_distrib,←sum_mul,←sum_mul] at le
  change _≤(∑ j,s j)*d+d*(1-2*d) at le
  unfold Q B dot
  linarith [sq_nonneg (d-1/2),mul_le_mul_of_nonneg_right sn dn]

theorem extend (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y : Vec V) (w : ℝ) (mass : ∑ i,v i=1) (hy : Half v y)
    (base : Q A y≤1/50) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (completion : ∀ s : Vec V, ∀ x : ℝ, Box v s → ∑ i,s i=1/2+x →
      Ind A (v-s) → 0≤x → x≤1/10 → Q A y≤x*(1/2-x)/2)
    (wn : 0≤w) (wu : w≤1/2) :
    ∃ r : Vec V,y≤r ∧ Box v r ∧ ∑ i,r i=1/2+w ∧ Q A r≤P w := by
  have mantel := fun s => mantel23 tri bin v s mass
  obtain ⟨r,t,yr,br,mr,qr,tn,tw,last⟩ :=
    greedy sym diag tri v y y 0 w le_rfl hy.1 (by simpa using hy.2)
      (by simp [paid]) le_rfl wn
  rcases last with e|ind
  · subst t
    refine ⟨r,yr,br,mr,?_⟩
    unfold paid at qr
    unfold P
    linarith [sq_nonneg w]
  by_cases eq : t=1/2
  · exact ⟨r,yr,br,by rw [mr,le_antisymm tw (by linarith)],
      (mantel r br).trans (big w (by linarith)).le⟩
  let a := (w-t)/(1/2-t)
  have dp : 0<1/2-t := by linarith [lt_of_le_of_ne (tw.trans wu) eq]
  have ap : 0≤a := div_nonneg (sub_nonneg.mpr tw) dp.le
  have au : a≤1 := (div_le_one dp).mpr (by linarith)
  have ad : (1/2-t)*a=w-t := mul_div_cancel₀ _ dp.ne'
  let u : Vec V := fun i => a*(v i-r i)
  have ub : Box (v-r) u := fun i => ⟨mul_nonneg ap (sub_nonneg.mpr (br i).2),
    mul_le_of_le_one_left (sub_nonneg.mpr (br i).2) au⟩
  have box : Box v (r+u) := by
    intro i
    have h := ub i
    simp only [Pi.sub_apply,Pi.add_apply] at *
    constructor <;> linarith [(br i).1]
  refine ⟨r+u,yr.trans (fun i => le_add_of_nonneg_right (ub i).1),box,?_,?_⟩
  · simp only [Pi.add_apply,u,sum_add_distrib,←mul_sum,sum_sub_distrib,mass,mr]
    linarith
  by_cases cap : w≤21/50
  · have iu : Ind A u := fun i j h k => ind i j (right_ne_zero_of_mul h) (right_ne_zero_of_mul k)
    have bu : B A u r=a*B A (v-r) r := by simp [B,dot,u,mul_assoc,mul_sum]
    have e := addQ sym r (v-r) ind
    rw [add_sub_cancel] at e
    have aff : (1/2-t)*Q A (r+u)=(1/2-w)*Q A r+(w-t)*Q A v := by
      rw [addQ sym _ _ iu,bu,e]
      linarith [congrArg (fun z => z*B A (v-r) r) ad]
    have mv := mantel v (fun i => ⟨(hy.1 i).1.trans (hy.1 i).2,le_rfl⟩)
    rcases le_total t (1/10) with h|h
    · exact (finish _ _ _ _ _ _ tn tw cap (.inl ⟨h,rfl⟩)
        (qr.trans (add_le_add_left (completion r t br mr ind tn h) _)) mv aff).1
    exact (finish _ _ _ _ _ _ tn tw cap (.inr ⟨h,rfl⟩)
      (qr.trans (add_le_add_left base _)) mv aff).1
  exact (mantel _ box).trans (big w (le_of_not_ge cap)).le

theorem relative (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (n : ∀ i j, 0 ≤ A i j) (y c s : Vec V) (hs : Box c s) :
    ∃ z, Box c z ∧ ∑ i,z i=∑ i,s i ∧ (free c z).card ≤ 1 ∧ Q A (y+z) ≤ Q A (y+s) := by
  by_cases lim : (free c s).card ≤ 1
  · exact ⟨s,hs,rfl,lim,le_rfl⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge lim)
  obtain ⟨i,hi,j,hj,ne,le⟩ : ∃ i ∈ free c s, ∃ j ∈ free c s, i ≠ j ∧ deg A (y+s) i ≤ deg A (y+s) j := by
    rcases le_total (deg A (y+s) i) (deg A (y+s) j) with e|e
    · exact ⟨i,hi,j,hj,ne,e⟩
    exact ⟨j,hj,i,hi,ne.symm,e⟩
  obtain ⟨p,f,lt⟩ := endpoint hs hi hj ne
  obtain ⟨z,hz,m,fr,q⟩ := relative h d n y c _ f.1
  refine ⟨z,hz,m.trans f.2.1,fr,q.trans (sub_nonpos.mp ?_)⟩
  have eq (a : ℝ) : y+move s i j a=move (y+s) i j a := by
    funext k
    simp only [move,Pi.add_apply]
    split_ifs <;> ring
  rw [eq,transfer h d]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr le)).trans
    (mul_nonneg (sq_nonneg _) (n i j)))
termination_by (free c s).card
decreasing_by assumption

end AuditXXIII
