import Grow23
noncomputable section
namespace AuditXXV
open Exchange AuditXXIII Finset Classical
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ}
theorem repair (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y s : Vec V) (credit x w : ℝ) (le : y≤s) (box : Box v s)
    (mass : ∑ i,s i=1/2+x) (cost : Q A s≤Q A y+credit+x/4)
    (xn : w≤0) (up : x≤w) :
    ∃ (r : Vec V) (t : ℝ),y≤r ∧ Box v r ∧ ∑ i,r i=1/2+t ∧
      Q A r≤Q A y+credit+t/4 ∧ w≤0 ∧ t≤w ∧ (t=w ∨ Ind A (v-r)) := by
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
  have qr : Q A r≤Q A y+credit+(x+u)/4 := by
    rw [show r=s+spike k u from rfl,addQ sym _ _ (spike_ind diag k u)]
    have e : B A (spike k u) s=u*deg A s k := by simp [B,dot,spike,ite_mul]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (show deg A s k≤1/4 by linarith) pos.le]
  have n := xn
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
  exact repair sym diag tri v y r credit _ w (le.trans sr) vr mr qr n wu
termination_by (spare v s).card
decreasing_by assumption

theorem deficit (sym : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (tri : ∀ i j,A i j≠0 → ∀ k,A i k+A j k≤1)
    (v y : Vec V) (b g : ℝ) (box : Box v y) (m : ∑ i,y i=1/2-g) (n : 0≤g)
    (sp : ∀ r,Box v r → ∑ i,r i<1/2 → ¬Ind A (v-r))
    (opt : ∀ r,Half v r → b≤Q A r) : b≤Q A y+g/4 := by
  obtain ⟨r,t,_,br,mr,qr,_,u,h⟩ := repair sym diag tri v y y (g/4) (-g) 0 le_rfl box
    (by linarith) (by linarith) le_rfl (by linarith)
  have e : t=0 := by
    by_contra z
    exact sp r br (by linarith [lt_of_le_of_ne u z]) (h.resolve_left z)
  linarith [opt r ⟨br,by linarith⟩]

variable {J : Type} [Fintype J]
def grouped (f : V → J) (x : Vec V) (j : J) := ∑ i,if f i=j then x i else 0

theorem groupSum (f : V → J) (x : Vec V) (g : Vec J) :
    ∑ j,grouped f x j*g j=∑ i,x i*g (f i) := by
  simp only [grouped,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem liftEnergy (f : V → J) (H : J → J → ℝ) (x : Vec V) :
    Q H (grouped f x)=Q (fun i j => H (f i) (f j)) x := by
  have e (i : V) : deg H (grouped f x) (f i)=∑ j,H (f i) (f j)*x j := by
    simpa only [deg,mul_comm] using groupSum f x (H (f i))
  unfold Q B dot
  rw [groupSum]
  simp only [e]
  rfl

theorem liftQuota (f : V → J) (W : Vec V) (Y : Vec J)
    (p : ∀ i,0≤W i) (box : Box (grouped f W) Y) :
    ∃ y,Box W y ∧ grouped f y=Y ∧ ∑ i,y i=∑ j,Y j := by
  let c (j : J) := Y j/grouped f W j
  have cap (j : J) : 0≤c j ∧ c j≤1 ∧ grouped f W j*c j=Y j := by
    rcases ((box j).1.trans (box j).2).eq_or_lt with e|e
    · have z : Y j=0 := by linarith [box j]
      simp [c,z]
    exact ⟨div_nonneg (box j).1 e.le,(div_le_one e).mpr (box j).2,mul_div_cancel₀ _ e.ne'⟩
  let y : Vec V := fun i => W i*c (f i)
  have h : grouped f y=Y := by
    funext j
    rw [←(cap j).2.2]
    unfold grouped
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases a : f i=j <;> simp [a,y]
  refine ⟨y,fun i => ⟨mul_nonneg (p i) (cap _).1,
    mul_le_of_le_one_right (p i) (cap _).2.1⟩,h,?_⟩
  simpa [h] using (groupSum f y (fun _ => 1)).symm

end AuditXXV
