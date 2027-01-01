import PairsX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

variable {P N C : Type} [Fintype P] [Fintype N] [Fintype C]

theorem complete (a : P → ℝ) (b : N → ℝ) (ap : ∀ i,0≤a i) (bp : ∀ j,0≤b j)
    (eq : ∑ i,a i=∑ j,b j) :
    ∃ F : P → N → ℝ,(∀ i j,0≤F i j) ∧ (∀ i,∑ j,F i j=a i) ∧ ∀ j,∑ i,F i j=b j := by
  have k : 0≤∑ i,a i := sum_nonneg fun i _ => ap i
  rcases k.eq_or_lt with e|e
  · have u := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => ap i)).mp e.symm
    have v := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => bp j)).mp (e.trans eq).symm
    exact ⟨fun _ _ => 0,by simp,fun i => by simp [u i (mem_univ i)],fun j => by simp [v j (mem_univ j)]⟩
  refine ⟨fun i j => a i*b j/(∑ i,a i),fun i j => div_nonneg (mul_nonneg (ap i) (bp j)) k,
    fun i => ?_,fun j => ?_⟩
  · rw [←sum_div,←mul_sum,←eq];field_simp
  rw [←sum_div,←sum_mul];field_simp

theorem margins (a d : P → ℝ) (b e : N → ℝ) (F : P → N → ℝ)
    (dp : ∀ i,0<d i) (ep : ∀ j,0<e j)
    (row : ∀ i,∑ j,F i j=a i*d i) (col : ∀ j,∑ i,F i j=b j*e j)
    (f : P → ℝ) (g : N → ℝ) :
    (∑ i,∑ j,F i j*(f i/d i+g j/e j))=(∑ i,a i*f i)+(∑ j,b j*g j) := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [←sum_mul,row]
    have := dp i
    field_simp
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_mul,col]
  have := ep j
  field_simp

theorem bestHalf {I : Type} [Fintype I] (y : I → V → ℝ) (a : I → ℝ)
    (legal : ∀ i,half W (y i)) (n : ∀ i,0≤a i) (p : 0<∑ i,a i)
    (A : V → V → ℝ) :
    ∃ z,half W z ∧ (∑ i,a i)*(4*B A z z) ≤ ∑ i,a i*(4*B A (y i) (y i)) := by
  have ne : (univ : Finset I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at p
    exact lt_irrefl _ p
  obtain ⟨i,_,h⟩ := exists_min_image univ (fun j => 4*B A (y j) (y j)) ne
  exact ⟨y i,legal i,by rw [sum_mul];exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (n j)⟩

def credit (A : V → V → ℝ) (x y : V → ℝ) := (B A x x-B A y y)/2
def mid (x y : V → ℝ) (d e : ℝ) := mix (e/(d+e)) (d/(d+e)) x y

theorem full75 (s : ∀ i j,A i j=A j i) (m l H D : ℝ)
    (a d : P → ℝ) (b e : N → ℝ) (c : C → ℝ) (F : P → N → ℝ)
    (x : P → V → ℝ) (y : N → V → ℝ) (z h : C → V → ℝ) (u : P → N → V → ℝ)
    (dp : ∀ i,0<d i) (ep : ∀ j,0<e j) (cn : ∀ k,0≤c k) (fn : ∀ i j,0≤F i j)
    (row : ∀ i,∑ j,F i j=a i*d i) (col : ∀ j,∑ i,F i j=b j*e j)
    (xd : ∀ i,debt (x i)=d i) (ye : ∀ j,debt (y j)= -e j)
    (hx : ∀ i k,0≤x i k ∧ x i k≤W k) (hy : ∀ j k,0≤y j k ∧ y j k≤W k)
    (hz : ∀ k,half W (z k)) (hh : ∀ k,half W (h k)) (hu : ∀ i j,half W (u i j))
    (mass : 0<(∑ k,c k)+((∑ i,a i)+(∑ j,b j)))
    (level : (∑ k,c k*raw A l m (z k))+((∑ i,a i*raw A l m (x i))+
      (∑ j,b j*raw A l m (y j)))=H+D) :
    let M := (∑ k,c k)+((∑ i,a i)+(∑ j,b j))
    let R := (∑ k,c k*(2*credit A (z k) (h k)))+
      ∑ i,∑ j,F i j*(B A (y j-x i) (y j-x i)/(d i+e j)+
        (1/d i+1/e j)*(2*credit A (mid (x i) (y j) (d i) (e j)) (u i j)))
    ∃ w,half W w ∧ 4*B A w w≤m+4/M*(H+D-R) := by
  let f := fun i j => 1/d i+1/e j
  let t : C ⊕ (P × N) → ℝ := Sum.elim c (fun ij => F ij.1 ij.2*f ij.1 ij.2)
  let w : C ⊕ (P × N) → V → ℝ := Sum.elim h (fun ij => u ij.1 ij.2)
  have eq := margins a d b e F dp ep row col (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at eq
  have mt : (∑ i,t i)=(∑ k,c k)+((∑ i,a i)+(∑ j,b j)) := by
    simp only [t,f,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,eq]
  have n : ∀ i,0≤t i := by
    rintro (k|⟨i,j⟩)
    · exact cn k
    exact mul_nonneg (fn i j) (add_nonneg (one_div_nonneg.mpr (dp i).le) (one_div_nonneg.mpr (ep j).le))
  have L : ∀ i,half W (w i) := by rintro (k|⟨i,j⟩);exact hh k;exact hu i j
  obtain ⟨r,v,g⟩ := bestHalf w t L n (by rw [mt];exact mass) A
  have cp (k) : c k*(4*B A (h k) (h k))=m*c k+4*(c k*raw A l m (z k))-4*(c k*(2*credit A (z k) (h k))) := by
    unfold raw debt credit
    rw [(hz k).1]
    ring
  have pp (i j) : F i j*f i j*(4*B A (u i j) (u i j))=
      m*(F i j*f i j)+4*(F i j*(raw A l m (x i)/d i+raw A l m (y j)/e j))-
      4*(F i j*(B A (y j-x i) (y j-x i)/(d i+e j)+f i j*
        (2*credit A (mid (x i) (y j) (d i) (e j)) (u i j)))) := by
    rw [(pairX s _ _ _ _ l m (xd i) (ye j) (dp i) (ep j) (hx i) (hy j)).2]
    unfold mid f credit
    ring
  refine ⟨r,v,?_⟩
  rw [mt] at g
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,t,w,Sum.elim_inl,Sum.elim_inr,cp,pp,
    sum_sub_distrib,sum_add_distrib,←mul_sum] at g
  have mm := margins a d b e F dp ep row col (fun i => raw A l m (x i)) (fun j => raw A l m (y j))
  rw [mm] at g
  unfold f at g
  rw [eq] at g
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',(le_div_iff₀ mass)]
  linarith only [g,level]

theorem force76 (H D R M m N : ℝ) (p : 0<M)
    (minimum : ∀ w,half W w → m≤4*B A w w)
    (test : ∃ w,half W w ∧ 4*B A w w≤m+4/M*(H+D-R))
    (dir : H+δ/4*N ≤ -(1/(2*10^15))) :
    N/20000+1/(2*10^15) ≤ -H ∧ -H≤D-R := by
  obtain ⟨w,h,g⟩ := test
  have f : 0≤H+D-R := nonneg_of_mul_nonneg_right
    (by linarith only [g,minimum w h] : 0≤4/M*(H+D-R)) (by positivity)
  unfold δ at dir
  constructor <;> linarith

end AuditXII
