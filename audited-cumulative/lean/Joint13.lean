import Chord13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {I : Type} [Fintype I]
def blend (a : I → ℝ) (y : I → V → ℝ) := fun i => ∑ j,a j*y j i
theorem lin (A : V → V → ℝ) (a : I → ℝ) (y : I → V → ℝ) (z : V → ℝ) :
    B A (blend a y) z=∑ i,a i*B A (y i) z := by
  unfold B blend
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem bil (s : ∀ i j,A i j=A j i) (a : I → ℝ) (y : I → V → ℝ) :
    B A (blend a y) (blend a y)=∑ i,∑ j,a i*a j*B A (y i) (y j) := by
  rw [lin]
  refine sum_congr rfl fun i _ => ?_
  rw [symmetry s,lin,mul_sum]
  exact sum_congr rfl fun j _ => by rw [symmetry s (y j)];ring

theorem joint91 (s : ∀ i j,A i j=A j i) (a : I → ℝ) (y : I → V → ℝ) (L : ℝ)
    (n : ∀ i,0≤a i) (m : ∑ i,a i=1) (low : ∀ i j,L≤B A (y i) (y j)/2) :
    L≤Q A (blend a y) := by
  unfold Q
  rw [bil s,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have e : L*2=∑ i,∑ j,a i*a j*(L*2) := by simp only [←sum_mul,←mul_sum,m,one_mul]
  calc
    _ = _ := e
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by linarith [low i j]) (mul_nonneg (n i) (n j))

theorem diffQ (s : ∀ i j,A i j=A j i) (x y : V → ℝ) :
    Q A (x-y)=Q A x+Q A y-B A x y := by
  rw [show x-y=step x y (-1) by funext i;simp [step,sub_eq_add_neg],stepQ s,symmetry s y]
  ring

theorem mixture (s : ∀ i j,A i j=A j i) (a : I → ℝ) (y : I → V → ℝ)
    (m : ∑ i,a i=1) :
    (∑ i,∑ j,a i*a j*Q A (y i-y j))/2=(∑ i,a i*Q A (y i))-Q A (blend a y) := by
  have e (i j) : a i*a j*Q A (y i-y j)=a i*Q A (y i)*a j+
      a i*(a j*Q A (y j))-a i*a j*B A (y i) (y j) := by rw [diffQ s];ring
  have b : Q A (blend a y)=(∑ i,∑ j,a i*a j*B A (y i) (y j))/2 := by unfold Q;rw [bil s]
  simp only [e,b,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,m,mul_one,one_mul]
  ring

theorem move86 (s : ∀ i j,A i j=A j i) (y r : V → ℝ) (β d : ℝ)
    (best : ∀ z,ok W z → β≤Q A z) (v : ok W y) (m : mass r=0)
    (p : 0≤d) (b : ∀ i,d*|r i|≤min (y i) (W i-y i)) :
    d*|B A r y|-d^2*Q A r ≤ Q A y-β := by
  have h (t : ℝ) (e : |t|=d) : β≤Q A y+t*B A r y+t^2*Q A r := by
    rw [←stepQ s]
    apply best
    refine ⟨fun i => ?_,by rw [stepMass,m,v.2];ring⟩
    have k : |t*r i|≤min (y i) (W i-y i) := by rw [abs_mul,e];exact b i
    unfold step
    exact ⟨by linarith [(abs_le.mp (le_min_iff.mp k).1).1],by linarith [(abs_le.mp (le_min_iff.mp k).2).2]⟩
  rcases le_total 0 (B A r y) with e|e
  · rw [abs_of_nonneg e];linarith [h (-d) (by rw [abs_neg,abs_of_nonneg p])]
  rw [abs_of_nonpos e];linarith [h d (abs_of_nonneg p)]

theorem joint90 (s : ∀ i j,A i j=A j i) (a : I → ℝ) (y : I → V → ℝ)
    (n : ∀ i,0≤a i) (m : ∑ i,a i=1) (l : ∀ i,ok W (y i))
    (r : V → ℝ) (β : ℝ) (best : ∀ z,ok W z → β≤Q A z)
    (z : mass r=0) (b : ∀ i,|r i|≤min (blend a y i) (W i-blend a y i)) :
    (∑ i,∑ j,a i*a j*Q A (y i-y j))/2+|B A r (blend a y)|-Q A r≤
      ∑ i,a i*(Q A (y i)-β) := by
  have v : ok W (blend a y) := by
    constructor
    · intro i
      refine ⟨sum_nonneg fun j _ => mul_nonneg (n j) ((l j).1 i).1,?_⟩
      have e := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left ((l j).1 i).2 (n j)
      rwa [←sum_mul,m,one_mul] at e
    unfold mass blend
    rw [sum_comm]
    simp only [←mul_sum,show ∀ j,∑ i,y j i=1/2 from fun j => (l j).2,←sum_mul,m,one_mul]
  have k := move86 s _ r β 1 best v z (by norm_num) (by simpa using b)
  simp only [mixture s a y m,mul_sub,sum_sub_distrib,←sum_mul,m]
  linarith

end AuditXIII
