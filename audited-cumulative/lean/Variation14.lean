import Joint13
import Face13
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem center (Z w : V → ℝ) (n : ∀ i,0≤Z i) (p : 0<mass Z) (a : ℝ)
    (mean : (∑ i,Z i*w i)=mass Z*a) :
    ∃ r : V → ℝ,mass r=0 ∧ (∀ i,|r i|≤Z i) ∧
      (∑ i,Z i*|w i-a|)=2*∑ i,r i*w i := by
  let u := fun i => if a≤w i then (1:ℝ) else -1
  let b := (∑ i,Z i*u i)/mass Z
  have e : b*mass Z=∑ i,Z i*u i := div_mul_cancel₀ _ p.ne'
  have h : |b|≤1 := by
    refine (le_of_mul_le_mul_right ?_ p)
    rw [one_mul,←abs_of_pos p,←abs_mul,abs_of_pos p,e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (n i)]
    simp [u,apply_ite abs]
  let r := fun i => Z i*(u i-b)/2
  have t : mass r=0 := by
    simp only [mass,r,mul_sub,←sum_div,sum_sub_distrib,←sum_mul]
    unfold mass at e
    linarith
  refine ⟨r,t,fun i => ?_,?_⟩
  · dsimp [r]
    rw [abs_div,abs_mul,abs_of_nonneg (n i),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have d : |u i-b|≤2 := by
      have g := abs_le.mp h
      apply abs_le.mpr
      unfold u
      split <;> constructor <;>linarith
    linarith [mul_le_mul_of_nonneg_left d (n i)]
  have d (i) : Z i*|w i-a|=2*(r i*w i)-2*r i*a+b*(Z i*w i-Z i*a) := by
    unfold r u
    split
    · rw [abs_of_nonneg (by linarith : 0≤w i-a)];ring
    rw [abs_of_neg (by linarith : w i-a<0)];ring
  simp only [d,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
  unfold mass at t mean
  rw [t,mean]
  ring

theorem domination (ab : ∀ i j,0≤A i j) {r Z : V → ℝ}
    (b : ∀ i,|r i|≤Z i) (i : V) : |T A r i|≤T A Z i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (ab i j)]
  exact mul_le_mul_of_nonneg_left (b j) (ab i j)

theorem variation98 (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    (X Z : V → ℝ) (q d a β : ℝ) (n : ∀ i,0≤Z i) (p : 0<mass Z)
    (nx : ∀ i,0≤X i) (cap : ∀ i,X i+Z i≤W i)
    (dp : 0<d) (dq : d≤q) (du : d≤1-q) (quota : mass (step X Z q)=1/2)
    (best : ∀ y,ok W y → β≤Q A y) (mean : B A Z X=mass Z*a) :
    (∑ i,Z i*|T A X i-a|)≤2*(Q A (step X Z q)-β)/d+6*Q A Z := by
  obtain ⟨r,t,b,k⟩ := center Z (T A X) n p a mean
  have g (i) : d*|r i|≤min (step X Z q i) (W i-step X Z q i) := by
    unfold step
    apply le_min <;>linarith [nx i,cap i,mul_le_mul_of_nonneg_left (b i) dp.le,
      mul_le_mul_of_nonneg_right dq (n i),mul_le_mul_of_nonneg_right du (n i)]
  have v : ok W (step X Z q) := by
    refine ⟨fun i => ?_,quota⟩
    have h := le_min_iff.mp ((mul_nonneg dp.le (abs_nonneg _)).trans (g i))
    exact ⟨h.1,sub_nonneg.mp h.2⟩
  have est := move86 s _ _ _ _ best v t dp.le g
  have ub (y : V → ℝ) (u : ∀ i, |y i|≤Z i) : |B A r y|≤B A Z Z := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (b i) (domination ab u i) (abs_nonneg _) (n i)
  have f := (abs_le.mp (ub Z (fun i => (abs_of_nonneg (n i)).le))).1
  have l : Q A r≤Q A Z := by unfold Q;linarith [(abs_le.mp (ub r b)).2]
  have lower : -(2*Q A Z)≤q*B A r Z := by
    unfold Q
    linarith [mul_le_mul_of_nonneg_left f (dp.le.trans dq),
      mul_le_mul_of_nonneg_right (show q≤1 by linarith) (bn ab n n)]
  have up : d^2*Q A r≤d*Q A Z :=
    (mul_le_mul_of_nonneg_left l (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (qn ab n))
  rw [stepB] at est
  rw [k]
  change 2*B A r X≤_
  rw [←sub_le_iff_le_add,le_div_iff₀ dp]
  linarith only [up,est,mul_le_mul_of_nonneg_left lower dp.le,
    mul_le_mul_of_nonneg_left (le_abs_self (B A r X+q*B A r Z)) dp.le]

end AuditXIV
