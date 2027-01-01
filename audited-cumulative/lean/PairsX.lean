import MixX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

def half (W y : V → ℝ) := (∑ i,y i)=1/2 ∧ ∀ i,0≤y i ∧ y i≤W i
def debt (y : V → ℝ) := 1/2-∑ i,y i
def raw (A : V → V → ℝ) (l m : ℝ) (y : V → ℝ) := B A y y-m/4+l*debt y

theorem rawX (s : ∀ i j,A i j=A j i) (x J w : V → ℝ) (l : ℝ)
    (m : ∑ i,x i=1) :
    let y := mix (1/2) (-1) x (J*w)
    debt y=∑ i,J i*w i ∧
    raw A l (B A x x) y=(∑ i,J i*(l-T A x i)*w i)+B A (J*w) (J*w) := by
  have e : debt (mix (1/2) (-1) x (J*w))=∑ i,J i*w i := by
    simp only [debt,mix,Pi.mul_apply,sum_add_distrib,←mul_sum,m];ring
  refine ⟨e,?_⟩
  unfold raw
  rw [mixB s,e,symmetry s x (J*w)]
  have f (i) : J i*(l-T A x i)*w i=l*(J i*w i)-(J*w) i*T A x i := by simp only [Pi.mul_apply];ring
  simp only [f,sum_sub_distrib,←mul_sum,B]
  ring

theorem pairX (s : ∀ i j,A i j=A j i) (x y : V → ℝ) (d e l m : ℝ)
    (xd : debt x=d) (ye : debt y= -e) (p : 0<d) (q : 0<e)
    (hx : ∀ i,0≤x i ∧ x i≤W i) (hy : ∀ i,0≤y i ∧ y i≤W i) :
    let z := mix (e/(d+e)) (d/(d+e)) x y
    half W z ∧ raw A l m x/d+raw A l m y/e=
      (1/d+1/e)*(B A z z-m/4)+B A (y-x) (y-x)/(d+e) := by
  have a : 0<d+e := by positivity
  have b : e/(d+e)+d/(d+e)=1 := by field_simp;ring
  constructor
  · constructor
    · simp only [mix,sum_add_distrib,←mul_sum]
      unfold debt at xd ye
      rw [show ∑ i,x i=1/2-d by linarith,show ∑ i,y i=1/2+e by linarith]
      field_simp;ring
    intro i
    unfold mix
    have u := (hx i).1
    have v := (hy i).1
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left (hx i).2 (div_nonneg q.le a.le),
      mul_le_mul_of_nonneg_left (hy i).2 (div_nonneg p.le a.le),congrArg (fun t => t*W i) b]⟩
  have f : y-x=mix (-1) 1 x y := by funext i;simp [mix];ring
  unfold raw
  rw [xd,ye,mixB s,f,mixB s]
  field_simp
  ring

theorem repairX (x y R : V → ℝ) (d e : ℝ)
    (xd : debt x=d) (ye : debt y= -e) (p : 0<d) (q : 0<e)
    (hx : ∀ i,0≤x i ∧ x i≤W i) (hy : ∀ i,0≤y i ∧ y i≤W i)
    (r : ∀ i,0≤R i ∧ R i≤max 0 (y i-x i)) (m : ∑ i,R i=d+e) :
    let t := e/(d+e)
    let z := mix t (1-t) x y
    half W (mix 1 (t-1) z (y-x-R)) ∧ half W (mix 1 t z (y-x-R)) := by
  let t := e/(d+e)
  have eq : t*(d+e)=e := div_mul_cancel₀ _ (by positivity)
  have u : 0≤t := by unfold t;positivity
  have v : t≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have k (i) : R i≤W i-x i ∧ R i≤y i :=
    ⟨(r i).2.trans (max_le (by linarith [(hx i).2]) (by linarith [(hy i).2])),
     (r i).2.trans (max_le (hy i).1 (by linarith [(hx i).1]))⟩
  have f : mix 1 (t-1) (mix t (1-t) x y) (y-x-R)=mix 1 (1-t) x R := by
    funext i;simp only [mix,Pi.sub_apply];ring
  have g : mix 1 t (mix t (1-t) x y) (y-x-R)=mix 1 (-t) y R := by
    funext i;simp only [mix,Pi.sub_apply];ring
  change half W (mix 1 (t-1) (mix t (1-t) x y) (y-x-R)) ∧ half W (mix 1 t (mix t (1-t) x y) (y-x-R))
  rw [f,g]
  unfold debt at xd ye
  refine ⟨⟨?_,fun i => ?_⟩,⟨?_,fun i => ?_⟩⟩
  · simp only [mix,sum_add_distrib,←mul_sum,m];linarith
  · unfold mix
    constructor <;> nlinarith [(r i).1,(k i).1,(hx i).1]
  · simp only [mix,sum_add_distrib,←mul_sum,m];linarith
  unfold mix
  constructor <;> nlinarith [(r i).1,(k i).2,(hy i).2]

end AuditXII
