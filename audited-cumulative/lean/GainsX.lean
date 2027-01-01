import PairsX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

theorem existsR (u : V → ℝ) (g : 0 < ∑ i,u i) :
    ∃ R : V → ℝ,(∀ i,0≤R i ∧ R i≤max 0 (u i)) ∧ ∑ i,R i=∑ i,u i := by
  have h := sum_le_sum (s:=univ) fun i _ => le_max_right (0:ℝ) (u i)
  let a := (∑ i,u i)/(∑ i,max 0 (u i))
  have p := g.trans_le h
  have n : 0≤a := div_nonneg g.le p.le
  have t : a≤1 := (div_le_iff₀ p).mpr (by simpa using h)
  exact ⟨fun i => a*max 0 (u i),fun i => ⟨mul_nonneg n (le_max_left _ _),
    mul_le_of_le_one_left (le_max_left _ _) t⟩,by rw [←mul_sum];exact div_mul_cancel₀ _ p.ne'⟩

theorem gain71 (s : ∀ i j,A i j=A j i) (y r : V → ℝ) (t : ℝ) :
    let lo := mix 1 (t-1) y r
    let hi := mix 1 t y r
    let b := B A y r+(2*t-1)*B A r r/2
    b=B A hi hi/2-B A lo lo/2 ∧
      B A y y/2-min (B A hi hi/2) (B A lo lo/2)=
      -t*(1-t)*B A r r/2+(1-t)*max b 0+t*max (-b) 0 := by
  dsimp only
  rw [mixB s,mixB s]
  constructor
  · ring
  rcases le_total 0 (B A y r+(2*t-1)*B A r r/2) with g|g
  · rw [max_eq_left g,max_eq_right (neg_nonpos.mpr g),min_eq_right (by linarith)]
    ring
  rw [max_eq_right g,max_eq_left (neg_nonneg.mpr g),min_eq_left (by linarith)]
  ring

theorem gain72 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (u R : V → ℝ) (r : ∀ i,0≤R i ∧ R i≤max 0 (u i)) :
    B A u u-B A (u-R) (u-R)=2*B A u R-B A R R ∧
    -2*(∑ i,R i)*(∑ i,max 0 (-u i)) ≤ 2*B A u R-B A R R := by
  constructor
  · have f : u-R=mix 1 (-1) u R := by funext i;simp [mix,sub_eq_add_neg]
    rw [f,mixB s];ring
  have h (i) : -2*(∑ j,R j)*max 0 (-u i) ≤ 2*(u i*T A R i)-R i*T A R i := by
    have z : 0≤T A R i := sum_nonneg fun j _ => mul_nonneg
      (by rcases bi i j with e|e <;>simp [e]) (r j).1
    have b : T A R i≤∑ j,R j := sum_le_sum fun j _ =>
      mul_le_of_le_one_left (r j).1 (by rcases bi i j with e|e <;>simp [e])
    have e : 0≤2*u i+2*max 0 (-u i)-R i := by
      have a := (r i).2
      simp only [max_def] at *
      split_ifs at * <;> linarith
    linarith [mul_nonneg e z,mul_nonneg (sub_nonneg.mpr b) (le_max_left 0 (-u i))]
  have k := sum_le_sum (s:=univ) fun i _ => h i
  simpa only [sum_sub_distrib,←mul_sum,B] using k

theorem net72 (d e q r b z : ℝ) (p : 0<d) (n : 0<e) :
    let t := e/(d+e)
    let w := z*(1/d+1/e)
    let credit := (1-t)*max b 0+t*max (-b) 0
    z/(d+e)*q+2*w*(-t*(1-t)*r/2+credit)=z/(d+e)*(q-r)+2*w*credit := by
  dsimp only
  field_simp
  ring

theorem gain73 (s : ∀ i j,A i j=A j i) (x y z : V → ℝ) (v : half W z)
    (a : B A x x=0) (b : B A y y=0) (m : ∑ i,x i=∑ i,y i)
    (h : ∀ i,0≤x i ∧ 0≤y i ∧ x i+y i≤min (z i) (W i-z i)) :
    let u := mix 1 1 z (x-y)
    let w := mix 1 (-1) z (x-y)
    half W u ∧ half W w ∧
    B A z z/2-min (B A u u/2) (B A w w/2)=B A x y+|B A z (x-y)| := by
  have l (t : ℝ) (p : t=1 ∨ t= -1) : half W (mix 1 t z (x-y)) := by
    constructor
    · simp [mix,sum_add_distrib,←mul_sum,sum_sub_distrib,m,v.1]
    intro i
    obtain ⟨f,g,k⟩ := h i
    obtain ⟨j,o⟩ := le_min_iff.mp k
    simp only [mix,Pi.sub_apply]
    rcases p with e|e <;> rw [e] <;> constructor <;>linarith
  refine ⟨l _ (.inl rfl),l _ (.inr rfl),?_⟩
  have e : B A (x-y) (x-y)= -2*B A x y := by
    rw [show x-y=mix 1 (-1) x y by funext i;simp [mix,sub_eq_add_neg],mixB s,a,b];ring
  rw [mixB s,mixB s,e,min_def,abs_eq_max_neg,max_def]; split_ifs <;> linarith

end AuditXII
