import Joint13
noncomputable section
namespace AuditXVI
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem bsub16 (A : V → V → ℝ) (x y z : V → ℝ) : B A x (y-z)=B A x y-B A x z := by
  rw [show y-z=step y z (-1) by funext i;simp [step,sub_eq_add_neg],stepB];ring

theorem massAdd16 (x y : V → ℝ) : mass (x+y)=mass x+mass y := by simp [mass,sum_add_distrib]
theorem massSub16 (x y : V → ℝ) : mass (x-y)=mass x-mass y := by simp [mass,sum_sub_distrib]

def face16 (F Z : V → ℝ) (t : ℝ) (x : V → ℝ) :=
  ∃ z : V → ℝ,(∀ i,0≤z i ∧ z i≤Z i) ∧ mass z=t ∧ x=F+z

theorem escape16 (F Z H D K z : V → ℝ) (t : ℝ)
    (part : W=F+Z+H) (dis : ∀ i,F i*Z i=0 ∧ F i*H i=0 ∧ Z i*H i=0)
    (b : ∀ i,0≤D i ∧ D i≤F i) (k : ∀ i,0≤K i ∧ K i≤H i)
    (c : ∀ i,0≤z i ∧ z i≤Z i)
    (quota : mass F+t=1/2) (fill : mass z=t+mass D-mass K)
    (move : 0<mass D+mass K) :
    ok W (F-D+K+z) ∧ ¬face16 F Z t (F-D+K+z) := by
  constructor
  · constructor
    · intro i
      rw [part]
      simp only [Pi.add_apply,Pi.sub_apply]
      constructor <;> linarith [(b i).1,(b i).2,(k i).1,(k i).2,(c i).1,(c i).2]
    rw [massAdd16,massAdd16,massSub16];linarith
  rintro ⟨y,hy,_,eq⟩
  have e (i : V) : D i+K i=0 := by
    have h := congrFun eq i
    simp only [Pi.add_apply,Pi.sub_apply] at h
    obtain ⟨fz,fh,zh⟩ := dis i
    by_cases a : F i=0
    · by_cases u : H i=0
      · linarith [(b i).1,(b i).2,(k i).1,(k i).2]
      have v := (mul_eq_zero.mp zh).resolve_right u
      linarith [(b i).1,(b i).2,(c i).1,(hy i).2,(k i).1]
    have v := (mul_eq_zero.mp fz).resolve_left a
    have u := (mul_eq_zero.mp fh).resolve_left a
    linarith [(k i).1,(k i).2,(c i).2,(hy i).1,(b i).1]
  unfold mass at move
  simp only [←sum_add_distrib,e,sum_const_zero,lt_self_iff_false] at move

theorem quotaW3 (s : ∀ i j,A i j=A j i) (F D K z : V → ℝ) (t l dI : ℝ)
    (free : Q A z=0) (price : B A z F=l*mass z)
    (rows : B A z D=dI*mass z) (fill : mass z=t+mass D-mass K) :
    Q A (F-D+K+z)-(Q A F+t*l)=
     B A F K+Q A K-B A D F-B A D K+Q A D+l*(mass D-mass K)-mass z*dI+B A z K := by
  rw [qadd s,qadd s,diffQ s,symmetry s (F-D) K,symmetry s (F-D+K) z,badd,
    bsub16,bsub16,symmetry s K F,symmetry s K D,symmetry s F D,free,price,rows,fill]
  ring

theorem strictW3 (s : ∀ i j,A i j=A j i) (F Z H D K z : V → ℝ) (t l dI : ℝ)
    (part : W=F+Z+H) (dis : ∀ i,F i*Z i=0 ∧ F i*H i=0 ∧ Z i*H i=0)
    (b : ∀ i,0≤D i ∧ D i≤F i) (k : ∀ i,0≤K i ∧ K i≤H i)
    (c : ∀ i,0≤z i ∧ z i≤Z i)
    (quota : mass F+t=1/2) (fill : mass z=t+mass D-mass K)
    (move : 0<mass D+mass K)
    (free : Q A z=0) (price : B A z F=l*mass z)
    (rows : B A z D=dI*mass z)
    (wall : ∀ x,ok W x → Q A x≤Q A F+t*l → face16 F Z t x) :
    0<B A F K+Q A K-B A D F-B A D K+Q A D+l*(mass D-mass K)-mass z*dI+B A z K := by
  obtain ⟨okx,esc⟩ := escape16 F Z H D K z t part dis b k c quota fill move
  rw [←quotaW3 s F D K z t l dI free price rows fill]
  exact sub_pos.mpr (lt_of_not_ge fun h => esc (wall _ okx h))

theorem directedW10 (s : ∀ i j,A i j=A j i) (F D J z : V → ℝ) (t l Z : ℝ)
    (free : Q A z=0) (price : B A z F=l*mass z)
    (rows : B A z D=mass D*mass z) (fill : mass z=t+mass D-mass J)
    (ind : Q A D=0) (strict : Q A F+t*l<Q A (F-D+J+z)) :
    B A D J-(l*mass D-B A D F-Z*mass D)-(B A F J-l*mass J)
      <mass D*(Z-mass z)+Q A J+B A z J ∧
    B A D F+B A D J<B A F J-l*mass J+mass D*(l-mass z)+Q A J+B A z J := by
  have h := quotaW3 s F D J z t l (mass D) free price rows fill
  constructor <;> linarith

theorem bottomW13 (s : ∀ i j,A i j=A j i) (I R J Z : V → ℝ) (t : ℝ)
    (a : Q A I=0) (b : Q A J=0) (c : Q A Z=0) (d : B A R Z=0)
    (quota : mass (I+R)+t=1/2) (fill : mass J=mass I-(mass Z-t))
    (H : V → ℝ) (part : W=I+R+Z+H)
    (dis : ∀ i,(I+R) i*Z i=0 ∧ (I+R) i*H i=0 ∧ Z i*H i=0)
    (bI : ∀ i,0≤I i ∧ I i≤(I+R) i) (bJ : ∀ i,0≤J i ∧ J i≤H i)
    (bZ : ∀ i,0≤Z i) (nontriv : 0<mass I+mass J)
    (wall : ∀ x,ok W x → Q A x≤Q A (I+R)+t*mass I → face16 (I+R) Z t x) :
    B A I R+mass I*t<B A J R+B A J Z := by
  obtain ⟨okx,esc⟩ := escape16 (I+R) Z H I J Z t part dis bI bJ (fun i => ⟨bZ i,le_rfl⟩)
    quota (by linarith) nontriv
  have h : Q A (I+R)+t*mass I<Q A (I+R-I+J+Z) := lt_of_not_ge fun h => esc (wall _ okx h)
  rw [add_sub_cancel_left,add_right_comm R J Z] at h
  rw [qadd s,qadd s,qadd s,symmetry s (R+Z) J,badd] at h
  linarith

theorem hinge16 (x f : V → ℝ) (c : ℝ)
    (hx : ∀ i,0≤x i)
    (test : ∀ y : V → ℝ,(∀ i,0≤y i ∧ y i≤x i) → ∑ i,y i*f i<c) :
    ∑ i,x i*max (f i) 0<c := by
  let y := fun i => if 0≤f i then x i else 0
  have e : ∑ i,x i*max (f i) 0=∑ i,y i*f i := by
    apply sum_congr rfl
    intro i _
    unfold y
    split
    · rename_i h;rw [max_eq_left h]
    rename_i h;rw [max_eq_right (le_of_not_ge h),zero_mul,mul_zero]
  rw [e]
  apply test
  intro i
  unfold y
  split <;> simp [hx]

theorem supportedW8 (I J U F : V → ℝ) (l : ℝ) (hx : ∀ i,0≤I i)
    (test : ∀ y : V → ℝ,(∀ i,0≤y i ∧ y i≤I i) →
      B A y J-(l*mass y-B A y U)-(B A J F-l*mass J)<0) :
    ∑ i,I i*max (T A J i+T A U i-l) 0<B A J F-l*mass J := by
  apply hinge16 I (fun i => T A J i+T A U i-l) _ hx
  intro y hy
  have e := test y hy
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←sum_mul]
  unfold B mass at *
  linarith

theorem supportedW9 (s : ∀ i j,A i j=A j i) (I Vh R : V → ℝ) (z : ℝ) (hx : ∀ i,0≤Vh i)
    (test : ∀ y : V → ℝ,(∀ i,0≤y i ∧ y i≤Vh i) →
      B A I y-(mass I*(mass I-z)-B A I R)-(B A y (I+R)-mass I*mass y)<0) :
    ∑ i,Vh i*max (mass I-T A R i) 0<mass I*(mass I-z)-B A I R := by
  apply hinge16 Vh (fun i => mass I-T A R i) _ hx
  intro y hy
  have e := test y hy
  rw [badd,symmetry s I y] at e
  simp only [mul_sub,sum_sub_distrib,←sum_mul]
  unfold B mass at *
  linarith

theorem fullSwitch16 (s : ∀ i j,A i j=A j i) (U D J : V → ℝ) (l : ℝ)
    (d : Q A D=0) (j : Q A J=0)
    (strict : Q A U-l*mass U<Q A (U-D+J)-l*mass (U-D+J)) :
    B A D J-(l*mass D-B A D U)-(B A J U-l*mass J)<0 := by
  rw [massAdd16,massSub16,qadd s,diffQ s,symmetry s (U-D) J,bsub16,
    symmetry s J D,symmetry s U D] at strict
  linarith

end AuditXVI
