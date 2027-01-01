import Wall16
import Reserve16
noncomputable section
namespace AuditXVI
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem componentW7 (L M u q a b : ℝ) (lp : 0<L) (mn : 0≤M) (ml : M≤L)
    (u0 : 0≤u) (u1 : u≤1) (pair : a+b=q) (cap : q≤L*M) :
    let r := (L-M)/L
    min (r*u*a) (r*(1-u)*b)≤r*u*(1-u)*q ∧
    r*u*(1-u)*q≤u*(1-u)*M*(L-M) ∧ u*(1-u)*M*(L-M)≤(L+M)^2/32 := by
  dsimp only
  have h := sub_nonneg.mpr ml
  have v := sub_nonneg.mpr u1
  constructor
  · rw [←pair]
    have mix (x y : ℝ) : min x y≤(1-u)*x+u*y := by
      linarith [mul_le_mul_of_nonneg_left (min_le_left x y) v,
        mul_le_mul_of_nonneg_left (min_le_right x y) u0]
    exact (mix _ _).trans (by apply le_of_eq;ring)
  constructor
  · exact (mul_le_mul_of_nonneg_left cap
      (mul_nonneg (mul_nonneg (div_nonneg h lp.le) u0) v)).trans (by field_simp;exact le_of_eq (by ring))
  have e : u*(1-u)≤1/4 := by nlinarith [sq_nonneg (2*u-1)]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e mn) h,sq_nonneg (L-3*M)]

def profit16 (A : V → V → ℝ) (d k : V → ℝ) := B A d k-Q A d-Q A k

theorem signedCut (s : ∀ i j,A i j=A j i) (d k e f : V → ℝ) (u v ρ : ℝ)
    (whole : profit16 A (d+e) (k+f)=ρ*(u+v))
    (one : profit16 A d k≤ρ*u) (two : profit16 A e f≤ρ*v) :
    0≤B A d f+B A k e-B A d e-B A k f ∧
    (B A d f+B A k e-B A d e-B A k f=0 → profit16 A d k=ρ*u ∧ profit16 A e f=ρ*v) := by
  unfold profit16 at *
  rw [qadd s,qadd s,badd,symmetry s (d+e) k,symmetry s (d+e) f,badd,badd,
    symmetry s k d,symmetry s f e,symmetry s f d] at whole
  constructor
  · linarith
  intro h
  constructor <;> linarith

theorem repairR2 (s : ∀ i j,A i j=A j i) (y d k : V → ℝ) (l u g a b : ℝ)
    (ad : a=l*mass d-B A d y) (bk : b=B A k y-l*mass k)
    (gain : g=profit16 A d k-a-b) (quota : u*mass d=mass k) :
    Q A y-Q A (step (y+k) d (-u))=u*g+(1-u)*u*Q A d-(1-u)*(b+Q A k) := by
  rw [stepQ s,qadd s,symmetry s y k,badd,gain,ad,bk,←quota]
  unfold profit16
  ring

theorem subreserveC3 (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (y d k : V → ℝ) (l u g a b : ℝ) (u0 : 0<u) (u1 : u<1)
    (ad : a=l*mass d-B A d y) (bk : b=B A k y-l*mass k)
    (gain : g=profit16 A d k-a-b) (quota : u*mass d=mass k)
    (best : ∀ z,ok W z → Q A y≤Q A z) (hy : ok W y)
    (don : ∀ i,0≤d i ∧ d i≤y i) (rec : ∀ i,0≤k i ∧ k i≤W i-y i)
    (mp : 0<mass d) :
    u*g+(1-u)*u*Q A d+4*(min u (1-u))^2*(Q A d)^3/(mass d)^4≤(1-u)*(b+Q A k) := by
  let w := min u (1-u)
  have wp : 0<w := lt_min u0 (sub_pos.mpr u1)
  let x := step (0 : V → ℝ) d w
  let z := step (y+k) d (-u)
  have bx (i : V) : 0≤x i ∧ x i≤min (z i) (W i-z i) := by
    have p := (don i).1
    unfold x z step
    simp only [Pi.zero_apply,zero_add,Pi.add_apply,le_min_iff]
    refine ⟨mul_nonneg wp.le p,?_,?_⟩
    · linarith [(don i).2,(rec i).1,mul_le_mul_of_nonneg_right (show w≤1-u from min_le_right _ _) p]
    linarith [(rec i).2,mul_le_mul_of_nonneg_right (show w≤u from min_le_left _ _) p]
  have hz : ok W z := by
    constructor
    · intro i
      have v := (bx i).1.trans (bx i).2
      exact ⟨v.trans (min_le_left _ _),sub_nonneg.mp (v.trans (min_le_right _ _))⟩
    unfold z
    rw [stepMass,massAdd16,hy.2,←quota];ring
  have m : mass x=w*mass d := by unfold x;rw [stepMass];simp [mass]
  have q : Q A x=w^2*Q A d := by unfold x;rw [stepQ s];simp [Q,B,T]
  have mx : 0<mass x := m.symm ▸ mul_pos wp mp
  have nn := qn a0 (x:=x) (fun i => (bx i).1)
  have e := reserveExcess s diag a0 a1 tri x z (fun i => (bx i).1) mx hz
    (fun i => (bx i).2) (Q A y) best 1 (sub_le_self _ (by positivity))
  rw [q,m,one_pow,div_one] at e
  have pay : 4*(w^2*Q A d)^3/(w*mass d)^4=4*w^2*(Q A d)^3/(mass d)^4 := by field_simp
  rw [pay] at e
  change u*g+(1-u)*u*Q A d+4*w^2*(Q A d)^3/(mass d)^4≤_
  unfold z at e
  linarith [repairR2 s y d k l u g a b ad bk gain quota]
theorem repairReverse (s : ∀ i j,A i j=A j i) (y d k : V → ℝ) (l u g a b : ℝ)
    (ad : a=B A d y-l*mass d) (bk : b=l*mass k-B A k y)
    (gain : g=profit16 A d k-a-b) (quota : u*mass d=mass k) :
    Q A y-Q A (step (y-k) d u)=u*g+(1-u)*u*Q A d-(1-u)*(b+Q A k) := by
  rw [stepQ s,diffQ s,symmetry s y k,bsub16,gain,ad,bk,←quota]
  unfold profit16
  ring

theorem receiverC3 (s : ∀ i j,A i j=A j i) (diag : ∀ i,A i i=0)
    (a0 : ∀ i j,0≤A i j) (a1 : ∀ i j,A i j≤1) (tri : ∀ i j k,A i j*A j k*A i k=0)
    (y d k : V → ℝ) (l u g a b : ℝ) (u0 : 0<u) (u1 : u<1)
    (ad : a=B A d y-l*mass d) (bk : b=l*mass k-B A k y)
    (gain : g=profit16 A d k-a-b) (quota : u*mass d=mass k)
    (best : ∀ z,ok W z → Q A y≤Q A z) (hy : ok W y)
    (don : ∀ i,0≤d i ∧ d i≤W i-y i) (rec : ∀ i,0≤k i ∧ k i≤y i)
    (mp : 0<mass d) :
    u*g+(1-u)*u*Q A d+4*(min u (1-u))^2*(Q A d)^3/(mass d)^4≤(1-u)*(b+Q A k) := by
  let w := min u (1-u)
  have wp : 0<w := lt_min u0 (sub_pos.mpr u1)
  let x := step (0 : V → ℝ) d w
  let z := step (y-k) d u
  have bx (i : V) : 0≤x i ∧ x i≤min (z i) (W i-z i) := by
    have p := (don i).1
    unfold x z step
    simp only [Pi.zero_apply,zero_add,Pi.sub_apply,le_min_iff]
    refine ⟨mul_nonneg wp.le p,?_,?_⟩
    · linarith [(rec i).2,mul_le_mul_of_nonneg_right (show w≤u from min_le_left _ _) p]
    linarith [(don i).2,(rec i).1,mul_le_mul_of_nonneg_right (show w≤1-u from min_le_right _ _) p]
  have hz : ok W z := by
    constructor
    · intro i
      have v := (bx i).1.trans (bx i).2
      exact ⟨v.trans (min_le_left _ _),sub_nonneg.mp (v.trans (min_le_right _ _))⟩
    unfold z
    rw [stepMass,massSub16,hy.2,←quota];ring
  have m : mass x=w*mass d := by unfold x;rw [stepMass];simp [mass]
  have q : Q A x=w^2*Q A d := by unfold x;rw [stepQ s];simp [Q,B,T]
  have mx : 0<mass x := m.symm ▸ mul_pos wp mp
  have nn := qn a0 (x:=x) (fun i => (bx i).1)
  have e := reserveExcess s diag a0 a1 tri x z (fun i => (bx i).1) mx hz
    (fun i => (bx i).2) (Q A y) best 1 (sub_le_self _ (by positivity))
  rw [q,m,one_pow,div_one] at e
  have pay : 4*(w^2*Q A d)^3/(w*mass d)^4=4*w^2*(Q A d)^3/(mass d)^4 := by field_simp
  rw [pay] at e
  change u*g+(1-u)*u*Q A d+4*w^2*(Q A d)^3/(mass d)^4≤_
  unfold z at e
  linarith [repairReverse s y d k l u g a b ad bk gain quota]

end AuditXVI
