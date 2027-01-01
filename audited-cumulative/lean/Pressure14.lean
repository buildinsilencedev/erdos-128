import Anchor14
import Exterior14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem donorCap (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {S : V → ℝ} (mw : mass W=1) (v : ok W S) (pos : 0<Q A S)
    (best : ∀ y,ok W y → Q A S≤Q A y) {i : V} (p : 0<S i) : T A S i≤1/4 := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have dg (i) : A i i=0 := (bi i i).resolve_right fun h => tf i i i h h h
  have u : ok W (W-S) := by
    refine ⟨fun j => ⟨sub_nonneg.mpr (v.1 j).2,sub_le_self _ (v.1 j).1⟩,?_⟩
    rw [show mass (W-S)=mass W-mass S by simp [mass,sum_sub_distrib],mw,v.2];ring
  by_contra! h
  have z (j k) : (W-S) j*(A j k*(W-S) k)=0 := by
    rcases (u.1 j).1.eq_or_lt with a|a
    · rw [←a,zero_mul]
    rcases (u.1 k).1.eq_or_lt with b|b
    · rw [←b,mul_zero,mul_zero]
    rcases bi j k with e|e
    · simp [e]
    have f (j) (a : 0<(W-S) j) := donor s ab dg v best p (sub_pos.mp a)
    linarith [f j a,f k b,edgeDeg bi tf (fun i => (v.1 i).1) e,v.2]
  have g : Q A (W-S)=0 := by simp only [Q,B,T,mul_sum,z,sum_const_zero,zero_div]
  linarith [best _ u]

theorem pressureScalar (β F q r d : ℝ) (bp : 0<β) (cap : β≤1/20)
    (fn : 0≤F) (rn : 0≤r) (lo : r≤2*q) (hi : q≤r) (du : d≤1)
    (neg : d<0 → q+4*β*(-d+d^2)≤F)
    (trial : 0≤d → d≤4*r → 0<r → q/r*((2*r-d)/2+d^2)-d^2/4≤F) :
    let G := F-4*β*(2*r-d)
    2*β*d^2≤G ∧ 2*r≤|d|+20*G := by
  dsimp only
  rcases lt_or_ge d 0 with e|e
  · rw [abs_of_neg e]
    constructor <;>linarith only [neg e,lo,mul_le_mul_of_nonneg_right cap rn,
      mul_nonneg bp.le (sq_nonneg d),rn,e]
  rw [abs_of_nonneg e]
  have done (k : 2*β*d^2≤F-4*β*(2*r-d)) (a : 2*r≤d) :
      2*β*d^2≤F-4*β*(2*r-d) ∧ 2*r≤d+20*(F-4*β*(2*r-d)) :=
    ⟨k,by linarith [mul_nonneg bp.le (sq_nonneg d)]⟩
  by_cases l : d≤4*r ∧ 0<r
  · have b := trial e l.1 l.2
    have m : 1/2≤q/r := (le_div_iff₀ l.2).mpr (by linarith)
    have n : q/r≤1 := (div_le_iff₀ l.2).mpr (by linarith)
    have w := mul_le_mul_of_nonneg_right m (sq_nonneg d)
    rcases le_total d (2*r) with h|h
    · have f := mul_le_mul_of_nonneg_right m (sub_nonneg.mpr h)
      have g := mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr h)
      constructor <;>linarith only [b,w,f,g,sq_nonneg d,h,mul_le_mul_of_nonneg_right cap (sq_nonneg d)]
    apply done _ h
    have z : (2*r-d)/2+d^2/4≤F := by
      linarith only [b,w,mul_le_mul_of_nonpos_right n (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left z bp.le,mul_le_mul_of_nonneg_right cap fn,fn]
  have h : 4*r≤d := by by_contra! t; exact l ⟨t.le,by linarith⟩
  apply done _ (by linarith)
  have k : 2*d^2≤4*(d-2*r) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left k bp.le,fn]

theorem restorationP5 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (R D K : V → ℝ) (nr : ∀ i,0≤R i) (nd : ∀ i,0≤D i) (nk : ∀ i,0≤K i)
    (cap : ∀ i,R i+D i+K i≤W i)
    (dc : ∀ i,0<D i → T A (R+D) i≤1/4)
    (best : ∀ y,ok W y → Q A (R+D)≤Q A y)
    (d r : ℝ) (md : mass (R+K)=1/2-d) (mr : B A D (R+D)=r)
    (dn : 0≤d) (du : d≤4*r) (rp : 0<r) :
    (Q A D+B A D R)/r*((2*r-d)/2+d^2)-d^2/4≤B A R K+Q A K := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  let Z := weight D (T A (R+D))
  have z (i) : 0≤Z i ∧ Z i≤D i/4 := by
    refine ⟨mul_nonneg (nd i) (Tn ab (fun j => add_nonneg (nr j) (nd j)) i),?_⟩
    rcases (nd i).eq_or_lt with h|h
    · simp [Z,weight,←h]
    exact (mul_le_mul_of_nonneg_left (dc i h) h.le).trans_eq (by ring)
  have nz (i) := (z i).1
  have mz : mass Z=r := mr
  have m (i) : 0≤(R+K) i := add_nonneg (nr i) (nk i)
  have a := charge (d:=T A (R+K)) (f:=T A (R+K)) s nd nd bi (mass (R+K))
    (fun _ _ => edgeDeg bi tf m)
  have b : B A (weight D (T A (R+K))) R≤mass (R+K)*B A D R := by
    simp only [B,weight,mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (degreeCap bi m i) (mul_nonneg (nd i) (Tn ab nr i))]
  have c : B A Z (R+K)≤(Q A D+B A D R)*(1/2-d) := by
    rw [←md]
    have t : B A Z (R+K)=B A (weight D (T A (R+K))) R+B A (weight D (T A (R+K))) D := by
      simp only [B,Z,weight,Tadd,←sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    unfold Q
    linarith only [t,a,b]
  have e : ok W (step (R+K) Z (d/r)) := by
    refine ⟨fun i => ?_,by rw [stepMass,md,mz,div_mul_cancel₀ _ rp.ne'];ring⟩
    refine ⟨add_nonneg (m i) (mul_nonneg (by positivity) (nz i)),?_⟩
    simp only [step,Pi.add_apply]
    have l : d/r≤4 := (div_le_iff₀ rp).mpr du
    linarith [cap i,(z i).2,mul_le_mul_of_nonneg_right l (nz i)]
  have g := best _ e
  rw [stepQ s,qadd s,qadd s,symmetry s R D] at g
  have h := weightedMantel s bi tf nz
  rw [mz] at h
  have t : (Q A D+B A D R)/r*((2*r-d)/2+d^2)-d^2/4=
      Q A D+B A D R-d/r*((Q A D+B A D R)*(1/2-d))-(d/r)^2*(r^2/4) := by field_simp;ring
  rw [t]
  linarith only [g,mul_le_mul_of_nonneg_left c (div_nonneg dn rp.le),
    mul_le_mul_of_nonneg_left h (sq_nonneg (d/r))]

end AuditXIV
