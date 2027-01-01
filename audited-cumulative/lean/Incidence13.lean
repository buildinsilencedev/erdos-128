import Rigid13
import Exterior13
import Sharp13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {X C Y y : V → ℝ}

theorem external (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i) (nc : ∀ i,0≤C i)
    (all : ∀ i j,0<X i → 0<Y j → A i j=1)
    (f F : ℝ) (fp : 0<f) (mp : 0<mass X) (cp : 0<mass C)
    (dx : ∀ i,0<X i → T A C i=f) (dc : ∀ i,0<C i → T A X i=F) (z : V) :
    T A C z/mass C+T A X z/mass X≤1 ∧ T A X z*T A Y z=0 := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have bal : mass C*F=mass X*f := by rw [←uniformB nc dc,←uniformB nx dx,symmetry s]
  let R := A z*C
  have n (i) : 0≤R i := mul_nonneg (ab z i) (nc i)
  have r (i) : R i≤C i := mul_le_of_le_one_left (nc i) (by rcases bi z i with h|h <;>simp [h])
  have eq : B A X R=T A C z*F := by
    rw [symmetry s]
    exact uniformB n (fun i h => dc i (h.trans_le (r i)))
  have g (i) : X i*T A R i≤X i*f-(A z i*X i)*f := by
    rcases (nx i).eq_or_lt with x|x
    · simp [←x]
    rcases bi z i with h|h
    · have e : T A R i≤T A C i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (r j) (ab i j)
      simpa [h] using mul_le_mul_of_nonneg_left (e.trans_eq (dx i x)) x.le
    have e : T A R i=0 := by
      refine sum_eq_zero fun j _ => ?_
      rcases bi z j with k|k
      · simp [R,k]
      rcases bi i j with w|w
      · simp [w]
      exact (tf z i j h k w).elim
    simp [e,h]
  have t := sum_le_sum (s:=univ) fun i _ => g i
  rw [sum_sub_distrib,←sum_mul,←sum_mul] at t
  change B A X R≤mass X*f-T A X z*f at t
  rw [eq] at t
  constructor
  · field_simp
    apply le_of_mul_le_mul_left _ fp
    linarith only [mul_le_mul_of_nonneg_left t cp.le,congrArg (fun x => T A C z*x) bal]
  rcases (Tn ab nx z).eq_or_lt with e|e
  · rw [←e,zero_mul]
  rcases (Tn ab ny z).eq_or_lt with h|h
  · rw [←h,mul_zero]
  obtain ⟨i,x,u⟩ := reach nx z e
  obtain ⟨j,y,v⟩ := reach ny z h
  exact (tf z i j ((bi z i).resolve_left u.ne') ((bi z j).resolve_left v.ne') (all i j x y)).elim

theorem regularFace (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j) (diag : ∀ i,A i i=0)
    (nx : ∀ i,0≤X i) (nc : ∀ i,0≤C i) (cap : ∀ i,C i+X i≤W i)
    (z : Q A X=0) (t β : ℝ) (p : 0<t) (u : t<1)
    (quota : mass C+t*mass X=1/2)
    (a : Q A (step C X t)=β) (opt : ∀ y,ok W y → β≤Q A y) :
    ∀ i j,0<X i → 0<X j → T A C i=T A C j := by
  have b (i) : 0≤step C X t i ∧ step C X t i≤W i := by
    unfold step
    exact ⟨add_nonneg (nc i) (mul_nonneg p.le (nx i)),
      by linarith [cap i,mul_le_mul_of_nonneg_right u.le (nx i)]⟩
  have h (i) (x : 0<X i) : 0<step C X t i ∧ step C X t i<W i := by
    unfold step
    exact ⟨add_pos_of_nonneg_of_pos (nc i) (mul_pos p x),
      by linarith [cap i,mul_lt_mul_of_pos_right u x]⟩
  exact fun _ _ => flat s ab diag nx z t ⟨b,by rw [stepMass,quota]⟩
    (fun y g => a.le.trans (opt y g)) h

end AuditXIII
