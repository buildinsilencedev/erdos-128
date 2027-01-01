import Wall16
noncomputable section
namespace AuditXVI
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem cornerW1 (s : ∀ i j,A i j=A j i) (I R y : V → ℝ) (N : ℝ)
    (qi : Q A I=0) (qy : Q A y=0) (see : B A I y=mass I*mass y) (avoid : B A R y=0)
    (quota : mass (I+R+y)=N/2) :
    Q A (I+R+y)=mass I*N/2-(mass I)^2+Q A R-(mass I*mass R-B A I R) := by
  rw [massAdd16,massAdd16] at quota
  rw [qadd s,qadd s,symmetry s (I+R) y,badd,symmetry s y I,symmetry s y R,see,avoid,qi,qy]
  linarith [congrArg (fun z => mass I*z) quota]

theorem reducibleImpossible (N a : ℝ) (p : 0<N) (lo : N/2-a≤2*N/5) (hi : a≤2*N/5) :
    N^2/50<a*N/2-a^2 := by
  nlinarith [mul_nonneg (show 0≤a-N/10 by linarith) (show 0≤2*N/5-a by linarith)]

theorem mixedMinor (a b : ℝ) (nz : b≠0) :
    ¬ ∃ x y : ℝ,a=x^2 ∧ b=2*x*y ∧ (0:ℝ)=y^2 := by
  rintro ⟨x,y,_,eq,e⟩
  have : y=0 := by nlinarith
  simp [this,nz] at eq

def diag16 (P : V → Prop) [DecidablePred P] (i : V) : ℝ :=
  if P i then -1/50-1/2 else -1/50

omit [Fintype V] in
theorem sameDiagonal (P R : V → Prop) [DecidablePred P] [DecidablePred R]
    (one : ∃ i,P i) (other : ∃ j,¬P j) (c : ℝ)
    (prop : ∀ i,diag16 P i=c*diag16 R i) : c=1 ∧ ∀ i,P i ↔ R i := by
  obtain ⟨i,hi⟩ := one
  obtain ⟨j,hj⟩ := other
  have u := prop i
  have v := prop j
  simp only [diag16,hi,↓reduceIte] at u
  simp only [diag16,hj,↓reduceIte] at v
  have e : c=1 := by
    split at u <;> split at v <;> linarith
  refine ⟨e,fun k => ?_⟩
  have h := prop k
  simp only [diag16,e,one_mul] at h
  split at h <;> split at h <;> first | tauto | norm_num at h

theorem strictTransfer (s : ∀ i j,A i j=A j i) (x r : V → ℝ) (t : ℝ)
    (pos : 0<t) (conc : Q A r≤0)
    (escape : Q A x<Q A (step x r t)) : 0<B A r x := by
  rw [stepQ s] at escape
  apply pos_of_mul_pos_right _ pos.le
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) conc]

theorem cornerVariation (s : ∀ i j,A i j=A j i) (x r : V → ℝ) (N l d f t : ℝ)
    (base : Q A x=N^2/50) (price : B A r x=l/2+f*(d-l)) :
    Q A (step x r t)-(N+t)^2/50=
      t*(l/2-N/25+f*(d-l))+t^2*(Q A r-1/50) := by
  rw [stepQ s,base,price]
  ring

theorem rightExit (N l d f t q : ℝ) (pay : 2*N/25<l) (flag : f=0 ∨ f=1)
    (side : t<0) (conc : q≤0) (fail : 0<t*(l/2-N/25+f*(d-l))+t^2*q) :
    f=1 ∧ d<l/2+N/25 := by
  have h : l/2-N/25+f*(d-l)<0 := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg side.le h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) conc]
  rcases flag with e|e
  · rw [e] at h;linarith
  rw [e] at h
  exact ⟨e,by linarith⟩

theorem leftExit (N l d f t q : ℝ) (flag : f=0 ∨ f=1)
    (side : 0<t) (conc : q≤0) (fail : 0<t*(l/2-N/25+f*(d-l))+t^2*q) :
    f=0 ∨ l/2+N/25<d := by
  rcases flag with e|e
  · exact Or.inl e
  right
  rw [e] at fail
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos side.le (show l/2-N/25+1*(d-l)≤0 by linarith),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) conc]

end AuditXVI
