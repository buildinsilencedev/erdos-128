import Chord13
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def rate (m u v a : ℝ) := v*(1/2-u-a)/(m*(1/2+v-a))

theorem balance92 (l j m a b G : ℝ) (p : 0<l+j) :
    l*j/(l+j)*(m*a)-G=(j*(l*b-G)+l*(j*(m*a-b)-G))/(l+j) := by
  field_simp
  ring

theorem selectors92 (s : ∀ i j,A i j=A j i) (C X Y : V → ℝ)
    (u v M m a l L b β : ℝ) (mp : 0<M) (mn : 0<m)
    (ap : 0<1/2+v-a) (md : M=m+u+v)
    (ch : Q A (C+X)=L+v*l) (cl : Q A (C+Y)=L-u*l)
    (bb : b=M*l-B A X C-Q A X) :
    let j := u/M
    j*(m*a-b)-(β-L)=j*(m*a-B A X Y)+j*(1-j)*Q A X+
      Q A (step (C+Y) X j)-β ∧
    rate m u v a*b-(β-L)=v*b*(u+v)*(1/2-u-m-a)/(m*M*(1/2+v-a))+
      v/M*(1-v/M)*Q A X+Q A (step (C+X) X (-v/M))-β := by
  obtain ⟨r,t⟩ := trials78 s C X Y u v M l L b mp ch cl bb
  dsimp only
  constructor
  · linarith only [t]
  have e : rate m u v a*b-v/M*b=v*b*(u+v)*(1/2-u-m-a)/(m*M*(1/2+v-a)) := by
    unfold rate
    generalize ha : 1/2+v-a = z at ap ⊢
    field_simp
    rw [md,←ha]
    ring
  linarith only [r,e]

theorem neighborhood94 (s : ∀ i j,A i j=A j i) (I R : V → ℝ)
    (u v m a i l L b β E : ℝ) (mn : 0<m)
    (ap : 0<1/2+v-a) (ip : 0<1/2+v-i)
    (ch : Q A (I+R)=L+v*l) (cl : L-u*l=m*l-b+E) :
    let τ := v/(1/2+v-i)
    (1/2+v-i)*(Q A (step I R (1-τ))-β)+v*(1-τ)*Q A R+v*E=
      (1/2+v-a)*(rate m u v a*b-(β-L))+v*(1/2-u-m-a)*(l-b/m)+
      (a-i)*(v*l-(β-L))+v*Q A I := by
  dsimp only
  rw [qadd s,symmetry s I R] at ch
  rw [stepQ s,show B A R I=L+v*l-Q A I-Q A R by linarith,
    show E=L-u*l-m*l+b by linarith]
  unfold rate
  generalize ha : 1/2+v-a = z at ap ⊢
  generalize hi : 1/2+v-i = w at ip ⊢
  field_simp
  rw [←ha,←hi]
  ring

theorem split92 (l j A₀ A₁ g Δ : ℝ) (gp : 0<g) (lp : 0<l) (jp : 0<j)
    (a : 0≤A₀) (b : 0≤A₁) (h : Δ=(j*A₀+l*A₁)/(l+j))
    (r : g*l≤j) (t : g*j≤l) (gl : g≤1) :
    0≤Δ ∧ A₀≤2*Δ/g ∧ A₁≤2*Δ/g := by
  have p := add_pos lp jp
  have n : 0≤Δ := by rw [h];positivity
  have e := (eq_div_iff p.ne').mp h
  refine ⟨n,(le_div_iff₀ gp).mpr ?_,(le_div_iff₀ gp).mpr ?_⟩
  · apply le_of_mul_le_mul_right _ p
    linarith only [e,mul_le_mul_of_nonneg_right r a,
      mul_le_mul_of_nonneg_right gl (mul_nonneg jp.le a),mul_nonneg lp.le b]
  apply le_of_mul_le_mul_right _ p
  linarith only [e,mul_le_mul_of_nonneg_right t b,
    mul_le_mul_of_nonneg_right gl (mul_nonneg lp.le b),mul_nonneg jp.le a]

end AuditXIV
