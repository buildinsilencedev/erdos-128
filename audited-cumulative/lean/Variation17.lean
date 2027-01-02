import Wall16
import Width17
noncomputable section
namespace AuditXVII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem cutIdentity (s : ∀ i j,A i j=A j i) (X Y P J M L : V → ℝ)
    (e : X-Y=M-L) :
    B A (P-J) X-B A (P-J) Y+2*Q A (P-J)=
      B A P (M-J)+B A J (L-P)-B A P (L-P)-B A J (M-J) := by
  rw [←bsub16,e,diffQ s,symmetry s (P-J) (M-L),bsub16,bsub16,bsub16,bsub16,bsub16,
    symmetry s (M-L) P,symmetry s (M-L) J,bsub16,bsub16,symmetry s J P]
  unfold Q
  ring

theorem graphT2 (s : ∀ i j,A i j=A j i) (X Y P J M L : V → ℝ) (h p u v a b : ℝ)
    (e : X-Y=M-L) (xo : Q A X=p-a*u) (yo : Q A Y=p+b*v)
    (mx : mass X=h-u) (my : mass Y=h+v)
    (floorX : p+a*(mass (X+(P-J))-h)-(a-b)*max (mass (X+(P-J))-h) 0≤Q A (X+(P-J)))
    (floorY : p+b*(mass (Y-(P-J))-h)-(a-b)*max (h-mass (Y-(P-J))) 0≤Q A (Y-(P-J))) :
    let t := mass (P-J)
    (a-b)*min (min t u) (min v (u+v-t))+
    |B A (P-J) (X+Y)-(a+b)*t+(a-b)*(max (t-u) 0-max (t-v) 0)|≤
    B A P (M-J)+B A J (L-P)-B A P (L-P)-B A J (M-J) := by
  dsimp only
  let t := mass (P-J)
  rw [massAdd16,mx,show h-u+mass (P-J)-h=t-u by unfold t;ring,
    qadd s,xo,symmetry s X (P-J)] at floorX
  rw [massSub16,my,show h-(h+v-mass (P-J))=t-v by unfold t;ring,
    diffQ s,yo,symmetry s Y (P-J)] at floorY
  apply signedT2 u v t (a-b) (B A (P-J) X+Q A (P-J)-a*t+(a-b)*max (t-u) 0)
    (-B A (P-J) Y+Q A (P-J)+b*t+(a-b)*max (t-v) 0)
  · linarith
  · unfold t at *;linarith
  · linarith [cutIdentity s X Y P J M L e]
  rw [badd];unfold t;ring

theorem chordV (u v a b c l t f g r q : ℝ) :
    (v+b*t)*(l-c*u+t*f+t^2*r)+(u-a*t)*(l+c*v+t*g+t^2*q)
      -(u+v+(b-a)*t)*l=
      t*(v*(f-c*a)+u*(g-c*b))+t^2*(b*f-a*g+v*r+u*q)+t^3*(b*r-a*q) := by ring

theorem pressureV (u v a b c l t f g r q E : ℝ)
    (tp : 0<t) (dp : 0<u+v+(b-a)*t)
    (improve : v*(f-c*a)+u*(g-c*b)+t*(b*f-a*g+v*r+u*q)+t^2*(b*r-a*q)<0)
    (value : E=((v+b*t)*(l-c*u+t*f+t^2*r)+(u-a*t)*(l+c*v+t*g+t^2*q))/(u+v+(b-a)*t)) :
    E<l := by
  rw [value,div_lt_iff₀ dp]
  linarith only [chordV u v a b c l t f g r q,mul_neg_of_pos_of_neg tp improve]

theorem equalPressure (u v f g c : ℝ) (pos : f<c)
    (flat : f=g) (tie : v*(c-f)=u*(c-g)) : u=v := by
  rw [←flat] at tie
  exact mul_right_cancel₀ (sub_pos.mpr pos).ne' tie.symm

end AuditXVII
