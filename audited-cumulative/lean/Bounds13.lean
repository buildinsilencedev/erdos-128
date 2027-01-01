import Cube
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000

def den (m u v a : ℝ) := (u+v)*(m*(1/2-a)+v*(1/2-u-a))

theorem last81 (m u v a : ℝ) (mp : 0<m) (up : 0<u) (vp : 0<v)
    (cap : m≤1/2-v) (an : 0≤a) (small : a<1/2-u) :
    u*v*m*a*(1/2-u-a)/den m u v a ≤ 1/132 := by
  have l : 0<1/2-u-a := by linarith
  have g : 0<1/2-a := by linarith
  have q := cube82 (2*a) (2*u) (2*v) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have n : 0<1/2-v := by linarith
  have k : 132*(u*v*(1/2-v)*a*(1/2-u-a)) ≤ den (1/2-v) u v a := by
    unfold den
    linarith only [q]
  apply (div_le_iff₀ (show 0<den m u v a by unfold den;positivity)).mpr
  apply le_of_mul_le_mul_left _ n
  have t := mul_nonneg (sub_nonneg.mpr cap) (mul_nonneg (mul_nonneg
    (add_pos up vp).le vp.le) l.le)
  unfold den at *
  linarith only [t,mul_le_mul_of_nonneg_left k mp.le]

theorem lines81 (m u v a B P e l C E R : ℝ) (mn : 0≤m) (up : 0<u) (vp : 0<v)
    (_an : 0≤a) (cn : 0≤C) (en : 0≤E) (rn : 0≤R)
    (b : B≤m*l) (p : P≤m*a) (pos : 0<e)
    (hi : e*(m+u+v)≤v*B)
    (lo : e*(m+u+v)≤u*(P-B)-E)
    (third : e*(1/2+v-a)≤v*((1/2-u-m-a)*l+B-C)-R)
    (ah : a<1/2) :
    0<m ∧ 0<B ∧ B<P ∧ 0<l ∧ a<1/2-u ∧
    e≤u*v*(1/2-u-a)*P/den m u v a ∧
    u*v*(1/2-u-a)*P/den m u v a≤u*v*m*a*(1/2-u-a)/den m u v a ∧
    (e=u*v*m*a*(1/2-u-a)/den m u v a →
      P=m*a ∧ E=0 ∧ 1/2-u-m≤a ∧ C=0 ∧ R=0 ∧ e*(m+u+v)=u*(P-B)) := by
  have h : 0<e*(m+u+v) := by positivity
  have bp := pos_of_mul_pos_right (h.trans_le hi) vp.le
  have pb : B<P := sub_pos.mp (pos_of_mul_pos_right (show 0<u*(P-B) by linarith) up.le)
  have lp := pos_of_mul_pos_right (bp.trans_le b) mn
  have mp := pos_of_mul_pos_left (bp.trans_le b) lp.le
  have small : a<1/2-u := by
    have z : 0<(1/2-u-a)*l := by
      apply pos_of_mul_pos_right _ vp.le
      linarith only [third,mul_pos pos (show 0<1/2+v-a by linarith),
        mul_le_mul_of_nonneg_left b vp.le,mul_nonneg vp.le cn,rn]
    exact sub_pos.mp (pos_of_mul_pos_left z lp.le)
  have q : 0<1/2-u-a := by linarith
  have d : 0<den m u v a := by
    unfold den
    have g : 0<1/2-a := by linarith
    positivity
  let G := v*(1/2-u-a)*B-e*m*(1/2+v-a)
  let F := u*(P-B)-e*(m+u+v)
  have fp : E≤F := by unfold F;linarith
  have left (k : 1/2-u-m≤a) : v*m*C+m*R≤G := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_left third mp.le,
      mul_nonneg (mul_nonneg vp.le (sub_nonneg.mpr k)) (sub_nonneg.mpr b)]
  have right (k : a<1/2-u-m) : 0<G := by
    unfold G
    linarith only [mul_le_mul_of_nonneg_left hi q.le,
      mul_pos (mul_pos pos (add_pos up vp)) (sub_pos.mpr k)]
  have gp : 0≤G := by
    rcases le_or_gt (1/2-u-m) a with k|k
    · exact (show 0≤v*m*C+m*R by positivity).trans (left k)
    exact (right k).le
  have id : u*v*(1/2-u-a)*P-e*den m u v a=u*G+v*(1/2-u-a)*F := by unfold den G F;ring
  have t := mul_nonneg up.le gp
  have w := mul_nonneg (mul_pos vp q).le (en.trans fp)
  have j := mul_le_mul_of_nonneg_left p (mul_pos (mul_pos up vp) q).le
  refine ⟨mp,bp,pb,lp,small,(le_div_iff₀ d).mpr (by linarith only [id,t,w]),
    div_le_div_of_nonneg_right (by linarith only [j]) d.le,fun he => ?_⟩
  have eq := (eq_div_iff d.ne').mp he
  have zero : G=0 := (mul_eq_zero.mp (show u*G=0 by linarith only [id,t,w,j,eq])).resolve_left up.ne'
  have z : F=0 := (mul_eq_zero.mp (show v*(1/2-u-a)*F=0 by linarith only [id,t,w,j,eq])).resolve_left (mul_pos vp q).ne'
  have k : 1/2-u-m≤a := le_of_not_gt (fun h => (right h).ne zero.symm)
  have y := (left k).trans zero.le
  have r0 : m*R=0 := by linarith only [y,mul_nonneg mp.le rn,mul_nonneg (mul_pos vp mp).le cn]
  have c0 : v*m*C=0 := by linarith only [y,mul_nonneg mp.le rn,mul_nonneg (mul_pos vp mp).le cn]
  exact ⟨mul_left_cancel₀ (mul_pos (mul_pos up vp) q).ne' (by linarith only [id,t,w,j,eq]),
    by linarith only [fp,z,en],k,(mul_eq_zero.mp c0).resolve_left (mul_pos vp mp).ne',
    (mul_eq_zero.mp r0).resolve_left mp.ne',by unfold F at z;linarith only [z]⟩

end AuditXIII
