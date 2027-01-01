import Universal13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}
theorem sharp81 (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    (C X Y I : V → ℝ) (u v l L : ℝ) (up : 0<u) (vp : 0<v)
    (nc : ∀ i,0≤C i) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (cap : ∀ i,C i+X i+Y i≤W i) (mw : mass W=1)
    (h : mass (C+X)=1/2+v) (low : mass (C+Y)=1/2-u)
    (ch : Q A (C+X)=L+v*l) (cl : Q A (C+Y)=L-u*l)
    (sub : ∀ i,0≤I i ∧ I i≤(C+X) i) (ind : Q A I=0) (pa : B A X Y≤mass Y*mass I)
    (small : mass I<1/2) (e : ℝ) (pos : 0<e) (best : ∀ y,ok W y → e≤Q A y-L)
    (eq : e=u*v*mass Y*mass I*(1/2-u-mass I)/den (mass Y) u v (mass I)) :
    0<mass Y ∧ 0<l ∧ mass I<1/2-u ∧ B A X Y=mass Y*mass I ∧
    Q A X=0 ∧ mass C≤mass I ∧ Q A C=0 ∧ Q A (C+X-I)=0 ∧ 0<B A X C ∧
    Q A (step (C+Y) X (u/mass X))=L+e ∧
    Q A (step I (C+X-I) (1-v/(1/2+v-mass I)))=L+e := by
  have hh (i) : (C+X) i≤W i := by simp only [Pi.add_apply];linarith [ny i,cap i]
  let m := mass Y
  let M := m+u+v
  have mn : 0≤m := sum_nonneg fun i _ => ny i
  have mp : 0<M := by unfold M;positivity
  have xm : mass X=M := by
    unfold M m
    simp only [mass,Pi.add_apply,sum_add_distrib] at h low ⊢
    linarith
  have c : m≤1/2-v := by
    have e := sum_le_sum (s:=univ) fun i _ => cap i
    simp only [sum_add_distrib] at e
    unfold m
    simp only [mass,Pi.add_apply,sum_add_distrib] at h mw ⊢
    linarith
  let b := m*l-Q A (C+Y)+Q A C
  have bb : b=M*l-B A X C-Q A X := by
    unfold b M
    rw [qadd s,symmetry s C X] at ch
    linarith only [ch,cl]
  have be : b≤m*l := by
    unfold b
    rw [qadd s]
    linarith only [qn ab ny,bn ab nc ny]
  let R := C+X-I
  let d := 1/2+v-mass I
  have dp : 0<d := by unfold d;linarith
  have rp : 0≤Q A R := qn ab fun i => sub_nonneg.mpr (sub i).2
  have tp : 0≤1-v/d := sub_nonneg.mpr ((div_le_iff₀ dp).mpr (by unfold d;linarith))
  have mu : u<M := by unfold M;linarith
  have mv : v<M := by unfold M;linarith
  obtain ⟨a1,a2⟩ := proportional up vp mu.le mv.le xm h low nc nx ny cap
  have a3 := thirdLegal vp h hh sub small
  obtain ⟨f,g⟩ := trials78 s C X Y u v M l L b mp ch cl bb
  have j := third80 s I R (mass I) u v l L (Q A (C+Y)) dp ind
    (by rw [show I+R=C+X by funext i;simp [R]];exact ch) cl
  let E := u*(1-u/M)*Q A X
  let T := v*(1-v/d)*Q A R
  have ep : 0≤E := mul_nonneg (mul_nonneg up.le (sub_nonneg.mpr ((div_le_iff₀ mp).mpr
    (by linarith)))) (qn ab nx)
  have t0 : 0≤T := mul_nonneg (mul_nonneg vp.le tp) rp
  have e1 := best _ a1
  have e2 := best _ a2
  have e3 := best _ a3
  have up1 : e≤v/M*(b-(1-v/M)*Q A X) := by rw [←f];exact e1
  have up2 : e≤u/M*(B A X Y-b-(1-u/M)*Q A X) := by rw [←g];exact e2
  have up3 : e≤v/d*((1/2-u-mass I)*l-Q A (C+Y))-v/d*(1-v/d)*Q A R := by
    unfold d;rw [←j];exact e3
  have k1 : e*M≤v*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ mp] at up1
    linarith only [up1,mul_nonneg (mul_nonneg vp.le (sub_nonneg.mpr
      ((div_le_iff₀ mp).mpr (show v≤1*M by linarith)))) (qn ab nx)]
  have k2 : e*M≤u*(B A X Y-b)-E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ mp] at up2
    unfold E
    linarith only [up2]
  have k3 : e*d≤v*((1/2-u-mass I)*l-Q A (C+Y))-T := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,le_div_iff₀ dp] at up3
    exact up3
  have k := lines81 m u v (mass I) b (B A X Y) e l (Q A C) E T mn up vp
    (sum_nonneg fun i _ => (sub i).1) (qn ab nc) ep t0 be pa pos k1 k2
    (by unfold b;unfold d at k3;linarith only [k3]) small

  obtain ⟨mp',bp,pb,lp,sm,_,_,sharp⟩ := k
  obtain ⟨p0,ez,ca,c0,rz,z⟩ := sharp eq
  have e0 := (mul_eq_zero.mp ez).resolve_left (mul_pos up (sub_pos.mpr
    ((div_lt_iff₀ mp).mpr (by linarith)))).ne'
  have r0 := (mul_eq_zero.mp rz).resolve_left (mul_pos vp (sub_pos.mpr
    ((div_lt_iff₀ dp).mpr (by unfold d;linarith)))).ne'
  have cg : mass C=1/2-u-m := by
    unfold m
    simp only [mass,Pi.add_apply,sum_add_distrib] at low ⊢
    linarith
  have xc : 0<B A X C := by
    unfold M at bb
    linarith only [be,bb,e0,mul_pos (add_pos up vp) lp]
  refine ⟨mp',lp,sm,p0,e0,cg.le.trans ca,c0,r0,xc,?_,?_⟩
  · rw [xm,←sub_eq_iff_eq_add',g,e0,mul_zero,sub_zero,div_mul_eq_mul_div]
    exact (div_eq_iff mp.ne').mpr z.symm
  have p1 : e*m*d=v*(1/2-u-mass I)*b := by
    have eq' := (eq_div_iff (show den m u v (mass I)≠0 by
      unfold den
      have n : 0<1/2-u-mass I := by linarith
      have t : 0<1/2-mass I := by linarith
      positivity)).mp eq
    unfold den at eq'
    change e*M=_ at z
    apply mul_left_cancel₀ up.ne'
    unfold M at z
    unfold d
    change e*((u+v)*(m*(1/2-mass I)+v*(1/2-u-mass I)))=u*v*m*mass I*(1/2-u-mass I) at eq'
    rw [p0] at z
    linarith only [eq',congrArg (fun w => v*(1/2-u-mass I)*w) z]
  have second : e*d=v*((1/2-u-mass I)*l-Q A (C+Y)) := by
    apply le_antisymm
    · linarith only [k3,rz]
    apply le_of_mul_le_mul_left _ mp'
    have q := mul_nonneg (mul_nonneg vp.le (sub_nonneg.mpr ca)) (sub_nonneg.mpr be)
    unfold b at q p1
    linarith only [q,p1,congrArg (fun t => v*m*t) c0]
  rw [←sub_eq_iff_eq_add',j,r0,mul_zero,sub_zero,div_mul_eq_mul_div]
  exact (div_eq_iff dp.ne').mpr second.symm

end AuditXIII
