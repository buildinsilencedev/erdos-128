import Witness13
import Bounds13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem scaled {I : V → ℝ} (n : ∀ i,0≤I i) (cap : ∀ i,I i≤W i)
    (a : 1/2≤mass I) (ind : Q A I=0) :
    ∃ y,ok W y ∧ Q A y=0 := by
  have p : 0<mass I := by linarith
  let t := (1/2)/mass I
  have g : 0≤t := by unfold t;positivity
  have k : t≤1 := (div_le_iff₀ p).mpr (by linarith)
  refine ⟨fun i => t*I i,⟨fun i => ⟨mul_nonneg g (n i),(mul_le_of_le_one_left (n i) k).trans (cap i)⟩,
    by unfold mass;rw [←mul_sum];exact div_mul_cancel₀ _ p.ne'⟩,?_⟩
  have e : Q A (fun i => t*I i)=t^2*Q A I := by
    unfold Q B T
    rw [←mul_div_assoc]
    simp only [mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e,ind,mul_zero]

theorem compare81 (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    (C X Y I : V → ℝ) (u v l L : ℝ) (up : 0<u) (vp : 0<v)
    (nc : ∀ i,0≤C i) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (cap : ∀ i,C i+X i+Y i≤W i) (mw : mass W=1)
    (h : mass (C+X)=1/2+v) (low : mass (C+Y)=1/2-u)
    (ch : Q A (C+X)=L+v*l) (cl : Q A (C+Y)=L-u*l)
    (sub : ∀ i,0≤I i ∧ I i≤(C+X) i) (ind : Q A I=0) (pa : B A X Y≤mass Y*mass I) :
    ∃ y,ok W y ∧ Q A y≤L+1/132 := by
  have hh (i) : (C+X) i≤W i := by simp only [Pi.add_apply];linarith [ny i,cap i]
  have ln : 0≤L := by
    have r := qn ab (show ∀ i,0≤(C+X) i from fun i => add_nonneg (nc i) (nx i))
    have t := qn ab (show ∀ i,0≤(C+Y) i from fun i => add_nonneg (nc i) (ny i))
    rcases le_total l 0 with k|k
    · linarith [mul_nonpos_of_nonneg_of_nonpos vp.le k]
    linarith [mul_nonneg up.le k]
  rcases le_or_gt (1/2) (mass I) with big|small
  · obtain ⟨y,w,e⟩ := scaled (fun i => (sub i).1) (fun i => (sub i).2.trans (hh i)) big ind
    exact ⟨y,w,by linarith⟩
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
  by_contra! bad
  have e1 := bad _ a1
  have e2 := bad _ a2
  have e3 := bad _ a3
  let e := min (Q A (step (C+X) X (-v/M))-L)
    (min (Q A (step (C+Y) X (u/M))-L) (Q A (step I R (1-v/d))-L))
  have big : 1/132<e := lt_min (by linarith) (lt_min (by linarith)
    (by unfold R d;linarith))
  have up1 : e≤v/M*(b-(1-v/M)*Q A X) := by rw [←f];exact min_le_left _ _
  have up2 : e≤u/M*(B A X Y-b-(1-u/M)*Q A X) := by rw [←g];exact (min_le_right _ _).trans (min_le_left _ _)
  have up3 : e≤v/d*((1/2-u-mass I)*l-Q A (C+Y))-v/d*(1-v/d)*Q A R := by
    unfold d;rw [←j];exact (min_le_right _ _).trans (min_le_right _ _)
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
    (sum_nonneg fun i _ => (sub i).1) (qn ab nc) ep t0 be pa (by linarith) k1 k2
    (by unfold b;unfold d at k3;linarith only [k3]) small
  exact (not_le.mpr big) (k.2.2.2.2.2.1.trans (k.2.2.2.2.2.2.1.trans
    (last81 _ _ _ _ k.1 up vp c (sum_nonneg fun i _ => (sub i).1) k.2.2.2.2.1)))

theorem individual81 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (mw : mass W=1) (H L : V → ℝ)
    (hb : ∀ i,0≤H i ∧ H i≤W i) (lb : ∀ i,0≤L i ∧ L i≤W i)
    (v : 1/2<mass H) (u : mass L<1/2) :
    ∃ y,ok W y ∧ Q A y≤((1/2-mass L)*Q A H+(mass H-1/2)*Q A L)/(mass H-mass L)+1/132 := by
  let C := fun i => min (H i) (L i)
  let X := H-C
  let Y := L-C
  have nc (i) : 0≤C i := le_min (hb i).1 (lb i).1
  have nx (i) : 0≤X i := sub_nonneg.mpr (min_le_left _ _)
  have ny (i) : 0≤Y i := sub_nonneg.mpr (min_le_right _ _)
  have cap (i) : C i+X i+Y i≤W i := by
    simp only [X,Y,Pi.sub_apply,C,min_def]
    split <;> linarith [(hb i).2,(lb i).2]
  have e : C+X=H := by simp [X]
  have f : C+Y=L := by simp [Y]
  obtain ⟨I,sub,ind,pa,_⟩ := neighborhood s bi tf C X Y nc nx ny (by rw [e];linarith)
  have t := u.trans v
  have d := sub_pos.mpr t
  refine compare81 s (fun i j => by rcases bi i j with a|a <;>simp [a])
    C X Y I _ _ ((Q A H-Q A L)/(mass H-mass L)) _ (sub_pos.mpr u) (sub_pos.mpr v)
    nc nx ny cap mw (by rw [e];ring) (by rw [f];ring) ?_ ?_ sub ind pa
  · rw [e];field_simp;ring
  rw [f];field_simp;ring

end AuditXIII
