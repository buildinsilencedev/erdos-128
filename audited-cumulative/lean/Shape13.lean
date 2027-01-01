import Incidence13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 5000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {X C Y y : V → ℝ}

theorem shape84 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (u v l L e a : ℝ) (up : 0<u) (vp : 0<v)
    (nc : ∀ i,0≤C i) (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i)
    (cap : ∀ i,C i+X i+Y i≤W i) (mw : mass W=1)
    (h : mass (C+X)=1/2+v) (low : mass (C+Y)=1/2-u)
    (ch : Q A (C+X)=L+v*l) (cl : Q A (C+Y)=L-u*l)
    (maxA : ∀ i,T A (C+X) i≤a) (att : ∃ i,T A (C+X) i=a)
    (pos : 0<e) (best : ∀ y,ok W y → L+e≤Q A y)
    (eq : e=u*v*mass Y*a*(1/2-u-a)/den (mass Y) u v a) :
    mass X=a ∧ mass C≤a ∧ Q A X=0 ∧ Q A Y=0 ∧ Q A C=0 ∧ B A C Y=0 ∧
    (∀ i j,0<X i → 0<Y j → A i j=1) ∧
    ∃ f F : ℝ,0<f ∧ 0<F ∧ mass C*F=mass X*f ∧
    (∀ i,0<X i → T A C i=f) ∧ (∀ i,0<C i → T A X i=F) ∧
    L+e=u*(mass Y+f) ∧ L+e=(1/2-mass X)*F ∧
    ∀ z,C z+X z+Y z<W z →
      mass Y+f≤T A C z+T A Y z+max 0 (u+T A X z-mass X) ∧
      F≤T A X z+max 0 (T A C z-v) ∧
      T A C z/mass C+T A X z/mass X≤1 ∧ T A X z*T A Y z=0 := by

  have ab (i j) : 0≤A i j := by rcases bi i j with k|k <;>simp [k]
  have diag (i) : A i i=0 := (bi i i).resolve_right fun k => tf i i i k k k
  have hh (i) : (C+X) i≤W i := by simp only [Pi.add_apply];linarith [ny i,cap i]
  have ln : 0≤L := by
    have r := qn ab (show ∀ i,0≤(C+X) i from fun i => add_nonneg (nc i) (nx i))
    have t := qn ab (show ∀ i,0≤(C+Y) i from fun i => add_nonneg (nc i) (ny i))
    rcases le_total l 0 with k|k
    · linarith only [r,ch,mul_nonpos_of_nonneg_of_nonpos vp.le k]
    linarith only [t,cl,mul_nonneg up.le k]
  have sub (i j) : 0≤(A i*(C+X)) j ∧ (A i*(C+X)) j≤(C+X) j := by
    rcases bi i j with k|k <;>simp [k,add_nonneg (nc j) (nx j)]
  have ind (i) : Q A (A i*(C+X))=0 := by
    have k (j t) : (A i*(C+X)) j*(A j t*(A i*(C+X)) t)=0 := by
      rcases bi i j with e|e <;>rcases bi i t with f|f <;>rcases bi j t with g|g <;>
        first | exact (tf i j t e f g).elim | simp [e,f,g]
    simp only [Q,B,T,mul_sum,k,sum_const_zero,zero_div]
  obtain ⟨i,iA⟩ := att
  change mass (A i*(C+X))=a at iA
  have small : a<1/2 := by
    by_contra! k
    obtain ⟨w,t,f⟩ := scaled (fun j => (sub i j).1) (fun j => (sub i j).2.trans (hh j))
      (k.trans iA.ge) (ind i)
    linarith only [best w t,f,ln,pos]
  have pa : B A X Y≤mass Y*a := by
    have g : B A Y (C+X)≤mass Y*a := by
      unfold mass
      rw [sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (maxA j) (ny j)
    rw [badd] at g
    rw [symmetry s]
    linarith only [g,bn ab ny nc]
  have sharp (I : V → ℝ) (b : ∀ j,0≤I j ∧ I j≤(C+X) j) (z : Q A I=0) (t : mass I=a) :=
    sharp81 s ab C X Y I u v l L up vp nc nx ny cap mw h low ch cl b z
      (by rw [t];exact pa) (by rw [t];exact small) e pos
      (fun w k => by linarith only [best w k]) (by rw [t];exact eq)
  obtain ⟨my,_,sm,inc,x0,ca,c0,_,xc,lo,_⟩ := sharp _ (sub i) (ind i) iA
  rw [iA] at sm inc ca
  have sat := saturate s ab nx ny nc a maxA inc
  have res (j) (p : 0<Y j) : Q A (C+X-(A j*(C+X)))=0 := by
    have jA : mass (A j*(C+X))=a := by
      change T A (C+X) j=a
      rw [Tadd,(sat j p).1,(sat j p).2,zero_add]
    exact (sharp _ (sub j) (ind j) jA).2.2.2.2.2.2.2.1
  have m1 : mass C+mass X=1/2+v := by simpa [mass,sum_add_distrib] using h
  have m2 : mass C+mass Y=1/2-u := by simpa [mass,sum_add_distrib] using low
  have mu : u<mass X := by linarith only [my,m1,m2,vp]
  have mp := up.trans mu
  have p : 0<u/mass X := by positivity
  have t : u/mass X<1 := (div_lt_iff₀ mp).mpr (by linarith)
  have q : mass (C+Y)+u/mass X*mass X=1/2 := by rw [low,div_mul_cancel₀ _ mp.ne'];ring
  have lowPrice := regularFace s ab diag nx (C:=C+Y) (fun j => add_nonneg (nc j) (ny j))
    (fun j => by rw [Pi.add_apply];linarith only [cap j]) x0 _ _ p t q lo best
  obtain ⟨M,y0,all,f,fp,dx⟩ := rigid84 s bi tf nx ny nc a my xc sat res lowPrice
  have high := (sharp X (fun j => ⟨nx j,le_add_of_nonneg_left (nc j)⟩) x0 M).2.2.2.2.2.2.2.2.2.2
  rw [add_sub_cancel_right,show 1/2+v-mass X=mass C by linarith only [m1]] at high
  have cp : v<mass C := by linarith only [m1,M,small]
  have cn := vp.trans cp
  have g : 0<1-v/mass C := sub_pos.mpr ((div_lt_iff₀ cn).mpr (by linarith))
  have w : 1-v/mass C<1 := sub_lt_self _ (by positivity)
  have k : mass X+(1-v/mass C)*mass C=1/2 := by
    rw [sub_mul,div_mul_cancel₀ _ cn.ne'];linarith only [m1]
  have cf := regularFace s ab diag nc nx
    (fun j => by linarith only [cap j,ny j]) c0 _ _ g w k high best
  obtain ⟨j,jp⟩ : ∃ j,0<C j := by
    by_contra! bad
    exact not_le.mpr cn (sum_nonpos fun j _ => bad j)
  let F := T A X j
  have dc (i) (b : 0<C i) : T A X i=F := cf i j b jp
  have bal : mass C*F=mass X*f := by rw [←uniformB nc dc,←uniformB nx dx,symmetry s]
  have Fp := pos_of_mul_pos_right ((mul_pos mp fp).trans_eq bal.symm) cn.le
  have cy : B A C Y=0 := by
    rw [symmetry s,uniformB ny (fun i p => (sat i p).2),mul_zero]
  have cy0 : Q A (C+Y)=0 := by rw [qadd s,c0,y0,cy];ring
  have price (j) (p : 0<X j) : T A (C+Y) j=mass Y+f := by
    rw [Tadd,dx j p,add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rcases (ny k).eq_or_lt with h|h
    · rw [←h,mul_zero]
    rw [all j k p h,one_mul]
  have b1 : L+e=u*(mass Y+f) := by
    rw [stepQ s,cy0,x0,uniformB nx price] at lo
    rw [←lo];field_simp;ring
  have b2 : L+e=(1/2-mass X)*F := by
    rw [stepQ s,x0,c0,uniformB nc dc] at high
    linarith only [high,congrArg (fun t => t*F) k]
  refine ⟨M,ca,x0,y0,c0,cy,all,f,F,fp,Fp,bal,dx,dc,b1,b2,fun z free => ⟨?_,?_,external s bi tf nx ny nc all f F fp mp cn dx dc z⟩⟩
  · have k1 := outside85 (W:=W) s bi diag nx (C:=C+Y) (fun i => add_nonneg (nc i) (ny i))
      x0 cy0 _ _ price up mu.le (by linarith only [low])
      (fun i => by rw [Pi.add_apply];linarith only [cap i]) (by rw [←b1];exact best)
      z (by rw [Pi.add_apply];linarith only [free])
    rwa [Tadd] at k1
  have k2 := outside85 (W:=W) s bi diag nc nx c0 x0 _ _ dc (show 0<1/2-mass X by linarith only [M,small])
    (by linarith only [m1,vp]) (by ring) (fun i => by linarith only [cap i,ny i])
    (by rw [←b2];exact best) z (by linarith only [free,ny z])
  rwa [show 1/2-mass X+T A C z-mass C=T A C z-v by linarith only [m1]] at k2

end AuditXIII
