import Shape13
import Anchor14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem forced (M m c t u f F β : ℝ) (mp : 0<M) (up : 0<u)
    (cm : c≤M) (tu : u<t) (um : u<M) (mt : M+t=1/2) (mc : c+m+u=1/2)
    (bal : c*F=M*f) (p : β=u*(m+f)) (q : β=t*F) :
    t≤m+f ∧ u≤F := by
  have tp := up.trans tu
  have e : t*M-u*c>0 := by
    linarith [mul_pos (sub_pos.mpr tu) mp,mul_le_mul_of_nonneg_left cm up.le]
  have d : β*(t*M-u*c)=u*t*m*M := by
    linarith only [congrArg (fun z => z*(t*M)) p,congrArg (fun z => z*(u*c)) q,
      congrArg (fun z => z*(u*t)) bal]
  have b : u*t≤β := by
    apply le_of_mul_le_mul_right _ e
    have h : m*M-(t*M-u*c)=(M-c)*(M-u) := by rw [show m=M+t-u-c by linarith];ring
    linarith only [d,mul_nonneg (mul_pos up tp).le (show 0≤m*M-(t*M-u*c) by
      rw [h];exact mul_nonneg (sub_nonneg.mpr cm) (sub_nonneg.mpr um.le))]
  exact ⟨le_of_mul_le_mul_left (by linarith) up,le_of_mul_le_mul_left (by linarith) tp⟩

theorem incidenceA (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (X C Y R : V → ℝ) (t u f F : ℝ)
    (nx : ∀ i,0≤X i) (nc : ∀ i,0≤C i) (ny : ∀ i,0≤Y i) (nr : ∀ i,0≤R i)
    (sx : Q A X=0) (small : Q A (X+R)=0 → mass (X+R)<2/5)
    (smallL : mass C+mass Y<2/5)
    (mt : mass X+t=1/2) (mr : mass R=t+u) (um : u<mass X) (ct : t<mass C) (tu : u<t) (up : 1/10<u)
    (pt : t≤mass Y+f) (fu : u≤F)
    (dx : ∀ i,0<X i → T A C i=f)
    (mx : ∀ z,T A (C+X) z≤mass X)
    (test : ∀ z,0<R z →
      mass Y+f≤T A C z+T A Y z+max 0 (u+T A X z-mass X) ∧
      F≤T A X z+max 0 (T A C z-(mass C-t)) ∧ T A X z*T A Y z=0) :
    mass Y+2*f≤mass C := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  by_cases meet : ∃ z,0<R z ∧ 0<T A X z
  · obtain ⟨z,r,w⟩ := meet
    obtain ⟨i,p,e⟩ := reach nx z w
    have a := test z r
    have y := (mul_eq_zero.mp a.2.2).resolve_left w.ne'
    have g := mx z
    rw [Tadd] at g
    have h := edgeDeg bi tf nc ((bi z i).resolve_left e.ne')
    rw [dx i p] at h
    rcases max_choice 0 (u+T A X z-mass X) with l|l <;>linarith [a.1]
  push Not at meet
  have w (i) (p : 0<R i) : T A X i=0 := le_antisymm (meet i p) (Tn ab nx i)
  have no (i j) (p : 0<R i) (q : 0<R j) : A i j=0 := by
    refine (bi i j).resolve_right fun e => ?_
    have a := test i p
    have b := test j q
    rw [w i p] at a
    rw [w j q] at b
    have ci := edgeDeg bi tf nc e
    rcases lt_or_ge t (1/5) with k|k
    · have l (x : ℝ) (g : F≤0+max 0 (x-(mass C-t))) : mass C/2<x := by
        rcases max_choice 0 (x-(mass C-t)) with d|d <;>linarith
      linarith [l _ a.2.1,l _ b.2.1]
    have my := edgeDeg bi tf ny e
    have he : max 0 (u+0-mass X)=0 := max_eq_left (by linarith)
    rw [he] at a b
    linarith [a.1,b.1]
  have rz : Q A R=0 := by
    have z (i j) : R i*(A i j*R j)=0 := by
      rcases (nr i).eq_or_lt with a|a
      · rw [←a,zero_mul]
      rcases (nr j).eq_or_lt with b|b
      · rw [←b,mul_zero,mul_zero]
      simp [no i j a b]
    simp only [Q,B,T,mul_sum,z,sum_const_zero,zero_div]
  have rx : B A R X=0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases (nr i).eq_or_lt with a|a
    · rw [←a,zero_mul]
    rw [w i a,mul_zero]
  have hh := small (by rw [qadd s,sx,rz,symmetry s X R,rx];ring)
  rw [show mass (X+R)=mass X+mass R by simp [mass,sum_add_distrib]] at hh
  linarith

theorem largeDegree (M m c t u f F β : ℝ) (cm : c≤M) (ct : t<c)
    (up : 1/10<u) (tu : u<t) (mt : M+t=1/2) (mc : c+m+u=1/2)
    (bal : c*F=M*f) (pt : t≤m+f) (fu : u≤F)
    (q : β=t*F) (bp : 1/50<β) (inc : m+2*f≤c) :
    t<1/5 ∧ M/3<F ∧ t/2<f ∧ m+f<c-t+F := by
  have cp : 0<c := by linarith
  have mp : 0<M := by linarith
  have mn : 0<m := by linarith
  have h : m+2*u≤M := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [mul_le_mul_of_nonneg_left inc mp.le,bal,
      mul_le_mul_of_nonneg_right cm mn.le,mul_le_mul_of_nonneg_left fu cp.le]
  have t0 : t<1/5 := by linarith
  have a : M/3<F := by
    apply lt_of_mul_lt_mul_left _ (show 0≤t by linarith)
    nlinarith [mul_pos (sub_pos.mpr t0) (show 0<3/10-t by linarith)]
  have b : c/3<f := by
    apply lt_of_mul_lt_mul_left _ mp.le
    linarith only [bal,mul_lt_mul_of_pos_left a cp]
  exact ⟨t0,a,by linarith,by linarith⟩

theorem uniformRows (g k w y u M t c F : ℝ)
    (p : u<g) (d : g<c-t+F) (fp : 0<F)
    (n : 0≤w) (a : k+w≤M) (b : w*y=0)
    (l : g≤k+y+max 0 (u+w-M)) (r : F≤w+max 0 (k-(c-t))) :
    g≤k := by
  rcases n.eq_or_lt with h|h
  · rcases max_choice 0 (k-(c-t)) with e|e <;>linarith
  have f := (mul_eq_zero.mp b).resolve_left h.ne'
  rcases max_choice 0 (u+w-M) with e|e <;>linarith

theorem mixTriple (a s x y : ℝ) (m : 3*s≤x+y) (b : x≤1-a) (c : y≤1-a) :
    3*s+2*a≤2 := by linarith

theorem mixedRange (a s ρ : ℝ) (rp : 0<ρ) (rs : ρ≤s) (sa : a≤s) (sh : s≤1/2)
    (beta : 2*(1+ρ)^2<25*a*ρ) (mix : 3*s+2*a≤2) :
    394/1000<s ∧ s<408/1000 ∧ 388/1000<a ∧ a<409/1000 := by
  have h : 2*(1+s)^2<25*a*s := by
    apply lt_of_mul_lt_mul_left _ rp.le
    linarith only [mul_lt_mul_of_pos_right beta (rp.trans_le rs),
      mul_nonneg (sub_nonneg.mpr rs) (show 0≤1-s*ρ by nlinarith)]
  have f : 394/1000<s := by
    by_contra! k
    nlinarith [mul_le_mul_of_nonneg_right sa (rp.trans_le rs).le]
  have g : s<408/1000 := by
    by_contra! k
    nlinarith [mul_le_mul_of_nonneg_right mix (rp.trans_le rs).le]
  have l : 388/1000<a := by
    by_contra! k
    nlinarith [mul_le_mul_of_nonneg_right k (rp.trans_le rs).le]
  exact ⟨f,g,l,by linarith⟩

theorem noInducedMatching (a s : ℝ) (f : 394/1000<s) (g : 388/1000<a)
    (count : 4*(3*a-1)*(2*a+s-1)≤a*(1-2*s)) : False := by
  nlinarith [mul_pos (show 0<3*a-1-164/1000 by linarith)
    (show 0<2*a+s-1-170/1000 by linarith)]

end AuditXIV
