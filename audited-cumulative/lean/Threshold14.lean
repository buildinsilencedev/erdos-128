import Pressure14
noncomputable section
namespace AuditXIV
open Finset Classical CenterXI AuditXIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem pressureP1 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {S : V → ℝ} (mw : mass W=1) (v : ok W S) (pos : 0<Q A S)
    (best : ∀ y,ok W y → Q A S≤Q A y)
    (K D : V → ℝ) (k : ∀ i,0≤K i ∧ K i≤W i-S i) (u : ∀ i,0≤D i ∧ D i≤S i) :
    let d := mass D-mass K
    let G := B A (S-D) K+Q A K-4*Q A S*(2*B A D S-d)
    2*Q A S*d^2≤G ∧ 2*B A D S≤|d|+20*G := by
  let R := S-D
  let d := mass D-mass K
  have nr (i) : 0≤R i := sub_nonneg.mpr (u i).2
  have nd (i) := (u i).1
  have nk (i) := (k i).1
  have nw (i) := (v.1 i).1.trans (v.1 i).2
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have e : R+D=S := sub_add_cancel _ _
  have md : mass (R+K)=1/2-d := by
    simp only [R,d,mass,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    have m := v.2
    unfold mass at m
    linarith
  have cap (i) : R i+D i+K i≤W i := by rw [←Pi.add_apply,e];linarith [k i]
  have l : B A D S=B A D R+2*Q A D := by
    rw [←e,badd]
    unfold Q;ring
  have n := qn ab nd
  have b := bn ab nd nr
  have y : 0≤mass (R+K) := sum_nonneg fun i _ => add_nonneg (nr i) (nk i)
  dsimp only
  apply pressureScalar _ _ (Q A D+B A D R) _ d pos (betaCap s bi tf nw mw _ best)
    (add_nonneg (bn ab nr nk) (qn ab nk)) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro dn
    let t := 1-2*d
    have t1 : 1≤t := by unfold t;linarith
    have tp : 0<t := by linarith
    have legal : ok W (step (0:V → ℝ) (R+K) (1/t)) := by
      refine ⟨fun i => ?_,?_⟩
      · simp only [step,Pi.zero_apply,zero_add]
        have ni : 0≤(R+K) i := add_nonneg (nr i) (nk i)
        refine ⟨mul_nonneg (by positivity) ni,(mul_le_of_le_one_left ni
          ((div_le_iff₀ tp).mpr (by linarith))).trans ?_⟩
        rw [Pi.add_apply];linarith [cap i,nd i]
      rw [stepMass,md,show mass (0:V → ℝ)=0 by simp [mass],
        show 1/2-d=t/2 by unfold t;ring]
      field_simp
      norm_num
    have h := best _ legal
    rw [stepQ s,show Q A (0:V → ℝ)=0 by simp [Q,B],
      show B A (R+K) (0:V → ℝ)=0 by simp [B,T],qadd s] at h
    have f : Q A S*t^2≤Q A R+Q A K+B A R K := by field_simp at h;linarith
    have z := qadd s R D
    rw [e,symmetry s R D] at z
    unfold t at f
    linarith only [f,z]
  intro dn du rp
  apply restorationP5 s bi tf R D K nr nd nk cap _ _ d _ md _ dn du rp
  · rw [e]
    exact fun i a => donorCap s bi tf mw v pos best (a.trans_le (u i).2)
  · rw [e];exact best
  rw [e]

def threshold (A : V → V → ℝ) (S K : V → ℝ) :=
  Q A K+(∑ i,S i*min (T A K i) (4*Q A S*(1-2*T A S i)))-4*Q A S*mass K

theorem threshold106 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {S : V → ℝ} (mw : mass W=1) (v : ok W S) (pos : 0<Q A S)
    (best : ∀ y,ok W y → Q A S≤Q A y)
    (K : V → ℝ) (k : ∀ i,0≤K i ∧ K i≤W i-S i) :
    0≤threshold A S K := by
  let D := fun i => if T A K i≤4*Q A S*(1-2*T A S i) then 0 else S i
  have hd (i) : 0≤D i ∧ D i≤S i := by unfold D;split <;>simp [(v.1 i).1]
  have h := (pressureP1 s bi tf mw v pos best K D k hd).1
  have z : (∑ i,S i*min (T A K i) (4*Q A S*(1-2*T A S i)))=
      B A (S-D) K+4*Q A S*(mass D-2*B A D S) := by
    simp only [B,mass,Pi.sub_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold D
    split
    next a => rw [min_eq_left a];ring
    next a => rw [min_eq_right (le_of_not_ge a)];ring
  unfold threshold
  rw [z]
  linarith only [h,mul_nonneg (show 0≤2*Q A S by linarith) (sq_nonneg (mass D-mass K))]

theorem independentCuts (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    {S : V → ℝ} (mw : mass W=1) (v : ok W S) (pos : 0<Q A S)
    (best : ∀ y,ok W y → Q A S≤Q A y)
    (J : V → ℝ) (j : ∀ i,0≤J i ∧ J i≤W i-S i) (ind : Q A J=0)
    (K D : V → ℝ) (k : ∀ i,0≤K i ∧ K i≤J i) (u : ∀ i,0≤D i ∧ D i≤S i) :
    mass K≤(∑ i,D i*(1-2*T A S i))+B A (S-D) K/(4*Q A S) := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have f : Q A K≤0 :=
    (div_le_div_of_nonneg_right (bilBound ab k k) (by norm_num : (0:ℝ)≤2)).trans_eq ind
  have h := (pressureP1 s bi tf mw v pos best K D
    (fun i => ⟨(k i).1,(k i).2.trans (j i).2⟩) u).1
  have e : (∑ i,D i*(1-2*T A S i))=mass D-2*B A D S := by
    simp only [mass,B,mul_sub,mul_one,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [e,←sub_le_iff_le_add',le_div_iff₀ (show 0<4*Q A S by positivity)]
  linarith only [h,f,mul_nonneg (show 0≤2*Q A S by linarith) (sq_nonneg (mass D-mass K))]

end AuditXIV
