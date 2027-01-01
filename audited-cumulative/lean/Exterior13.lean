import Rigid13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {X C Y y : V → ℝ}

theorem fillGroup (x : V → ℝ) (n : ∀ i,0≤x i) (t : ℝ) (tn : 0≤t) (u : t≤mass x) :
    ∃ z : V → ℝ,(∀ i,0≤z i ∧ z i≤x i) ∧ mass z=t := by
  rcases tn.eq_or_lt with h|h
  · exact ⟨0,fun i => ⟨le_rfl,n i⟩,by simp [mass,←h]⟩
  have p := h.trans_le u
  have d : t/mass x≤1 := (div_le_iff₀ p).mpr (by linarith)
  exact ⟨fun i => t/mass x*x i,fun i => ⟨mul_nonneg (div_nonneg tn p.le) (n i),
    mul_le_of_le_one_left (n i) d⟩,by unfold mass;rw [←mul_sum];exact div_mul_cancel₀ _ p.ne'⟩

theorem avoid (bi : ∀ i j,A i j=0 ∨ A i j=1) (nx : ∀ i,0≤X i)
    (t : ℝ) (tn : 0≤t) (u : t≤mass X) (z : V) :
    ∃ R : V → ℝ,(∀ i,0≤R i ∧ R i≤X i) ∧ mass R=t ∧
      T A R z=max 0 (t+T A X z-mass X) := by
  let P := A z*X
  let N := X-P
  have p (i) : 0≤P i := by rcases bi z i with h|h <;>simp [P,h,nx i]
  have n (i) : 0≤N i := by rcases bi z i with h|h <;>simp [N,P,h,nx i]
  have a : mass P=T A X z := rfl
  have b : mass N=mass X-T A X z := by unfold N;rw [←a];simp [mass,sum_sub_distrib]
  let e := max 0 (t+T A X z-mass X)
  have h : e≤mass P := max_le (sum_nonneg fun i _ => p i) (by linarith)
  have g : t-e≤mass N := by linarith [le_max_right 0 (t+T A X z-mass X)]
  have r : e≤t := max_le tn (by linarith [show 0≤mass N from sum_nonneg fun i _ => n i])
  obtain ⟨D,d,m⟩ := fillGroup P p e (le_max_left _ _) h
  obtain ⟨F,f,k⟩ := fillGroup N n (t-e) (sub_nonneg.mpr r) g
  refine ⟨D+F,fun i => ⟨add_nonneg (d i).1 (f i).1,?_⟩,?_,?_⟩
  · have w := (f i).2
    simp only [N,Pi.sub_apply] at w
    rw [Pi.add_apply];linarith [(d i).2]
  · simp only [mass,Pi.add_apply,sum_add_distrib] at m k ⊢;linarith
  change T A (D+F) z=e
  rw [←m]
  refine sum_congr rfl fun i _ => ?_
  have w := f i
  have l := d i
  rcases bi z i with j|j <;>simp [N,P,j] at w l ⊢ <;>linarith

theorem face84 (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    (nx : ∀ i,0≤X i) (z : Q A X=0) (c : Q A C=0)
    (p : ℝ) (flat : ∀ i,0<X i → T A C i=p)
    (R : V → ℝ) (sub : ∀ i,0≤R i ∧ R i≤X i) :
    Q A (C+R)=mass R*p ∧ ∀ i,0<X i → T A (C+R) i=p := by
  have e (i) (x : 0<X i) : T A R i=0 := by
    apply sum_eq_zero
    intro j _
    rcases (sub j).1.eq_or_lt with h|h
    · rw [←h,mul_zero]
    rw [emptyEdge ab nx z x (h.trans_le (sub j).2),zero_mul]
  have g := uniformB (C:=C) (X:=R) (fun i => (sub i).1)
    (fun i h => flat i (h.trans_le (sub i).2))
  have r := uniformB (C:=R) (X:=R) (fun i => (sub i).1)
    (fun i h => e i (h.trans_le (sub i).2))
  rw [qadd s,c,symmetry s C R,g]
  exact ⟨by unfold Q;rw [r];ring,fun i h => by rw [Tadd,flat i h,e i h,add_zero]⟩

theorem outside85 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (diag : ∀ i,A i i=0) (nx : ∀ i,0≤X i) (nc : ∀ i,0≤C i)
    (z : Q A X=0) (c : Q A C=0)
    (p t : ℝ) (flat : ∀ i,0<X i → T A C i=p)
    (tp : 0<t) (tu : t≤mass X) (mt : mass C+t=1/2)
    (cap : ∀ i,C i+X i≤W i) (opt : ∀ y,ok W y → t*p≤Q A y)
    (j : V) (free : C j+X j<W j) :
    p≤T A C j+max 0 (t+T A X j-mass X) := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  obtain ⟨R,h,m,e⟩ := avoid bi nx t tp.le tu j
  obtain ⟨a,b⟩ := face84 s ab nx z c p flat R h
  obtain ⟨i,k⟩ : ∃ i,0<R i := by
    by_contra! l
    have q : mass R≤0 := sum_nonpos fun i _ => l i
    linarith
  have v : ok W (C+R) := by
    refine ⟨fun i => ⟨add_nonneg (nc i) (h i).1,by rw [Pi.add_apply];linarith [cap i,(h i).2]⟩,?_⟩
    simp only [mass,Pi.add_apply,sum_add_distrib] at m mt ⊢
    linarith
  have d := donor s ab diag v (fun y g => by rw [a,m];exact opt y g)
    (i:=i) (j:=j) (by rw [Pi.add_apply];linarith [nc i]) (by rw [Pi.add_apply];linarith [(h j).2])
  rwa [b i (k.trans_le (h i).2),Tadd,e] at d

end AuditXIII
