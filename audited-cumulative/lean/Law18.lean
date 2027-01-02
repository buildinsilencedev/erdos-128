import EndpointLP
import Wall16
noncomputable section
namespace AuditXVIII
open Finset Classical CenterXI AuditXIII AuditXVI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

open ExactLaw BlockGate
variable {J : Type} [Fintype J] [Nonempty J]

theorem common18 [Nonempty V] (P : J → V → ℝ) (D : J → ℝ)
    (test : ∀ x : V → ℝ, mass x=0 → ∃ j,D j≤∑ i,P j i*x i) :
    ∃ p c,Law p ∧ mean p D≤0 ∧ ∀ i, (∑ j,p j*P j i)=c := by
  let r : Bool → V → ℝ := fun a _ => if a then 1 else -1
  have h (x : V → ℝ) : region r (fun _ => 0) x ↔ mass x=0 := by
    unfold region r mass
    simp [Bool.forall_bool]
    constructor
    · rintro ⟨a,b⟩;linarith
    intro e;rw [e];simp
  obtain ⟨p,hp,hx⟩ := (minimax r (fun _ => 0) D P 0).mpr (by
    intro x u
    obtain ⟨j,e⟩ := test x ((h x).mp u)
    exact ⟨j,sub_nonpos.mpr e⟩)
  let m := fun i => ∑ j,p j*P j i
  have e (x : V → ℝ) (mx : mass x=0) : mean p D≤∑ i,x i*m i := by
    rw [show (∑ i,x i*m i)=∑ j,p j*(∑ i,x i*P j i) from bary P p x]
    have u := hx x ((h x).mpr mx)
    unfold mean pay at u
    simp only [mul_sub,sum_sub_distrib] at u
    unfold mean
    simp_rw [mul_comm (x _) (P _ _)]
    linarith
  have eq (i k : V) : m i≤m k := by
    by_contra! ne
    let t := (1-mean p D)/(m i-m k)
    let x := fun j => (if k=j then t else 0)-(if i=j then t else 0)
    have g := e x (by simp [mass,x,sum_sub_distrib])
    simp [x,sub_mul,sum_sub_distrib] at g
    have a : t*(m i-m k)=1-mean p D := div_mul_cancel₀ _ (by linarith)
    linarith
  let k := Classical.arbitrary V
  exact ⟨p,m k,hp,by simpa using e (fun _ => 0) (by simp [mass]),fun i => le_antisymm (eq i k) (eq k i)⟩

omit [Nonempty J] in
theorem positivePressure (P : J → V → ℝ) (p : J → ℝ) (q : V → ℝ) (c : ℝ)
    (hp : Law p) (mp : 0<mass q) (rad : ∀ j,0<∑ i,q i*P j i)
    (row : ∀ i,(∑ j,p j*P j i)=c) : 0<c := by
  obtain ⟨j,hj⟩ : ∃ j,0<p j := by
    by_contra! e
    linarith [sum_nonpos (s:=univ) fun i _ => e i,hp.2]
  have g := sum_pos' (s:=univ) (f:=fun j => p j*(∑ i,q i*P j i))
    (fun i _ => mul_nonneg (hp.1 i) (rad i).le) ⟨j,mem_univ _,mul_pos hj (rad j)⟩
  rw [←bary P p q] at g
  simp only [row,←sum_mul] at g
  by_contra! h
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos mp.le h)) g

theorem flatLaw [Nonempty V] (P : J → V → ℝ) (D : J → ℝ) (q : V → ℝ)
    (mp : 0<mass q) (rad : ∀ j,0<∑ i,q i*P j i)
    (blocked : ¬∃ b : V → ℝ,0<mass b ∧ ∀ j,(∑ i,P j i*b i)<D j) :
    ∃ p c,Law p ∧ 0<c ∧ mean p D≤0 ∧ ∀ i, (∑ j,p j*P j i)=c := by
  have test (x : V → ℝ) (h : mass x=0) : ∃ j,D j≤∑ i,P j i*x i := by
    by_contra! e
    let a := fun j => ∑ i,P j i*q i
    have pos (j : J) : 0<a j := by simpa only [a,mul_comm] using rad j
    let r := fun j => (D j-∑ i,P j i*x i)/a j
    obtain ⟨j,_,hj⟩ := exists_min_image univ r univ_nonempty
    have u : 0<r j := div_pos (sub_pos.mpr (e j)) (pos j)
    refine blocked ⟨step x q (r j/2),by rw [stepMass,h,zero_add];positivity,fun i => ?_⟩
    have g := (lt_div_iff₀ (pos i)).mp (show r j/2<r i from lt_of_lt_of_le (by linarith) (hj i (mem_univ _)))
    simp only [step,mul_add,sum_add_distrib,mul_left_comm (P i _) (r j/2),←mul_sum]
    unfold a at g
    linarith
  obtain ⟨p,c,hp,hD,row⟩ := common18 P D test
  exact ⟨p,c,hp,positivePressure P p q c hp mp rad row,hD,row⟩

theorem contactLaw [Nonempty V] (P : J → V → ℝ) (R : V → ℝ) (t : ℝ)
    (test : ∀ x : V → ℝ, mass x=0 → ∃ j,0≤∑ i,(P j i-t*R i)*x i) :
    ∃ p c,Law p ∧ ∀ i, (∑ j,p j*P j i)=c+t*R i := by
  obtain ⟨p,c,hp,_,row⟩ := common18 (fun j i => P j i-t*R i) (fun _ => 0) test
  refine ⟨p,c,hp,fun i => ?_⟩
  have h := row i
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul] at h
  linarith

omit [Nonempty J] in
theorem cooccupancy (A : V → V → ℝ) (p : J → ℝ) (q : V → ℝ) (m : J → V → ℝ) :
    (∑ j,p j*Q A (fun i => m j i*q i))=
    (∑ i,∑ k,A i k*q i*q k*(∑ j,p j*(m j i*m j k)))/2 := by
  unfold Q B T
  simp only [←mul_div_assoc,←sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

omit [Fintype J] [Nonempty J] in
theorem D5 (σ : ℝ) (loss rate : J → ℝ) (k : J)
    (support : ∀ i,σ*rate i≤loss i) (tie : loss k=σ*rate k) (pos : 0<rate k) :
    loss k/rate k=σ ∧ ∀ i,0<rate i → σ≤loss i/rate i :=
  ⟨(div_eq_iff pos.ne').mpr tie,fun i h => (le_div_iff₀ h).mpr (support i)⟩

theorem quotaBoth (u v a δ b m w : ℝ)
    (_fit : m≤a) (lo : -(a-m)≤b) (hi : b≤min u v-δ) (used : 0≤w) (mw : w≤m) :
    ∀ t,t=u ∨ t=v → 0≤t-δ-b ∧ t-δ-b≤t-δ+a-m ∧
      0≤t-δ-b+w ∧ t-δ-b+w≤t-δ+a := by
  intro t ht
  have h : min u v≤t := by rcases ht with rfl|rfl;exact min_le_left _ _;exact min_le_right _ _
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem boundaryLaw (P : J → V → ℝ) (q : V → ℝ) (k : V) (hk : 0<q k)
    (mp : 0<mass q) (rad : ∀ j,0<∑ i,q i*P j i)
    (blocked : ¬∃ b : V → ℝ,0<mass b ∧ (∀ i,q i=0 → 0≤b i) ∧ ∀ j,(∑ i,P j i*b i)<0) :
    ∃ p c,Law p ∧ 0<c ∧ ∀ i,c≤(∑ j,p j*P j i) ∧ (q i≠0 → (∑ j,p j*P j i)=c) := by
  let r : Option V → V → ℝ
    | none => fun _ => 1
    | some i => fun a => if i=a ∧ q i=0 then 1 else 0
  let b : Option V → ℝ := fun a => if a=none then 1 else 0
  obtain ⟨p,hp,hx⟩ := (minimax r b (fun _ => 0) P 0).mpr (by
    intro x u
    by_contra! e
    have g := u none
    simp [r,b] at g
    refine blocked ⟨x,by unfold mass;linarith,fun i hi => ?_,fun j => ?_⟩
    · simpa [r,b,hi] using u (some i)
    have d := e j
    unfold pay at d
    linarith)
  let m := fun i => ∑ j,p j*P j i
  have cmp (i l : V) (hl : q l≠0) : m l≤m i := by
    by_contra! bad
    let t := (m l+1)/(m l-m i)
    let x := fun a => (if i=a then t else 0)+(if l=a then 1-t else 0)
    have mt : 0<t := by
      have ml := hx (fun a => if l=a then 1 else 0) (by
        rintro (_|a)
        · simp [r,b]
        by_cases ha : q a=0
        · simp [r,b,ha];split <;> norm_num
        simp [r,b,ha])
      simp [mean,pay] at ml
      unfold t m at *
      apply div_pos _ (sub_pos.mpr bad)
      linarith
    have reg : region r b x := by
      rintro (_|a)
      · simp [r,b,x,sum_add_distrib]
      by_cases ha : q a=0
      · have ne : l≠a := by intro e;subst a;contradiction
        simp [r,b,ha,x,ne];split <;> linarith
      simp [r,b,ha]
    have u := hx x reg
    simp [mean,pay,x,mul_add,sum_add_distrib] at u
    simp only [←mul_assoc,←sum_mul] at u
    have e : t*(m l-m i)=m l+1 := div_mul_cancel₀ _ (by linarith)
    unfold m at e
    linarith
  have row (i : V) (hi : q i≠0) : m i=m k := le_antisymm (cmp k i hi) (cmp i k hk.ne')
  refine ⟨p,m k,hp,?_,fun i => ⟨cmp i k hk.ne',row i⟩⟩
  obtain ⟨j,hj⟩ : ∃ j,0<p j := by
    by_contra! e
    linarith [sum_nonpos (s:=univ) fun i _ => e i,hp.2]
  have g := sum_pos' (s:=univ) (f:=fun j => p j*(∑ i,q i*P j i))
    (fun i _ => mul_nonneg (hp.1 i) (rad i).le) ⟨j,mem_univ _,mul_pos hj (rad j)⟩
  rw [←bary P p q] at g
  have e : (∑ i,q i*m i)=mass q*m k := by
    unfold mass
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases h : q i=0
    · simp [h]
    rw [row i h]
  change 0<∑ i,q i*m i at g
  rw [e] at g
  by_contra! h
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos mp.le h)) g

end AuditXVIII
