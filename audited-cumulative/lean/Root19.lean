import Mathlib.Algebra.BigOperators.Field
import ConeLaw
noncomputable section
namespace AuditXIX
open Finset Classical ExactLaw
set_option maxHeartbeats 3000000
variable {I J : Type} [Fintype I] [Fintype J]

def rootCost (q b k t : ℝ) := q+b*t-k*(1+2*t)^2
def peak (s b k : ℝ) := max s ((b-4*k)/(8*k))

theorem attainment (s b k q t : ℝ) (kp : 0<k) (ts : s≤t) :
    rootCost q b k t≤rootCost q b k (peak s b k) := by
  let m := peak s b k
  have eq : rootCost q b k m-rootCost q b k t=
      4*k*(t-m)^2+(4*k*(1+2*m)-b)*(t-m) := by unfold rootCost;ring
  have a : 0≤(4*k*(1+2*m)-b)*(t-m) := by
    unfold m peak
    rw [max_def]
    split
    · have h : 4*k*(1+2*((b-4*k)/(8*k)))-b=0 := by field_simp;ring
      rw [h,zero_mul]
    rename_i h
    have g := (div_le_iff₀ (by positivity : 0<8*k)).mp (le_of_not_ge h)
    exact mul_nonneg (by linarith) (by linarith)
  change _≤rootCost q b k m
  linarith [show 0≤4*k*(t-m)^2 by positivity]

theorem capRow (s d x : ℝ) (nonneg : 0≤x) :
    min 0 (x*(d-s))=x*(min s d-s) := by
  rcases le_total s d with e|e
  · rw [min_eq_left (mul_nonneg nonneg (sub_nonneg.mpr e)),min_eq_left e];ring
  rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos nonneg (sub_nonpos.mpr e)),min_eq_right e]

theorem Z3 (k t b q : ℝ) (pay : rootCost q b k t=0)
    (critical : b=4*k*(1+2*t)) : q=k*(1-4*t^2) := by
  unfold rootCost at pay
  rw [critical] at pay
  linarith

theorem rootAlternative [Nonempty J] (q : J → ℝ) (b : J → I → ℝ) (s k C : ℝ)
    (sp : 0<s) (kp : 0<k) :
    (∀ (t : ℝ),s≤t → ∀ π : I → ℝ,Law π →
      ∃ j,rootCost (q j) (∑ i,π i*b j i) k t≤C) ↔
    (∃ p : J → ℝ,Law p ∧ ∀ i t,s≤t →
      mean p (fun j => rootCost (q j) (b j i) k t)≤C) := by
  constructor
  · intro h
    let D := I × {t : ℝ // s≤t}
    let A := fun (d : D) j => rootCost (q j) (b j d.1) k d.2.val-C
    have mix (u : Finset D) (z : u → ℝ) (nz : ∀ a,0≤z a) :
        ∃ j,(∑ a,z a*A a.val j)≤0 := by
      let T := fun a : u => a.val.2.val
      let m := ∑ a,z a
      rcases (show 0≤m from sum_nonneg fun i _ => nz i).eq_or_lt with em|mp
      · have zero (a : u) : z a=0 := le_antisymm
          ((single_le_sum (f:=z) (fun i _ => nz i) (mem_univ a)).trans em.ge) (nz a)
        exact ⟨Classical.arbitrary J,by simp [zero]⟩
      let t := (∑ a,z a*T a)/m
      have mt : m*t=∑ a,z a*T a := mul_div_cancel₀ _ mp.ne'
      have ts : s≤t := by
        apply le_of_mul_le_mul_left _ mp
        rw [mt]
        unfold m
        rw [sum_mul]
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left a.val.2.property (nz a)
      have tp := sp.trans_le ts
      let π := fun i => (∑ a : u,if a.val.1=i then z a*T a else 0)/(m*t)
      have law : Law π := by
        refine ⟨fun i => div_nonneg (sum_nonneg fun a _ => ?_) (by positivity),?_⟩
        · split
          · exact mul_nonneg (nz a) (sp.le.trans a.val.2.property)
          exact le_rfl
        unfold π
        rw [←sum_div,sum_comm]
        apply (div_eq_iff (by positivity : m*t≠0)).mpr
        rw [one_mul,mt]
        simp
      obtain ⟨j,e⟩ := h t ts π law
      have lin : m*t*(∑ i,π i*b j i)=∑ a : u,z a*T a*b j a.val.1 := by
        unfold π
        rw [mul_sum]
        simp only [←mul_assoc,mul_div_cancel₀ _ (show m*t≠0 by positivity),sum_mul]
        rw [sum_comm]
        simp
      refine ⟨j,?_⟩
      have row (a : u) : z a*A a.val j ≤
          z a*(q j-C-k*(1+2*t)^2)+z a*T a*b j a.val.1-
          (z a*T a-z a*t)*(4*k*(1+2*t)) := by
        change z a*(rootCost (q j) (b j a.val.1) k (T a)-C)≤_
        unfold rootCost
        linarith [mul_nonneg (mul_nonneg (nz a) kp.le) (sq_nonneg (T a-t))]
      have g := sum_le_sum (s:=univ) fun a _ => row a
      rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,←sum_mul,←lin] at g
      change _≤m*_+_ - (_-m*t)*_ at g
      rw [←mt] at g
      unfold rootCost at e
      linarith [mul_le_mul_of_nonneg_left e mp.le]
    obtain ⟨p,hp,d⟩ := separate A mix
    refine ⟨p,hp,fun i t ht => ?_⟩
    have g := d (i,⟨t,ht⟩)
    simp only [A,mean,mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul] at g
    unfold mean
    linarith
  rintro ⟨p,hp,d⟩ t ts π hπ
  by_contra! e
  obtain ⟨j,hj⟩ : ∃ j,0<p j := by
    by_contra! z
    linarith [sum_nonpos (s:=univ) fun i _ => z i,hp.2]
  have g := sum_lt_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (e i).le (hp.1 i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (e j) hj⟩
  rw [←sum_mul,hp.2,one_mul] at g
  have a (j : J) : rootCost (q j) (∑ i,π i*b j i) k t =
      ∑ i,π i*rootCost (q j) (b j i) k t := by
    simp only [rootCost,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←mul_assoc,←sum_mul,hπ.2,one_mul]
  simp only [a,mul_sum] at g
  rw [sum_comm] at g
  have l := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (d i t ts) (hπ.1 i)
  rw [←sum_mul,hπ.2,one_mul] at l
  apply g.not_ge
  refine le_trans (le_of_eq ?_) l
  unfold mean
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem commonPeak (p : J → ℝ) (hp : Law p) (q b : J → ℝ) (s k C : ℝ)
    (kp : 0<k) :
    (∀ t,s≤t → mean p (fun j => rootCost (q j) (b j) k t)≤C) ↔
    rootCost (mean p q) (mean p b) k (peak s (mean p b) k)≤C := by
  have eq (t : ℝ) : mean p (fun j => rootCost (q j) (b j) k t)=
      rootCost (mean p q) (mean p b) k t := by
    simp only [mean,rootCost,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,←mul_assoc,
      ←sum_mul,hp.2,one_mul]
  simp_rw [eq]
  exact ⟨fun h => h _ (le_max_left _ _),fun h t ht => (attainment _ _ _ _ _ kp ht).trans h⟩

theorem Z1 [Nonempty J] (q : J → ℝ) (b : J → I → ℝ) (s k C : ℝ)
    (sp : 0<s) (kp : 0<k) :
    (∀ (t : ℝ),s≤t → ∀ π : I → ℝ,Law π →
      ∃ j,rootCost (q j) (∑ i,π i*b j i) k t≤C) ↔
    (∃ p : J → ℝ,Law p ∧ ∀ i,
      let d := mean p (fun j => b j i)
      rootCost (mean p q) d k (peak s d k)≤C) := by
  rw [rootAlternative q b s k C sp kp]
  constructor
  · rintro ⟨p,hp,d⟩
    exact ⟨p,hp,fun i => (commonPeak p hp q (fun j => b j i) s k C kp).mp (d i)⟩
  rintro ⟨p,hp,d⟩
  exact ⟨p,hp,fun i => (commonPeak p hp q (fun j => b j i) s k C kp).mpr (d i)⟩

def rootRaw (q t s m : ℝ) (d x : I → ℝ) :=
    q+(∑ i,x i*(t-s+d i))+t*((1+2*t)/2-(t-s)-m-∑ i,x i)

theorem eliminate (q t s m : ℝ) (d v : I → ℝ) (_nv : ∀ i,0≤v i)
    (total : ∑ i,v i=t) :
    let c := q+t*(1/2-m)+∑ i,v i*min s (d i)
    (∀ x,(∀ i,0≤x i ∧ x i≤v i) → c≤rootRaw q t s m d x) ∧
    ∃ x,(∀ i,x i=0 ∨ x i=v i) ∧ rootRaw q t s m d x=c := by
  have eq (x : I → ℝ) : rootRaw q t s m d x =
      q+t*(1/2-m)+∑ i,(s*v i+x i*(d i-s)) := by
    have a (i : I) : x i*(t-s+d i)=t*x i+x i*(d i-s) := by ring
    unfold rootRaw
    simp only [a,sum_add_distrib,←mul_sum,total]
    ring
  dsimp only
  constructor
  · intro x hx
    rw [eq]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    rcases le_total s (d i) with e|e
    · rw [min_eq_left e]
      linarith [mul_nonneg (hx i).1 (sub_nonneg.mpr e)]
    rw [min_eq_right e]
    linarith [mul_le_mul_of_nonpos_right (hx i).2 (sub_nonpos.mpr e)]
  refine ⟨fun i => if s≤d i then 0 else v i,fun i => ?_,?_⟩
  · dsimp only;split <;> simp
  rw [eq]
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · rename_i h;rw [min_eq_left h];ring
  rename_i h;rw [min_eq_right (le_of_not_ge h)];ring

theorem rootLift (q l v t a θ x : ℝ) (rel : t=v-a-θ) :
    q-x*(l-v)+(l-x)*(t+x)=q+l*t+x*(a+θ)-x^2 := by rw [rel];ring

theorem Z6 (w l p q K E cost : ℝ) (wp : 0<w)
    (hered : cost≤p*(1-w)^2) (support : q≤cost+w*K-l*w/2-E) :
    l/2+2*p-p*w+(q-p)/w+E/w≤K := by
  field_simp
  linarith

theorem Z5 (q t : ℝ) (tp : 0<t) (qp : 0≤q) :
    8*q≤q*(1+2*t)^2/t := by
  rw [le_div_iff₀ tp]
  linarith [mul_nonneg qp (sq_nonneg (1-2*t))]

theorem forcedRows (π b : I → ℝ) (hπ : Law π) (pos : ∀ i,0<π i) (m : ℝ)
    (upper : ∀ i,b i≤m) (tight : (∑ i,π i*b i)=m) :
    ∀ i,b i=m := by
  intro i
  by_contra h
  have u := sum_lt_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (upper j) (hπ.1 j))
    ⟨i,mem_univ i,mul_lt_mul_of_pos_left (lt_of_le_of_ne (upper i) h) (pos i)⟩
  rw [tight,←sum_mul,hπ.2,one_mul] at u
  exact lt_irrefl _ u

end AuditXIX
