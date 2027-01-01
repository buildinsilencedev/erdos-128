import Face13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

variable {X C Y y : V → ℝ}

theorem reach {z : V → ℝ} (n : ∀ i,0≤z i) (i : V) (p : 0<T A z i) :
    ∃ k,0<z k ∧ 0<A i k := by
  by_contra! h
  exact not_le.mpr p (sum_nonpos fun k _ => by
    rcases (n k).eq_or_lt with e|e
    · rw [←e,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (h k e) e.le)
theorem uniformB {t : ℝ} (n : ∀ i,0≤X i) (e : ∀ i,0<X i → T A C i=t) :
    B A X C=mass X*t := by
  unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases (n i).eq_or_lt with k|k
  · rw [←k,zero_mul,zero_mul]
  rw [e i k]

theorem saturate (s : ∀ i j,A i j=A j i) (ab : ∀ i j,0≤A i j)
    (_nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i) (nc : ∀ i,0≤C i)
    (a : ℝ) (upper : ∀ i,T A (C+X) i≤a) (eq : B A X Y=mass Y*a) :
    ∀ i,0<Y i → T A X i=a ∧ T A C i=0 := by
  have z (i) : 0≤a-T A X i := by
    have h := upper i
    rw [Tadd] at h
    linarith [Tn ab nc i]
  have f : (∑ i,Y i*(a-T A X i))=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    rw [symmetry s] at eq
    unfold mass B at eq
    linarith
  intro i p
  have k := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s:=univ)
    (fun i _ => mul_nonneg (ny i) (z i))).mp f i (mem_univ _))).resolve_left p.ne'
  have h := upper i
  rw [Tadd] at h
  exact ⟨by linarith,by linarith [Tn ab nc i]⟩

theorem rigid84 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (nx : ∀ i,0≤X i) (ny : ∀ i,0≤Y i) (nc : ∀ i,0≤C i)
    (a : ℝ) (my : 0<mass Y) (inc : 0<B A X C)
    (sat : ∀ i,0<Y i → T A X i=a ∧ T A C i=0)
    (res : ∀ i,0<Y i → Q A (C+X-(A i*(C+X)))=0)
    (price : ∀ i j,0<X i → 0<X j → T A (C+Y) i=T A (C+Y) j) :
    mass X=a ∧ Q A Y=0 ∧ (∀ i j,0<X i → 0<Y j → A i j=1) ∧
    ∃ f : ℝ,0<f ∧ ∀ i,0<X i → T A C i=f := by
  have ab (i j) : 0≤A i j := by rcases bi i j with h|h <;>simp [h]
  have r (i) (p : 0<X i) (q : 0<T A C i) (j) (y : 0<Y j) : A i j=1 := by
    obtain ⟨k,c,b⟩ := reach nc i q
    have z : A j k=0 := by
      have e := (sat j y).2
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s:=univ)
        (fun t _ => mul_nonneg (ab j t) (nc t))).mp e k (mem_univ _))).resolve_right c.ne'
    rcases bi i j with h|h
    · have n (t) : 0≤(C+X-(A j*(C+X))) t := by
        simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
        rcases bi j t with g|g <;>rw [g] <;>linarith [nc t,nx t]
      have e := emptyEdge ab n (res j y) (i:=i) (j:=k)
        (by simp [s j i,h];linarith [nc i]) (by simp [z];linarith [nx k])
      linarith
    exact h
  have full (i) (p : 0<X i) (q : 0<T A C i) : T A Y i=mass Y := by
    refine sum_congr rfl fun j _ => ?_
    rcases (ny j).eq_or_lt with g|g
    · rw [←g,mul_zero]
    rw [r i p q j g,one_mul]
  obtain ⟨i,p,q⟩ : ∃ i,0<X i ∧ 0<T A C i := by
    by_contra! h
    exact not_le.mpr inc (sum_nonpos fun i _ => by
      rcases (nx i).eq_or_lt with g|g
      · rw [←g,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos g.le (h i g))
  have cp (j) (x : 0<X j) : 0<T A C j := by
    have g := price i j p x
    rw [Tadd,Tadd,full i p q] at g
    have k : T A Y j≤mass Y := sum_le_sum fun t _ => mul_le_of_le_one_left (ny t)
      (by rcases bi j t with h|h <;>simp [h])
    linarith
  obtain ⟨j,y⟩ : ∃ j,0<Y j := by
    by_contra! h
    exact not_le.mpr my (sum_nonpos fun i _ => h i)
  refine ⟨?_,?_,fun t k x z => r t x (cp t x) k z,_,q,fun t x => ?_⟩
  · rw [←(sat j y).1]
    refine sum_congr rfl fun t _ => ?_
    rcases (nx t).eq_or_lt with g|g
    · rw [←g,mul_zero]
    rw [s j t,r t g (cp t g) j y,one_mul]
  · have e (t k) : Y t*(A t k*Y k)=0 := by
      rcases (ny t).eq_or_lt with h|h
      · rw [←h,zero_mul]
      rcases (ny k).eq_or_lt with d|d
      · rw [←d,mul_zero,mul_zero]
      rcases bi t k with g|g
      · rw [g,zero_mul,mul_zero]
      exact (tf i t k (r i p q t h) (r i p q k d) g).elim
    simp only [Q,B,T,mul_sum,e,sum_const_zero,zero_div]
  have g := price i t p x
  rw [Tadd,Tadd,full i p q,full t x (cp t x)] at g
  linarith

end AuditXIII
