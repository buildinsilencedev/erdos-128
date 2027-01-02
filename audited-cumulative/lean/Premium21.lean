import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXXI
open Finset Classical
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V]

theorem R22 (m K C D : V → ℝ) (s : ℝ)
    (rate : ∀ i,0≤K i ∧ K i≤1)
    (interior : ∀ i,0<K i → K i<1 → C i=s*D i) :
    (∑ i,(1-K i)*m i*C i)+(∑ i,if K i=0 then m i*(s*D i-C i) else 0)=
      s*∑ i,(1-K i)*m i*D i := by
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rcases (rate i).1.eq_or_lt with a|a
  · rw [←a,ite_eq_left rfl];ring
  rw [ite_eq_right a.ne']
  rcases (rate i).2.eq_or_lt with b|b
  · rw [b];ring
  rw [interior i a b];ring

theorem E27 (p W η h : V → ℝ) (s t c M L : ℝ)
    (tot : ∑ i,W i=1) (quota : ∑ i,W i*η i=1/2)
    (res : ∑ i,W i*h i=2*M)
    (row : ∀ i,p i=c+s*t*η i+h i)
    (weighted : ∑ i,W i*(p i)=L/2) : L=2*c+s*t+4*M := by
  simp only [row,mul_add,sum_add_distrib,←sum_mul,tot,one_mul,res] at weighted
  have e : ∑ i,W i*(s*t*η i)=s*t*(1/2) := by
    rw [←quota,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  linarith

theorem U6 (S A L l s M I : ℝ) (id : A=L-s*l+4*M)
    (high : L-l≤I*A+S) : (s-1)*l+(1-I)*A≤4*M+S := by linarith

theorem U7 (U O A v u I h j M : ℝ)
    (common : U=A*I/2-h) (outside : O=(A/2-4*M)*(I-v+u)+j) : U-O=A*(v-u)/2+4*M*(I-v+u)-h-j := by linarith

theorem edgeContact (cost x : V → ℝ) (b K : ℝ)
    (positive : 0<K) (slope : ∀ i,0≤x i) (feasible : ∀ i,b≤cost i)
    (minimal : ∀ e : ℝ,0<e → e<K → ∃ i,cost i-e*x i<b) :
    ∃ i,0<x i ∧ cost i=b := by
  obtain ⟨i,h⟩ := minimal (K/2) (by linarith) (by linarith)
  have pos (i : V) (e : ℝ) (a : cost i-e*x i<b) : 0<x i := by
    rcases (slope i).eq_or_lt with r|r
    · rw [←r,mul_zero] at a;linarith [feasible i]
    exact r
  let F := univ.filter fun j => 0<x j
  obtain ⟨j,hj,m⟩ := exists_min_image F (fun j => (cost j-b)/x j)
    ⟨i,mem_filter.mpr ⟨mem_univ _,pos _ _ h⟩⟩
  have p := (mem_filter.mp hj).2
  refine ⟨j,p,le_antisymm ?_ (feasible j)⟩
  by_contra! gt
  let r := (cost j-b)/x j
  have rp : 0<r := div_pos (sub_pos.mpr gt) p
  obtain ⟨k,hk⟩ := minimal (min r (K/2)) (lt_min rp (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have pk := pos k _ hk
  have a : r≤(cost k-b)/x k := m k (mem_filter.mpr ⟨mem_univ _,pk⟩)
  linarith [(le_div_iff₀ pk).mp a,mul_le_mul_of_nonneg_right (min_le_left r (K/2)) pk.le]

theorem U9 (k A S : ℝ) (kp : 0<k) : (S-k*A)*A≤S^2/(4*k) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (S-2*k*A)]

theorem U9coeff (k I l r z : ℝ) (kl : 3/8≤k) (iu : I≤2/5)
    (ll : 2/25≤l) (lu : l≤1/4) (rn : 0≤r) (ru : r≤9/200)
    (sq : 8*k*z^2≤l*I) : z+r*I/(2*k*l)≤1/2 := by
  have lp : 0<l := by linarith
  have kp : 0<k := by linarith
  have a : z≤1/5 := by
    by_contra! e
    linarith [mul_self_lt_mul_self (show (0:ℝ)≤1/5 by norm_num) e,
      mul_le_mul_of_nonneg_right kl (sq_nonneg z),mul_le_mul_of_nonneg_left iu lp.le]
  have h : r*I/(2*k*l)≤3/10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left iu rn,mul_le_mul_of_nonneg_right kl lp.le]
  linarith

end AuditXXI
