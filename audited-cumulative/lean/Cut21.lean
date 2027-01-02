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

theorem splitProduct (x y : ℝ) (a : 0≤x ∧ x≤1) (b : 0≤y ∧ y≤1)
    (one : x=0 ∨ x=1 ∨ y=0 ∨ y=1) : max 0 (x+y-1)=x*y := by
  rcases one with rfl|rfl|rfl|rfl
  · rw [zero_mul,max_eq_left (by linarith)]
  · rw [one_mul,max_eq_right (by linarith)];ring
  · rw [mul_zero,max_eq_left (by linarith)]
  rw [mul_one,max_eq_right (by linarith)];ring

theorem twoSplit : max (0:ℝ) (1/2+1/2-1)<(1/2)*(1/2) := by norm_num

theorem C23 (x t r J D : ℝ) (box : 0≤x ∧ x≤1) (price : 0≤t ∧ t≤1/4)
    (rn : 0≤r) (jn : 0≤J) (pay : D≤J+t*r) :
    4*D*(t*x)-J≤t*x*r := by
  have h := mul_le_mul_of_nonneg_left pay (mul_nonneg price.1 box.1)
  have b := mul_le_mul_of_nonneg_right price.2 (mul_nonneg (mul_nonneg price.1 box.1) rn)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul price.2 box.2 box.1 (by norm_num))
    jn
  linarith

theorem C21 (D a M g C s : ℝ) (gp : 0<g) (load : 4*D*a-M≤s)
    (cost : g*s≤C*M) : D*a≤M/4+C/(4*g)*M := by
  field_simp
  linarith [mul_le_mul_of_nonneg_left load gp.le]

theorem C22 (D a M g C : ℝ) (gp : 0<g) (gu : g≤1) (mn : 0≤M)
    (dn : 0≤D) (du : D≤1/20) (cu : C≤13/10) (p : 1/25-4*M≤a)
    (bound : D*a≤M/4+C/(4*g)*M) : g*D/20≤M := by
  field_simp at bound
  have u : C+g+16*g*D≤16/5 := by linarith [mul_le_mul_of_nonneg_left du gp.le]
  linarith [mul_le_mul_of_nonneg_right u mn,mul_le_mul_of_nonneg_left p (mul_nonneg gp.le dn)]

theorem quotaSide (b l d q r a z : ℝ) (gap : b=l+d) (low : q<d) (price : r<d)
    (surplus : 0<z)
    (segment : ∀ t : ℝ,0≤t → t≤1 → (1-t)*a+t*z=0 → b≤l+(1-t)*q+t*r) : 0<a := by
  by_contra! h
  have u : 0<z-a := by linarith
  have y : 0≤ -a/(z-a) := div_nonneg (by linarith) u.le
  have v : -a/(z-a)≤1 := by rw [div_le_iff₀ u];linarith
  have s := segment _ y v (by field_simp;ring)
  linarith [mul_lt_mul_of_pos_left low (show 0<1- -a/(z-a) by
      have e : -a/(z-a)<1 := by rw [div_lt_iff₀ u];linarith
      linarith),mul_le_mul_of_nonneg_left price.le y]

theorem C25 (d M a l : ℝ) (lp : 0<l) (small : M≤d/1000)
    (trim : d≤100*M+l*a) : 9*d/(10*l)≤a := by
  rw [div_le_iff₀ (by positivity)];linarith

theorem retained (M d a : ℝ) (small : M≤d/1000) (dp : 0<d)
    (du : d≤1/20) (lower : 1/25-4*M≤a) :
    1/50<a-2*(13/10)*M/d-(13/10)/100 := by
  have e : 2*(13/10)*M/d≤26/10000 := by rw [div_le_iff₀ dp];linarith
  linarith

theorem E22 (b p q K x y u v : ℝ) (base : q≤p) (bound : b≤q+K*x*y)
    (kn : 0≤K) (bx : 0≤x ∧ x≤u) (byy : 0≤y ∧ y≤v) : b-p≤K*u*v := by
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul bx.2 byy.2 byy.1 (bx.1.trans bx.2)) kn]

omit [Fintype V] in
theorem E24 (Q x : V → ℝ) (K b : ℝ) (lower : ∀ i,b≤Q i+K*x i)
    (hit : ∃ i,0<x i ∧ Q i+K*x i=b) :
    (∀ i,0<x i → (b-Q i)/x i≤K) ∧ ∃ i,0<x i ∧ (b-Q i)/x i=K := by
  constructor
  · intro i h
    rw [div_le_iff₀ h];linarith [lower i]
  obtain ⟨i,h,e⟩ := hit
  exact ⟨i,h,by rw [div_eq_iff h.ne'];linarith⟩

theorem E28 (b L r s Q M a : ℝ) (eq : M=b-s*(L+r*Q)) (bound : a≤b-s*L) :
    a-s*r*Q≤M := by linarith

theorem edgeWitness (p x y : V → ℝ) (a : ℝ) (pn : ∀ i,0≤p i) (tot : ∑ i,p i=1)
    (box : ∀ i,0≤x i ∧ x i≤1 ∧ 0≤y i ∧ y i≤1)
    (floor : a≤∑ i,p i*(x i*y i)) : ∃ i,0<p i ∧ a≤x i ∧ a≤y i := by
  by_contra! e
  obtain ⟨i,h⟩ : ∃ i,0<p i := by
    by_contra! z
    linarith [sum_nonpos (s:=univ) fun k _ => z k]
  have l (j : V) (u : 0<p j) : x j*y j<a := by
    obtain ⟨n,b,m,c⟩ := box j
    rcases lt_or_ge (x j) a with g|g
    · linarith [mul_le_mul_of_nonneg_left c n]
    linarith [e j u g,mul_le_mul_of_nonneg_right b m]
  have v : ∑ j,p j*(x j*y j)<∑ j,p j*a := by
    refine sum_lt_sum ?_ ⟨i,mem_univ _,mul_lt_mul_of_pos_left (l i h) h⟩
    intro j _
    rcases (pn j).eq_or_lt with f|f
    · rw [←f,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (l j f).le f.le
  rw [←sum_mul,tot,one_mul] at v
  exact floor.not_gt v

theorem simultaneous (p q k : V → ℝ) (M d : ℝ)
    (pos : 0<M) (dp : 0<d) (small : M≤d/1000) (du : d≤1/20)
    (pn : ∀ i,0≤p i) (qn : ∀ i,0≤q i) (kn : ∀ i,0≤k i)
    (paid : ∑ i,p i*q i≤13/10*M) (cut : ∑ i,p i*k i≤13/10*M) :
    ∀ f : V → ℝ, (∀ i,0≤f i ∧ f i≤1) →
      1/25-4*M≤∑ i,p i*f i →
      1/50<∑ i,if q i<d/2 ∧ k i≤100*M then p i*f i else 0 := by
  intro f box lower
  have cost : ∑ i,p i*f i ≤
      (∑ i,if q i<d/2 ∧ k i≤100*M then p i*f i else 0) +
       (∑ i,p i*q i)*2/d+(∑ i,p i*k i)/(100*M) := by
    rw [sum_mul,sum_div,sum_div,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have a := pn i
    have b := kn i
    have c := qn i
    have h := mul_le_mul_of_nonneg_left (box i).2 a
    have x : 0≤p i*q i*2/d := by positivity
    have y : 0≤p i*k i/(100*M) := by positivity
    split
    · linarith
    next z =>
      rcases lt_or_ge (q i) (d/2) with l|l
      · have t : p i≤p i*k i/(100*M) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun e => z ⟨l,e⟩)) a
        linarith
      have t : p i≤p i*q i*2/d := by
        rw [le_div_iff₀ dp];linarith [mul_le_mul_of_nonneg_left l a]
      linarith
  have x : (∑ i,p i*q i)*2/d≤2*(13/10)*M/d :=
    div_le_div_of_nonneg_right (by linarith) dp.le
  have y : (∑ i,p i*k i)/(100*M)≤(13/10)/100 := by
    rw [div_le_iff₀ (by positivity)];linarith
  linarith [retained M d _ small dp du lower]

end AuditXXI
