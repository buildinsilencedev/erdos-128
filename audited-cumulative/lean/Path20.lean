import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXX
open Finset Classical Filter Topology
set_option maxHeartbeats 2000000
variable {V E : Type} [Fintype V] [Fintype E]

theorem D2 (q l a x : ℝ) (p : 0<x) (u : x<a) :
    q-2*l*x+x^2-(l-x)*(a-2*x)=q-l*a+a*x-x^2 ∧ q-l*a<q-l*a+a*x-x^2 := by
  constructor
  · ring
  linarith [mul_pos p (sub_pos.mpr u)]

theorem D3 (q E t s N x y f : ℝ) (deg : 2*q+E=t*s) :
    t*(N-s)-E=t*(N-2*s)+2*q ∧
    q+y+f+t*(N/2-s-x)=y+(t*(N-s)-E)/2-(t*x-f) := by
  constructor <;> linarith

theorem D4 (N s : ℝ) (np : 0<N) (su : s≤N)
    (cut : 1/25*N^2≤(117/2500-1/4098838)*(N-s)^2) :
    s<151*N/2000 := by
  by_contra! h
  have g := mul_self_le_mul_self (sub_nonneg.mpr su) (show N-s≤1849*N/2000 by linarith)
  linarith [sq_pos_of_pos np]

theorem D5 (v K W : V → ℝ) (pos : ∀ i,0<v i) (box : ∀ i,0≤K i ∧ K i≤v i*W i) :
    let X := fun i => K i/v i
    (∀ i,0≤X i ∧ X i≤W i) ∧ (∑ i,v i*X i)=∑ i,K i := by
  refine ⟨fun i => ⟨div_nonneg (box i).1 (pos i).le,(div_le_iff₀ (pos i)).mpr ?_⟩,?_⟩
  · rw [mul_comm];exact (box i).2
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ (pos i).ne'

theorem D6 (x w : E → ℝ) (p N T : ℝ) (tp : 0<T) (np : 0<N)
    (xn : ∀ i,0≤x i) (budget : (∑ i,w i*x i)≤p*T^2)
    (strict : p*N^2<∑ i,x i) :
    ∃ i,0<x i ∧ w i<(T/N)^2 := by
  by_contra! h
  have b : (T/N)^2*(∑ i,x i)≤p*T^2 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) budget
    rcases (xn i).eq_or_lt with a|a
    · rw [←a];simp
    exact mul_le_mul_of_nonneg_right (h i a) a.le
  have u := mul_lt_mul_of_pos_left strict (show 0<(T/N)^2 by positivity)
  rw [show (T/N)^2*(p*N^2)=p*T^2 by field_simp] at u
  exact u.not_ge b

theorem D7 (x u v : E → ℝ) (t c : ℝ) (tp : 0<t)
    (h : (∑ i,(t-u i)*(t-v i)*x i)<c*(∑ i,x i)) :
    (t-c/t)*(∑ i,x i)<∑ i,(u i+v i-u i*v i/t)*x i := by
  have e (i : E) : (u i+v i-u i*v i/t)*x i=t*x i-(t-u i)*(t-v i)*x i/t := by field_simp;ring
  simp only [e,sum_sub_distrib,←mul_sum,←sum_div]
  field_simp
  linarith

theorem D8 (l z i r L Z I R t : ℝ)
    (a : z+L=t) (b : l+i+Z=t) (c : z+r+I=t) (d : i+R=t) :
    l=R-Z ∧ r=L-I ∧ z=t-L ∧ i=t-R ∧ l+z+i+r+Z+I=2*t := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def phi (l z i r : ℝ) := l*z+i*r-l*r
def charge (L Z I R t l z i r : ℝ) := (R-Z)*l+(t-L)*z+(t-R)*i+(L-I)*r
theorem D9 (L Z I R l z i r t N m : ℝ) :
    t*(N/2-m)-charge L Z I R t L Z I R/2+charge L Z I R t l z i r =
    phi (L-l) (Z-z) (I-i) (R-r)-phi l z i r+t*((N-Z-I)/2-(m-z-i)) := by
  unfold phi charge;ring

def score (A B k c t : ℝ) := A+B*t-k*(c+2*t)^2
theorem D10 (A B k c t x y : ℝ) (kp : 0<k) (hy : y≤x)
    (slope : B≤4*k*(c+2*t)) (contact : t=y ∨ B=4*k*(c+2*t)) :
    score A B k c x≤score A B k c t := by
  unfold score
  have h : 0≤(4*k*(c+2*t)-B)*(x-t) := by
    rcases contact with h|h
    · exact mul_nonneg (sub_nonneg.mpr slope) (by linarith)
    rw [h,sub_self,zero_mul]
  linarith [
    mul_nonneg kp.le (sq_nonneg (x-t))]

theorem D10mix (A B D F k c t q : ℝ) (lo : B≤4*k*(c+2*t)) (hi : 4*k*(c+2*t)≤F)
    (a : score A B k c t=q) (b : score D F k c t=q) :
    ∃ u : ℝ,0≤u ∧ u≤1 ∧ (1-u)*B+u*F=4*k*(c+2*t) ∧
    score ((1-u)*A+u*D) ((1-u)*B+u*F) k c t=q := by
  have e : ∃ u : ℝ,0≤u ∧ u≤1 ∧ (1-u)*B+u*F=4*k*(c+2*t) := by
    rcases (lo.trans hi).eq_or_lt with h|h
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    have p := sub_pos.mpr h
    exact ⟨(4*k*(c+2*t)-B)/(F-B),div_nonneg (by linarith) p.le,
      (div_le_one p).mpr (by linarith),by field_simp;ring⟩
  obtain ⟨u,p,r,h⟩ := e
  refine ⟨u,p,r,h,?_⟩
  calc
    _=(1-u)*score A B k c t+u*score D F k c t := by unfold score;ring
    _=q := by rw [a,b];ring

theorem D11 (A B q c t : ℝ) (hit : score A B q c t=0) (slope : B=4*q*(c+2*t)) :
    A=q*(c^2-4*t^2) := by unfold score at hit;rw [slope] at hit;linarith

end AuditXX
