import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
noncomputable section
namespace AuditXXV
open Finset Classical
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V]

def G (δ s : ℝ) := (2*δ*s+s^2*(1+s)/50)/(1-s)
def L (s : ℝ) := (2/50+1/8)*s+s^2/50

theorem clip (w y u : V → ℝ) (s : ℝ)
    (box : ∀ i,y i≤w i+s*u i)
    (m : ∑ i,y i=(1+s)/2) :
    let r := ∑ i,(y i-min (y i) (w i))
    0≤r ∧ r≤s*∑ i,(if w i<y i then u i else 0) ∧
      ∑ i,min (y i) (w i)=(1+s)/2-r := by
  intro r
  refine ⟨sum_nonneg fun i _ => sub_nonneg.mpr (min_le_left _ _),?_,?_⟩
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    split
    · rename_i h
      rw [min_eq_right h.le];linarith [box i]
    · rename_i h
      simp [min_eq_left (le_of_not_gt h)]
  unfold r
  rw [sum_sub_distrib,m];ring

theorem radial (q b g : ℝ) (p : 0≤g) (cap : g≤1/150)
    (z : 4*b*g^2/(1-2*g/(1/2+g))≤q-4*b*(1/2+g)^2) :
    b*(1+2*g)/(1-2*g)≤q := by
  have h : 0<1-2*g := by linarith
  have k : 0<1-2*g/(1/2+g) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have e : b*(1+2*g)/(1-2*g)=4*b*g^2/(1-2*g/(1/2+g))+4*b*(1/2+g)^2 := by
    rw [show 1-2*g/(1/2+g)=(1-2*g)/(1+2*g) by field_simp;ring,div_div_eq_mul_div]
    field_simp;ring
  linarith

theorem O1 (q δ s r A x y : ℝ)
    (her : y≤(1+s)^2/50) (cost : x=y+q-A)
    (upper : r≤s/2 → (1/50+δ)*(1+s-2*r)/(1-s+2*r)≤x)
    (lower : s/2<r → 1/50+δ≤x+(r-s/2)/4) :
    A+(if r≤s/2 then (1/50+δ)*(1+s-2*r)/(1-s+2*r)-(1+s)^2/50-δ
        else -(2*s+s^2)/50-(r-s/2)/4)≤q-δ := by
  split
  · rename_i h;linarith [upper h]
  rename_i h;linarith [lower (lt_of_not_ge h)]

theorem drop (δ s r : ℝ) (p : s<1) (n : 0≤r) :
    (1/50+δ)*(1+s-2*r)/(1-s+2*r)-(1+s)^2/50-δ =
    G δ s-4*(1/50+δ)*r/((1-s)*(1-s+2*r)) := by
  have h : 0<1-s := by linarith
  have k : 0<1-s+2*r := by linarith
  unfold G
  field_simp;ring

theorem O2 (δ s r l u : ℝ) (p : 0<s) (h : s≤1/75) (d : 0<δ)
    (n : 0≤r) (m : r≤s*u) (ln : 0≤l)
    (small : r≤s/2 → G δ s-4*(1/50+δ)*r/((1-s)*(1-s+2*r))≤l) :
    (G δ s-l)*(1-s)^2/(4*(1/50+δ)*s)≤u := by
  have b : 0<1/50+δ := by positivity
  have a : 0<1-s := by linarith
  rw [div_le_iff₀ (by positivity : 0<4*(1/50+δ)*s)]
  rcases le_total (G δ s) l with e|e
  · have un : 0≤u := nonneg_of_mul_nonneg_right (n.trans m) p
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sq_nonneg _)).trans (by positivity)
  have k : (G δ s-l)*((1-s)*(1-s+2*r))≤4*(1/50+δ)*r ∨ s/2<r := by
    rcases le_or_gt r (s/2) with t|t
    · left
      exact (le_div_iff₀ (mul_pos a (show 0<1-s+2*r by linarith))).mp (by linarith [small t])
    exact .inr t
  have pay := mul_le_mul_of_nonneg_left m (show 0≤4*(1/50+δ) by positivity)
  rcases k with k|k
  · linarith [mul_nonneg (sub_nonneg.mpr e) (mul_nonneg a.le n)]
  have g : G δ s*(1-s)≤2*(1/50+δ)*s := by
    unfold G
    rw [div_mul_cancel₀ _ a.ne']
    linarith [mul_le_mul_of_nonneg_left (show s≤1 by linarith) p.le,
      mul_le_mul_of_nonneg_left (show s≤1 by linarith) (sq_nonneg s)]
  linarith [mul_le_mul_of_nonneg_right g a.le,mul_nonneg ln (sq_nonneg (1-s)),
    mul_nonneg b.le (sq_nonneg s),mul_lt_mul_of_pos_left k b]

theorem rebate (q R t : ℝ) (n : 0≤t) (u : t≤1) :
    min q R≤q*(1-t)+R*t := by
  rcases le_total q R with h|h
  · rw [min_eq_left h];linarith [mul_le_mul_of_nonneg_right h n]
  rw [min_eq_right h];linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr u)]

theorem O4 (q δ R : ℝ) (p : 0<δ) (d : δ≤1/75) (f : δ≤q)
    (n : 0<R) (test : ∀ s : ℝ,0<s → s≤1/75 →
      min (G δ s) (min q R-L s)≤q-δ) :
    2*δ*min δ R<q-δ := by
  let u := min δ R
  have a : 0<u := lt_min p n
  have b : u≤δ := min_le_left _ _
  have c : u≤min q R := min_le_min f le_rfl
  apply lt_of_lt_of_le _ (test u a (b.trans d))
  apply lt_min
  · unfold G
    apply (lt_div_iff₀ (by linarith : 0<1-u)).mpr
    linarith [mul_pos p (sq_pos_of_pos a),sq_pos_of_pos a,pow_pos a 3]
  unfold L
  linarith [mul_le_mul_of_nonneg_right d a.le,mul_le_mul_of_nonneg_right b a.le]

theorem O5 (π q R : V → ℝ) (δ : ℝ) (mass : ∑ i,π i=1) (n : ∀ i,0≤π i)
    (test : ∀ i,2*δ*min δ (R i)≤q i-δ) :
    2*δ*(∑ i,π i*min δ (R i))≤(∑ i,π i*q i)-δ := by
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (test i) (n i)
  simp only [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul] at h
  simpa only [mul_sum,mul_left_comm (π _) (2*δ)] using h

theorem O7 (δ x y : ℝ) (p : 0<δ) (d : δ<1/75)
    (a : 10*δ<x) (b : 10*δ<y) : 150*δ^3<2*δ*min δ (x*y) := by
  have l : 75*δ^2<min δ (x*y) := lt_min
    (by linarith [mul_lt_mul_of_pos_right d p])
    (by linarith [mul_lt_mul_of_pos_right a (show 0<y by linarith),mul_lt_mul_of_pos_left b p,sq_pos_of_pos p])
  linarith [mul_lt_mul_of_pos_left l p]

theorem O3 (q δ R s r A : ℝ) (d : 0<δ) (p : 0<s) (cap : s≤1/75)
    (n : 0≤r) (m : r≤s) (an : 0≤A) (reb : 0<r → min q R≤A)
    (h : A+(if r≤s/2 then (1/50+δ)*(1+s-2*r)/(1-s+2*r)-(1+s)^2/50-δ
        else -(2*s+s^2)/50-(r-s/2)/4)≤q-δ) :
    min (G δ s) (min q R-L s)≤q-δ := by
  rcases n.eq_or_lt with e|e
  · subst r
    rw [ite_eq_left (by linarith : (0:ℝ)≤s/2),drop δ s 0 (by linarith) le_rfl] at h
    simp only [mul_zero,zero_div,sub_zero] at h
    exact min_le_of_left_le (by linarith)
  apply min_le_of_right_le
  unfold L
  split at h
  · rename_i hr
    have k : 0<1-s+2*r := by linarith
    have lo : 1/50+δ≤(1/50+δ)*(1+s-2*r)/(1-s+2*r) :=
      (le_div_iff₀ k).mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith [reb e]
  linarith [reb e]

theorem O6 (θ k m t p q a b X gap : ℝ) (n : 0≤θ) (u : θ≤34/165)
    (sm : θ≤k*m) (s : 0≤a) (tn : 0≤t)
    (cost : X≤p*(1-θ*t)^2*((1-θ/2)/(1-θ))+θ*(1-θ*t)/(4*(1-θ))*a+
      q*(1-θ/2)^2-k*(1-θ/2)*m*a/2)
    (plus : b≤X+θ*m/2*gap-k*(θ*m/2)^2)
    (minus : b≤X-θ*m/2*gap-k*(θ*m/2)^2) :
    b≤p*(1-θ*t)^2*((1-θ/2)/(1-θ))+q*(1-θ/2)^2-k*θ^2*m^2/4-θ*m/2*|gap| := by
  have h : θ*(1-θ*t)/(4*(1-θ))≤k*(1-θ/2)*m/2 := by
    apply (div_le_iff₀ (by linarith : 0<4*(1-θ))).mpr
    have v : 1≤2*(1-θ)*(1-θ/2) := by linarith [sq_nonneg θ]
    linarith [mul_le_mul_of_nonneg_right v (n.trans sm),mul_nonneg (sq_nonneg θ) tn]
  rcases le_total 0 gap with e|e
  · rw [abs_of_nonneg e];linarith [mul_le_mul_of_nonneg_right h s]
  rw [abs_of_nonpos e];linarith [mul_le_mul_of_nonneg_right h s]

end AuditXXV
