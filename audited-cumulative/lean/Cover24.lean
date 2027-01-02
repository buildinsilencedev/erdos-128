import InsertionMini
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace AuditXXIV
open Finset Classical
set_option maxHeartbeats 1800000
variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]

theorem G2 (x y δ : ℝ) (p : 0<x) (b : x≤2/5) (n : 0≤δ) (u : δ≤3/100)
    (branches : 33*x≤17*y ∨
      (1/2<y ∧ 1/50+δ≤(1/2-x)^2/4+x*(y-1/2)/2)) :
    (47/32+25*δ/2)*x≤y := by
  have h := mul_le_mul_of_nonneg_right u p.le
  rcases branches with a|⟨a,t⟩
  · linarith
  rcases le_total x (1/4) with l|l
  · linarith
  have k : 0≤(47/32+25*δ/2+1/2)*(x+2/5)-1 := by
    linarith [mul_nonneg n p.le]
  apply le_of_mul_le_mul_left _ p
  linarith [mul_nonneg (sub_nonneg.mpr b) k]

theorem G4 (x y : ℝ) (p : 0≤x) (h : 47/32*x≤y) :
    0≤y-x ∧ x+y≤79/15*(y-x) ∧ y≤47/15*(y-x) := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem G5 (δ b c B d : ℝ) (pos : 0<δ) (cap : δ≤3/100) (val : b=1/50+δ)
    (lo : 1≤c) (hi : c≤1+δ) (cost : B≤1/50) (tv : d≤47/15*δ) :
    δ/6<b-c^2*B-d/4 := by
  linarith [mul_le_mul_of_nonneg_left cost (sq_nonneg c),
    mul_self_le_mul_self (show 0≤c by linarith) hi,mul_le_mul_of_nonneg_left cap pos.le]

theorem G6 (g w c C k A B t ε : ℝ) (q : c*w=4/25*(C-c)) (slack : k*(1+ε-c)=0)
    (pair : g-c*w+4/25*(1-c)-t*A=B-k*(1-c)) :
    g=4/25*(C-1)+k*ε+B+t*A := by linarith

theorem G7 (x y l r k : ℝ) (h : x<y) :
    l+k*x≤r+k*y ↔ (l-r)/(y-x)≤k := by
  rw [div_le_iff₀ (sub_pos.mpr h)];constructor <;> intro e <;> linarith

theorem G10 (x y l r t a b : ℝ) (gap : a<b) (h : (33*x+17*y)/(50*(b-a))≤t)
    (lo : -17*y/50≤r) (hi : l≤33*x/50) : l+t*a≤r+t*b := by
  linarith [(div_le_iff₀ (by linarith : 0<50*(b-a))).mp h]

theorem N1 (s k δ y : ℝ) (p : 0<s)
    (trial : 1/50+δ≤1/50*(1-k*s)^2+s/2*((1-k*s)/2+y)) :
    2*δ/s+2*k/25-1/2+(k/2-k^2/25)*s≤y := by
  field_simp
  linarith

theorem N2 (x y : ℝ) (p : x≤y) (u : x≤2/5)
    (h : 1/50<1/50*(1+(17*y-33*x)/8)^2) : 33*x<17*y := by
  by_contra! e
  linarith [mul_self_le_mul_self (by linarith : 0≤1+(17*y-33*x)/8)
    (show 1+(17*y-33*x)/8≤1 by linarith)]

theorem N3 (x u v : ℝ) (n : 0<u) (a : u≤x) (h : 16*x/17<v)
    (q : 2/25*x*(1-x)<u*v) : 2/25+17/20*x<u+v := by
  have xp := n.trans_le a
  have vp : 0<v := by linarith
  rcases le_total x (2/27) with b|b
  · apply lt_of_mul_lt_mul_left _ n.le
    linarith [mul_nonneg (sub_nonneg.mpr a) (show 0≤2/25*(1-x)-u by linarith),
      mul_pos n xp]
  rcases le_total x (1/12) with c|c
  · by_contra! fail
    linarith [mul_self_le_mul_self (by positivity : 0≤u+v) fail,sq_nonneg (u-v),mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  apply lt_of_mul_lt_mul_left _ vp.le
  linarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0≤v-17/200*(1-x) by linarith),
    mul_pos vp xp]

theorem recorded (k s y m : ℝ) (l : 7≤k) (u : k≤10) (p : 0≤s)
    (h : 2*k/25-1/2+(k/2-k^2/25)*s≤y) (t : 2*k/25+17/20*y<m) :
    2*k/25+17/20*(2*k/25-1/2)<m := by
  have a : 0≤k/2-k^2/25 := by linarith [mul_le_mul_of_nonneg_left u (show 0≤k by linarith)]
  linarith [mul_nonneg a p]

theorem cycle (x y L : ℝ) (low : L=2/25*(1-(389/1000-8/27))) (p : 2*L≤x)
    (q : y<(33/16)*(389/1000-3*L)-L)
    (expansion : y≤1/2 → 33*x≤17*y) : False := by
  linarith [expansion (by linarith)]

theorem Y7 (x r s C σ d Z U : ℝ) (h : r*C=σ*d/s+Z+U) :
    x*r*C=x*Z+σ*d*(x/s)+x*U := by
  rw [mul_assoc,h];ring

theorem Y9 (x y f g z d r : ℝ) :
    -d*(x*g+y*f)-(z+d+r)*f*g= -z*f*g-d*((x+f)*(y+g)-x*y)-r*f*g := by ring

end AuditXXIV
