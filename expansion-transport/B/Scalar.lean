import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- Homogeneous version of §4. No division by the gap is needed.
   Price m a v E means that the listed quota estimate pays E for m/2+v.
   The estimate for a full piece is also the Mantel bound. -/
namespace Astra
inductive Price (m a : ℝ) : ℝ → ℝ → Prop
| half : Price m a 0 (m^2/50)
| full : Price m a (m/2) (m^2/4)
| deg (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ m/2) : Price m a v ((m-2*v)^2/50 + a*v)
| mantel (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ m/2) : Price m a v ((m-2*v)^2/50 + m*v/2)
| large (v : ℝ) (lo : m/10 ≤ v) (hi : v ≤ m/2) : Price m a v (m*v/2)
| thin (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ m/10) : Price m a v (5*(m+2*v)^2/144)

private theorem boost {T t p D z E : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hT : T = t+2*p) (hdt : D ≤ z/8)
    (hz : z ≤ t) (h : t^2-50*E ≥ t*(D-p/4)) : T*D ≤ T^2-50*E := by
  subst T
  nlinarith only [h, mul_le_mul_of_nonneg_left (show D ≤ t/8 by linarith) hp,
    mul_nonneg ht hp, sq_nonneg p]

private theorem smallX {x y p q T D e a : ℝ}
    (hx : 0 ≤ x) (_hp : 0 ≤ p) (hq : 0 < q) (hz : 8*q ≤ x+y)
    (hT : T = x+y+2*q+2*p) (hD : 4*D ≤ x+p-3*q) (hd : 0 ≤ D)
    (hs : x < 2*q) (he : 0 ≤ e)
    (ha : 3*T*(a+p-2*T/5) ≤ 20*e)
    (hf : T^2 < 50*(x^2/4 + ((y-2*(q-x/2))^2/50 + a*(q-x/2)) + e)) :
    T*D < 50*e := by
  have ht : 10*q ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have herr : (a+p-2*T/5)*(q-x/2) ≤ 2*e/3 := by
    by_cases h : a+p-2*T/5 ≤ 0
    · linarith only [he,mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ q-x/2 by linarith)]
    · have h' := mul_le_mul_of_nonneg_left (show q-x/2 ≤ T/10 by linarith) (le_of_not_ge h)
      nlinarith only [h',ha]
  have hbase : 0 < q^2 + 22*x*q/100 - 7*x^2/100 + 12*x*(x+y-8*q)/100 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hz),sq_pos_of_pos hq,
      mul_nonneg hx (show 0 ≤ 22*q-7*x by linarith)]
  have hdif := mul_le_mul_of_nonneg_right hD ht'.le
  have hrest := mul_nonneg (show 0 ≤ x+p-3*q by linarith)
    (show 0 ≤ (x+y+2*q+2*(3*q-x))/25+(q-x/2)/5 by linarith)
  have htd := mul_nonneg ht'.le hd
  rw [hT] at hf herr hdif htd ⊢
  nlinarith only [hf,herr,hbase,hdif,hrest,htd,he]

private theorem six {m a q : ℝ} (hq : 0 < q) (h : 4*q ≤ m) (h' : m ≤ 6*q) :
    ∃ E, Price m a (q/2) E ∧ E ≤ m*q/4 + max 0 (m-5*q)*q/4 := by
  by_cases hm : m ≤ 5*q
  · refine ⟨_, .large _ (by linarith) (by linarith), ?_⟩
    rw [max_eq_left (by linarith : m-5*q ≤ 0)]
    linarith
  · refine ⟨_, .thin _ (by linarith) (by linarith), ?_⟩
    rw [max_eq_right (by linarith : 0 ≤ m-5*q)]
    nlinarith only [mul_nonneg (show 0 ≤ m-5*q by linarith)
      (show 0 ≤ 37*q-5*m by linarith)]

private theorem middle {p q D H u : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hd : 0 ≤ D) (hd' : 8*D ≤ u) (hu : u ≤ 2*q)
    (hh : 0 ≤ H) (hh' : H ≤ 2*q-u/2) (hh'' : H ≤ q+p+u/2-4*D) :
    (10*q+u+2*p)*D ≤ (10*q+u+2*p)^2 -
      50*((8*q+u)*q/4+H*(u/20-q/10+H/10)) := by
  have hu0 : 0 ≤ u := by linarith
  let slack (t : ℝ) := (10*q+u+2*p)^2 -
    50*((8*q+u)*q/4+t*(u/20-q/10+t/10)) - (10*q+u+2*p)*D
  have h0 : 0 ≤ slack 0 := by
    dsimp [slack]
    nlinarith only [mul_nonneg hp hu0,mul_nonneg hp hq.le,mul_nonneg hu0 hq.le,
      sq_nonneg p,sq_nonneg u,mul_nonneg (show 0 ≤ 10*q+u+2*p by linarith)
        (show 0 ≤ u-8*D by linarith)]
  have hend : ∃ K, H ≤ K ∧ 0 ≤ slack K := by
    by_cases h : u ≤ 3*q/2 ∧ p ≤ q
    · refine ⟨_,hh'',?_⟩
      dsimp [slack]
      nlinarith only [mul_nonneg hd (show 0 ≤ 20*q+58*u+76*p-160*D by linarith),
        mul_nonneg hp (show 0 ≤ 70*q-7*u-2*p by linarith [h.1,h.2]),
        mul_nonneg hu0 (show 0 ≤ 5*q-3*u by linarith [h.1])]
    · refine ⟨_,hh',?_⟩
      have h1 := mul_nonneg (show 0 ≤ 10*q+u+2*p by linarith)
        (show 0 ≤ q-4*D by linarith)
      have h2 := mul_nonneg (show 0 ≤ 2*q-u by linarith) hq.le
      have h3 : 0 ≤ (10*u-13*q+39*p)*q := by
        apply mul_nonneg _ hq.le
        by_cases h4 : u ≤ 3*q/2
        · have h5 : q < p := lt_of_not_ge (fun h6 => h ⟨h4,h6⟩)
          linarith
        · linarith
      dsimp [slack]
      nlinarith only [h1,h2,h3,sq_nonneg p,sq_nonneg u,mul_nonneg hp hu0,mul_nonneg hp hq.le]
  obtain ⟨K,hK,hendK⟩ := hend
  by_cases hs : u/20-q/10+H/10 ≤ 0
  · dsimp [slack] at h0
    nlinarith only [h0,mul_nonpos_of_nonneg_of_nonpos hh hs]
  · dsimp [slack] at hendK
    nlinarith only [hendK,mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ u/20-q/10+H/10+K/10 by linarith)]

/-- Five cases, including both zero-price boundaries of the positive gap regime. -/
theorem fiveCases {x y p q T D e a b : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) (hq : 0 < q)
    (hT : T = x+y+2*q+2*p) (hD : 4*D ≤ x+p-3*q) (hd : 0 ≤ D)
    (hz : 8*D ≤ x+y-8*q) (he : 0 ≤ e)
    (ha : T^2 < 50*e ∨ 3*T*(b+p-2*T/5) ≤ 20*e)
    (hf : ∀ v w E F, v+w=q → Price x a v E → Price y b w F → T^2 < 50*(E+F+e)) :
    T*D < 50*e := by
  have ht : 0 ≤ T := by linarith
  have hz' : 8*q ≤ x+y := by linarith
  by_cases h1 : x < 2*q
  · rcases ha with h|h
    · nlinarith only [h,mul_le_mul_of_nonneg_left (show D ≤ T by linarith) ht]
    · exact smallX hx hp hq hz' hT hD hd h1 he h
        (hf _ _ _ _ (by linarith : x/2+(q-x/2) = q) .full
          (.deg _ (by linarith) (by linarith)))
  have step (v w E F : ℝ) (hv : v+w=q) (hX : Price x a v E) (hY : Price y b w F)
      (h : (x+y+2*q)^2 - 50*(E+F) ≥ (x+y+2*q)*(D-p/4)) : T*D < 50*e := by
    have h' := boost (z := x+y) hp (show 0 ≤ x+y+2*q by linarith) hT
      (by linarith) (by linarith) h
    linarith only [h',hf v w E F hv hX hY]
  have ht' : 0 ≤ x+y+2*q := by linarith
  have hA := mul_le_mul_of_nonneg_left (show D-p/4 ≤ (x-3*q)/4 by linarith) ht'
  have hB := mul_le_mul_of_nonneg_left (show D-p/4 ≤ (x+y-8*q)/8 by linarith) ht'
  have hC := mul_nonneg (show 0 ≤ 7*x+19*q by linarith) (sub_nonneg.mpr hxy)
  by_cases h2 : 10*q < x
  · apply step q 0 _ _ (by ring) (.mantel _ hq.le (by linarith)) .half
    nlinarith only [hA,hC,mul_nonneg hx (show 0 ≤ x-8*q by linarith),sq_nonneg q]
  by_cases h3 : 6*q ≤ y
  · apply step q 0 _ _ (by ring) (.large _ (by linarith) (by linarith)) .half
    by_cases hy : y ≤ 7*q
    · nlinarith only [hB, mul_nonneg (sub_nonneg.mpr h3)
        (show 0 ≤ 14*x+32*q-y by linarith), sq_nonneg (7*x-39*q),sq_nonneg q]
    · nlinarith only [hA, mul_nonneg (show 0 ≤ 7*x+19*q by linarith)
        (show 0 ≤ y-7*q by linarith), sq_nonneg (3*x-17*q),sq_nonneg q]
  by_cases h4 : 10*q ≤ x+y
  · obtain ⟨E,hE,he'⟩ := six (m := x) (a := a) hq (by linarith) (by linarith)
    obtain ⟨F,hF,hf'⟩ := six (m := y) (a := b) hq (by linarith) (by linarith)
    apply step (q/2) (q/2) E F (by ring) hE hF
    have hm : max 0 (x-5*q) + max 0 (y-5*q) ≤ x+y-9*q := by
      simp only [max_def]; split <;> split <;> linarith
    nlinarith only [hB,he',hf',mul_le_mul_of_nonneg_right hm hq.le,
      sq_nonneg (7*(x+y-10*q)-11*q),sq_nonneg q]
  · have h' := middle (H := (y-x)/2) (u := x+y-8*q) hp hq hd hz
      (by linarith) (by linarith) (by linarith) (by linarith)
    have h'' := hf (q-y/10) (y/10) _ _ (by ring) (.large _ (by linarith) (by linarith))
      (.large _ le_rfl (by linarith))
    rw [hT] at h'' ⊢
    nlinarith only [h',h'']

/-- Unit mass endpoints and interpolation. Proper-piece hypotheses are
    unnecessary in the only degenerate case y = 1. -/
theorem scalarCut {x y p c e ec a b θ : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hT : x+y+p+c=1) (he : 0 ≤ e) (hec : ec ≤ 2*(x+c)/5)
    (hfirst : y < 1 → 1 < x^2+y^2+20*max 0 ((c-p)/2)+50*e)
    (ha : 1 < 50*e ∨ 3*(b+p-2/5) ≤ 20*e)
    (hf : y < 1 → ∀ v w E F, v+w=(c-p)/2 → Price x a v E → Price y b w F →
      1 < 50*(E+F+e))
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    -(c-p)/2 + θ*min (x+y) (2*x+p+c)/8 + (1-θ)*ec/8 ≤ 50*e ∧
      (0 < -(c-p)/2 + min (x+y) (2*x+p+c)/8 ∨
       (p < c ∧ 0 ≤ -(c-p)/2 + min (x+y) (2*x+p+c)/8) →
       -(c-p)/2 + min (x+y) (2*x+p+c)/8 < 50*e) := by
  let D := -(c-p)/2 + min (x+y) (2*x+p+c)/8
  have hd1 : D ≤ -(c-p)/2+(x+y)/8 := by
    dsimp [D]; linarith only [min_le_left (x+y) (2*x+p+c)]
  have hd2 : D ≤ -(c-p)/2+(2*x+p+c)/8 := by
    dsimp [D]; linarith only [min_le_right (x+y) (2*x+p+c)]
  have h0 : x+p+c-20*max 0 ((c-p)/2) ≤ 50*e := by
    by_cases hy : y < 1
    · nlinarith only [hfirst hy,hT,mul_nonneg hx (sub_nonneg.mpr hxy),
        mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 1-y-x by linarith)]
    · linarith [le_max_left (0:ℝ) ((c-p)/2)]
  have hz : -(c-p)/2+ec/8 ≤ 50*e := by
    rw [max_def] at h0
    split at h0 <;> linarith
  have h1 : 0 < D ∨ (p < c ∧ 0 ≤ D) → D < 50*e := by
    intro h
    have hy : y < 1 := by rcases h with h|h <;> linarith
    by_cases hq : p < c
    · have h' := fiveCases (T := 1) (q := (c-p)/2) (D := D) (e := e) (a := a) (b := b)
        hx hxy hp (by linarith) (by linarith) (by linarith)
        (by rcases h with h|h <;> linarith) (by linarith) he
        (by simpa using ha) (by simpa using hf hy)
      simpa using h'
    · have hs := hfirst hy
      rw [max_eq_left (by linarith : (c-p)/2 ≤ 0)] at hs
      nlinarith only [hs,hT,mul_nonneg hx (sub_nonneg.mpr hxy),
        mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 1-y-x by linarith),hd2,hx,hp,hc]
  have hu : D ≤ 50*e := by
    by_cases h : 0 < D
    · exact (h1 (.inl h)).le
    · linarith
  refine ⟨?_,h1⟩
  dsimp [D] at hu
  nlinarith only [mul_le_mul_of_nonneg_left hu ht,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht')]

#print Price
#check @fiveCases
#print axioms fiveCases
#check @scalarCut
#print axioms scalarCut
end Astra
