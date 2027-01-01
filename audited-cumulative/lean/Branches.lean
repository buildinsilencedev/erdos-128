import Inverse
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def goal (A : V → V → ℝ) (W D : V → ℝ) :=
  ∃ h, (∑ i,h i)=0 ∧ (∀ i,|h i| ≤ W i) ∧ H A D h ≤ -δ*norm W h ∧ H A D h ≤ -(1/10^15)

theorem low {A : V → V → ℝ} {W x π D : V → ℝ} {u : ℝ}
    (p : ∀ i,0<W i) (v : legal W x)
    (pm : ∑ i,π i=1) (pn : ∀ i,0<π i) (cap : ∀ i,δ*π i ≤ u*W i)
    (uu : u ≤ 1+δ) (cost : 4/25 ≤ B A x x)
    (e : B A π π-u=B A x x+H A D (π-x)+δ*(norm W π-2))
    (test : B A π π-u ≤ b) : goal A W D := by
  have n : norm W (π-x) ≤ norm W π+2 := by
    have a (i) : ((π-x) i)^2/W i ≤ π i^2/W i+2*x i := by
      have := p i
      simp only [Pi.sub_apply]
      field_simp
      nlinarith [mul_nonneg (pn i).le (v.2 i).1,
        mul_nonneg (v.2 i).1 (sub_nonneg.mpr (v.2 i).2)]
    have k := sum_le_sum (s:=univ) fun i _ => a i
    rw [sum_add_distrib,←mul_sum,v.1] at k
    simpa [norm] using k
  have nn : 0 ≤ norm W π := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (p i).le
  obtain ⟨q,r⟩ := scales A D W (π-x) (δ/2)
  refine ⟨fun i => δ/2*(π-x) i,?_,?_,?_,?_⟩
  · change ∑ i,δ/2*(π-x) i=0
    simp [←mul_sum,sum_sub_distrib,pm,v.1]
  · intro i
    simp only [Pi.sub_apply]
    have a := (cap i).trans (mul_le_mul_of_nonneg_right uu (p i).le)
    unfold δ at *
    exact abs_le.mpr ⟨by linarith [(v.2 i).2,pn i,p i],by linarith [(v.2 i).1,p i]⟩
  · rw [q,r]
    unfold δ b at *
    linarith
  rw [q]
  unfold δ b at *
  linarith

def supply (A : V → V → ℝ) (π : V → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (y : I → V → ℝ),
    (∀ i,0 ≤ a i) ∧ (∑ i,a i) ≤ 13 ∧
    (∀ i, (∑ j,y i j)=0 ∧ ∀ j,|y i j| ≤ 2*π j) ∧
    (B A π π)^3 ≤ (∑ i,a i*norm π (y i)) ∧
    0 ≤ ∑ i,a i*(-B A (y i) (y i)-(B A π π-c)*norm π (y i))

theorem high {A : V → V → ℝ} {W π D : V → ℝ} {u : ℝ}
    (p : ∀ i,0<W i) (pn : ∀ i,0<π i) (cap : ∀ i,δ*π i ≤ u*W i)
    (du : δ ≤ u) (eq : ∀ i,(D i+δ/W i)*π i=u)
    (rho : B A π π ≤ 1/2) (test : b < B A π π-u) (s : supply A π) :
    goal A W D := by
  obtain ⟨I,inst,a,y,n,m,h,f,g⟩ := s
  let r := B A π π
  have dp : 0<δ := by norm_num [δ]
  have up := dp.trans_le du
  have t : b < r := by unfold r; linarith
  have bp : 0<b := by norm_num [b]
  have big : b^3 < r^3 := pow_lt_pow_left₀ t bp.le (by decide)
  have pay (v : V → ℝ) : H A D v+δ*norm W v=B A v v+u*norm π v := by
    unfold H norm
    rw [add_assoc,mul_sum,mul_sum,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have := p i
    have := pn i
    rw [←eq i]
    field_simp
  let L := 4*δ*b^3/13
  have choose : ∃ i, H A D (y i)+δ*norm W (y i) < -L := by
    by_contra! bad
    have z (i) : a i*(-B A (y i) (y i)-(B A π π-c)*norm π (y i))+
        4*δ*(a i*norm π (y i)) ≤ a i*L := by
      apply le_trans (le_of_eq (by ring :
        _ = a i*(-B A (y i) (y i)-(B A π π-c)*norm π (y i)+4*δ*norm π (y i))))
      apply mul_le_mul_of_nonneg_left _ (n i)
      have l := bad i
      rw [pay] at l
      have e : 0 ≤ norm π (y i) := sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (pn j).le
      have w : 0 ≤ B A π π-c-4*δ-u := by unfold c δ; unfold b at test; linarith
      linarith only [l,mul_nonneg w e]
    have z' := sum_le_sum (s:=univ) fun i _ => z i
    rw [sum_add_distrib,←mul_sum,←sum_mul] at z'
    have w := z'.trans (mul_le_mul_of_nonneg_right m (by unfold L; positivity))
    unfold L at w
    exact (not_lt.mpr (by linarith only [w,g] : 4*δ*(∑ i,a i*norm π (y i)) ≤ 4*δ*b^3))
      (mul_lt_mul_of_pos_left (big.trans_le f) (by positivity))
  obtain ⟨i,hi⟩ := choose
  let k := δ/(2*u)
  have kp : δ < k := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos dp (show 0<1-2*u by linarith)]
  have ka := dp.trans kp
  obtain ⟨q,w⟩ := scales A D W (y i) k
  refine ⟨fun j => k*y i j,by rw [←mul_sum,(h i).1,mul_zero],?_,?_,?_⟩
  · intro j
    rw [abs_mul,abs_of_pos ka]
    apply le_trans (mul_le_mul_of_nonneg_left ((h i).2 j) ka.le)
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [cap j]
  · rw [q,w]
    have l : 0<L := by unfold L; positivity
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k)
      (show H A D (y i)+δ*norm W (y i) ≤ 0 by linarith)]
  rw [q]
  have nn : 0 ≤ norm W (y i) := sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (p j).le
  have z : H A D (y i) < -L := by linarith [mul_nonneg dp.le nn]
  have l : 0<L := by unfold L; positivity
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le kp.le 2) l.le
  have cst : (1:ℝ)/10^15 < δ^2*L := by norm_num [L,δ,b]
  linarith only [e,cst,mul_le_mul_of_nonneg_left z.le (sq_nonneg k)]

theorem stationary {A : V → V → ℝ} {W x : V → ℝ} {l : ℝ}
    (sym : ∀ i j,A i j=A j i) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (p : ∀ i,0<W i) (m : ∑ i,W i=1) (v : legal W x) (q : price A W x l)
    (cost : 4/25 ≤ B A x x)
    (list : ∀ π : V → ℝ,(∀ i,0<π i) → (∑ i,π i)=1 →
      b < B A π π → B A π π ≤ 1/2 ∧ supply A π) : goal A W (gap A W x l) := by
  have t (i) : 0 ≤ T A x i ∧ T A x i ≤ 1 := by
    constructor
    · exact sum_nonneg fun j _ => mul_nonneg
        (by rcases bin i j with e|e <;> simp [e]) (v.2 j).1
    rw [←v.1]
    exact sum_le_sum fun j _ => mul_le_of_le_one_left (v.2 j).1
      (by rcases bin i j with e|e <;> simp [e])
  have lp : 0 ≤ l := by
    by_contra! h
    have e := sum_nonpos (s:=univ) (f:=x) fun i _ =>
      le_of_not_gt (fun a => not_lt.mpr ((t i).1.trans ((q i).1 a)) h)
    linarith [v.1]
  have lu : l ≤ 1 := by
    by_contra! h
    have e := sum_le_sum (s:=univ) fun i _ => show 2*W i ≤ x i from
      le_of_not_gt (fun a => not_lt.mpr (((q i).2 a).trans (t i).2) h)
    rw [←mul_sum,m,v.1] at e
    norm_num at e
  have d (i) : 0 ≤ gap A W x l i ∧ gap A W x l i*W i ≤ 1 := by
    unfold gap
    rw [div_mul_cancel₀ _ (p i).ne']
    exact ⟨div_nonneg (abs_nonneg _) (p i).le,abs_le.mpr
      ⟨by linarith [(t i).1],by linarith [(t i).2]⟩⟩
  obtain ⟨u,π,du,uu,pn,pm,eq,cap⟩ := inverse W _ p m d
  rcases le_or_gt (B A π π-u) b with h|h
  · exact low p v pm pn cap uu cost (inverseExpansion sym p m v q π pm u eq) h
  have a := list π pn pm (by unfold δ at du; linarith)
  exact high p pn cap du eq a.1 h a.2

end CenterXI
