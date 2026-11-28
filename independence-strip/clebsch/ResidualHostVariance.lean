import clebsch.ResidualVarianceRoot

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport

namespace Erdos128Research.Clebsch.ResidualHostVariance

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

/-- Perturb the uniform fraction on D toward or away from X. -/
noncomputable def centered (X D : Finset V) (v : V) : ℝ :=
  indicator X v - ((X.card : ℝ) / D.card) * indicator D v

private theorem indicator_sum (S : Finset V) : (∑ v, indicator S v) = (S.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  simp

/-- The symmetric mean cancels first-order costs, including those into
the retained seed. -/
theorem exists_centered_half (G : Finset (V × V)) (hG : Ordered G)
    (f : V → ℝ) (hf : FractionalHalf f) (X D : Finset V)
    (hXD : X ⊆ D) (hX : Independent G X) (hD : D.Nonempty)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hhost : ∀ v ∈ D, f v = p) :
    ∃ g : V → ℝ, FractionalHalf g ∧ (∀ v ∉ D, g v = f v) ∧
      energy G g ≤ energy G f -
        (min p (1-p))^2 * (((X.card : ℝ)/D.card) *
          (cross G D X - ((X.card : ℝ)/D.card)*inside G D)) := by
  let t := (X.card : ℝ) / D.card
  let d := min p (1-p)
  let h := centered X D
  let plus := fun v => f v + d*h v
  let minus := fun v => f v - d*h v
  have hD0 : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hD0).2 (by exact_mod_cast Finset.card_le_card hXD)
  have hd0 : 0 ≤ d := le_min hp.1 (sub_nonneg.mpr hp.2)
  have hd1 : d ≤ p := min_le_left _ _
  have hd2 : d ≤ 1-p := min_le_right _ _
  have hzero (v : V) (hv : v ∉ D) : h v = 0 := by
    have hvX : v ∉ X := fun hx => hv (hXD hx)
    simp [h,centered,indicator,hv,hvX]
  have hbox (v : V) (hv : v ∈ D) : -1 ≤ h v ∧ h v ≤ 1 := by
    change -1 ≤ indicator X v - t * indicator D v ∧
        indicator X v - t * indicator D v ≤ 1
    by_cases hx : v ∈ X <;> simp [indicator,hv,hx] <;>
      (constructor <;> linarith only [ht0,ht1])
  have hsum : (∑ v, h v) = 0 := by
    have hh : h = fun v => indicator X v - t * indicator D v := rfl
    rw [hh,Finset.sum_sub_distrib, ← Finset.mul_sum, indicator_sum, indicator_sum]
    dsimp [t]
    rw [div_mul_cancel₀ _ hD0.ne',sub_self]
  have hplus : FractionalHalf plus := by
    refine ⟨?_,?_⟩
    · intro v
      by_cases hv : v ∈ D
      · obtain ⟨hl,hu⟩ := hbox v hv
        change 0 ≤ f v + d*h v ∧ f v + d*h v ≤ 1
        rw [hhost v hv]
        have h1 := mul_le_mul_of_nonneg_left hl hd0
        have h2 := mul_le_mul_of_nonneg_left hu hd0
        constructor <;> linarith only [h1,h2,hd1,hd2]
      · simpa [plus,hzero v hv] using hf.1 v
    · simp only [plus,Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,add_zero,hf.2]
  have hminus : FractionalHalf minus := by
    refine ⟨?_,?_⟩
    · intro v
      by_cases hv : v ∈ D
      · obtain ⟨hl,hu⟩ := hbox v hv
        change 0 ≤ f v - d*h v ∧ f v - d*h v ≤ 1
        rw [hhost v hv]
        have h1 := mul_le_mul_of_nonneg_left hl hd0
        have h2 := mul_le_mul_of_nonneg_left hu hd0
        constructor <;> linarith only [h1,h2,hd1,hd2]
      · simpa [minus,hzero v hv] using hf.1 v
    · simp only [minus,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_zero,sub_zero,hf.2]
  have hhsel : h = selection X ∅ D (-t) := by
    funext v
    by_cases hv : v ∈ D <;> simp [h,centered,t,selection,indicator,sub_eq_add_neg,hv]
  have hDir : energy G h = -t*(cross G D X - t*inside G D) := by
    rw [hhsel,selection_energy G hG,inside_independent G hG X hX,cross_symm G X D]
    have hh : inside G (∅ : Finset V) = 0 := by
      simp [SmallOrderGreedy.inside_card,inducedEdges]
    have hx : cross G X ∅ = 0 := by simp [cross]
    have hd : cross G (∅ : Finset V) D = 0 := by simp [cross, degreeInto]
    rw [hh,hx,hd]
    ring
  have hcancel : energy G plus + energy G minus = 2*energy G f + 2*d^2*energy G h := by
    unfold energy
    simp only [plus,minus,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [hDir] at hcancel
  change ∃ g, FractionalHalf g ∧ (∀ v ∉ D, g v=f v) ∧
    energy G g ≤ energy G f - d^2*(t*(cross G D X-t*inside G D))
  by_cases hc : energy G plus ≤ energy G minus
  · exact ⟨plus,hplus,fun v hv => by simp [plus,hzero v hv],by nlinarith only [hcancel,hc]⟩
  · exact ⟨minus,hminus,fun v hv => by simp [minus,hzero v hv],
      by nlinarith only [hcancel,le_of_not_ge hc]⟩

/-- Guaranteed quadratic gain for a uniform residual host with no color
restriction. The root is selected by averaging inside the host. -/
theorem exists_variance_half (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (f : V → ℝ) (hf : FractionalHalf f)
    (D : Finset V) (hD : D.Nonempty) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hhost : ∀ v ∈ D, f v = p) :
    ∃ g : V → ℝ, FractionalHalf g ∧ (∀ v ∉ D, g v = f v) ∧
      energy G g ≤ energy G f -
        (min p (1-p))^2 * (4*((inducedEdges G D).card : ℝ)^4 / (D.card : ℝ)^6) := by
  obtain ⟨w,hw,_,hwcost⟩ := ResidualVarianceRoot.exists_root G hG D hD
  let X := D.filter fun v => Adj G w v
  have hXD : X ⊆ D := Finset.filter_subset _ _
  have hX : Independent G X := by
    intro u hu v hv
    exact neighbors_independent G htri w u ((mem_neighbors _ _ _).2 (Finset.mem_filter.mp hu).2)
      v ((mem_neighbors _ _ _).2 (Finset.mem_filter.mp hv).2)
  obtain ⟨g,hg,hout,hcost⟩ := exists_centered_half G hG f hf X D hXD hX hD p hp hhost
  have hx : (X.card : ℝ) = degreeInto G D w := (degree_card G D w).symm
  rw [hx,SmallOrderGreedy.inside_card] at hcost
  have hEq : degreeInto G D w / (D.card : ℝ) * (inducedEdges G D).card =
      ((inducedEdges G D).card / (D.card : ℝ)) * degreeInto G D w := by ring
  rw [hEq] at hcost
  change energy G g ≤ energy G f -
    (min p (1-p))^2 * ((degreeInto G D w / D.card) * ResidualVarianceRoot.excess G D w) at hcost
  refine ⟨g,hg,hout,hcost.trans ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hwcost (sq_nonneg _)) _

/-- The strengthened edge-cut barrier, valid at every edge in a
counterexample, with a scale-invariant residual variance term. -/
theorem edge_variance_strict (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hn : 0 < N) (hbad : Counterexample G)
    (u v : V) (huv : Adj G u v) :
    let p := pickRate G u v
    let q := pickRate G v u
    let R := remainder G u v
    (N : ℝ)^2/50 + (min p q)^2 * (4*((inducedEdges G R).card : ℝ)^4 / (R.card : ℝ)^6) <
      p*q*((G.card : ℝ)-cross G (neighbors G u) (neighbors G v)) := by
  let p := pickRate G u v
  let q := pickRate G v u
  let R := remainder G u v
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hn
  have hu : degree G u < (N : ℝ)/2 := by linarith only [degree_barrier G hG htri hn hbad u,hnR]
  have hv : degree G v < (N : ℝ)/2 := by linarith only [degree_barrier G hG htri hn hbad v,hnR]
  obtain ⟨hp,hq,hpq,hf,hg,hmix⟩ := edge_halves G hG htri u v huv hu hv
  have hR : R.Nonempty := by
    by_contra! hh
    have hp' := hp
    change 0 < ((N : ℝ)/2-degree G u)/(R.card : ℝ) at hp'
    simp [hh] at hp'
  have hrow (a b : V) (z : V) (hz : z ∈ remainder G a b) :
      edgeHalf G a b z = pickRate G a b := by
    have ha : z ∉ neighbors G a := fun ha =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ ha)
    simp [edgeHalf,selection,indicator,hz,ha]
  have hpq' : p+q=1 := hpq
  have hpp : 0 ≤ p ∧ p ≤ 1 := ⟨hp.le, by linarith only [hpq',hq]⟩
  have hqq : 0 ≤ q ∧ q ≤ 1 := ⟨hq.le, by linarith only [hpq',hp]⟩
  obtain ⟨x,hx,_,hxc⟩ := exists_variance_half G hG htri _ hf R hR p hpp (hrow u v)
  have hrow' (z : V) (hz : z ∈ R) : edgeHalf G v u z = q :=
    hrow v u z (by simpa [R,remainder,Finset.union_comm (neighbors G v) (neighbors G u)] using hz)
  obtain ⟨y,hy,_,hyc⟩ := exists_variance_half G hG htri _ hg R hR q hqq hrow'
  have h₁ : 1-p=q := by linarith only [hpq']
  have h₂ : 1-q=p := by linarith only [hpq']
  rw [h₁] at hxc
  rw [h₂,min_comm q p] at hyc
  let gain := (min p q)^2*(4*((inducedEdges G R).card : ℝ)^4/(R.card : ℝ)^6)
  let b := (N : ℝ)^2/50
  have hx' := fractional_energy_strict G hG hn hbad x hx
  have hy' := fractional_energy_strict G hG hn hbad y hy
  change b < energy G x at hx'
  change b < energy G y at hy'
  have hxp : b+gain < energy G (edgeHalf G u v) := by
    change _ ≤ _ - gain at hxc
    linarith only [hx',hxc]
  have hyp : b+gain < energy G (edgeHalf G v u) := by
    change _ ≤ _ - gain at hyc
    linarith only [hy',hyc]
  have hw := add_lt_add (mul_lt_mul_of_pos_left hxp hq) (mul_lt_mul_of_pos_left hyp hp)
  rw [← add_mul,add_comm q p,hpq',one_mul] at hw
  exact hw.trans_eq hmix

end Erdos128Research.Clebsch.ResidualHostVariance
