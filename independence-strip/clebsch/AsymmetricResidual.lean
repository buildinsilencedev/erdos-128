import clebsch.ResidualHostVariance

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.ResidualHostVariance (centered)

namespace Erdos128Research.Clebsch.AsymmetricResidual

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

/-- Maximum feasible amplitude for subtracting a centered subset indicator
from a uniform host rate, in the nondegenerate case. -/
noncomputable def amplitude (p t : ℝ) : ℝ :=
  min (p/(1-t)) ((1-p)/t)

/-- The asymmetric second-moment multiplier dominates the previous one. -/
theorem amplitude_product_ge (p t : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (ht : 0 < t ∧ t < 1) :
    (min p (1-p))^2 ≤ amplitude p t * amplitude (1-p) t := by
  let d := min p (1-p)
  have hd : 0 ≤ d := le_min hp.1 (sub_nonneg.mpr hp.2)
  have hdiv (z : ℝ) (hz : d ≤ z) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
      d ≤ z/s :=
    (le_div_iff₀ hs).2 ((mul_le_of_le_one_right hd hs1).trans hz)
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have h1 : d ≤ amplitude p t := le_min
    (hdiv p (min_le_left _ _) _ ht' (by linarith only [ht.1]))
    (hdiv (1-p) (min_le_right _ _) t ht.1 ht.2.le)
  have h2 : d ≤ amplitude (1-p) t := by
    unfold amplitude
    apply le_min
    · exact hdiv (1-p) (min_le_right _ _) _ ht' (by linarith only [ht.1])
    · exact hdiv _ (by linarith only [min_le_left p (1-p)]) t ht.1 ht.2.le
  rw [pow_two]
  exact mul_le_mul h1 h2 hd (hd.trans h1)

private theorem indicator_sum (S : Finset V) : (∑ v, indicator S v) = (S.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  simp

/-- Increase the fraction on X up to the first box constraint. -/
noncomputable def upperHalf (f : V → ℝ) (X D : Finset V) (p : ℝ) (v : V) : ℝ :=
  f v + amplitude (1-p) ((X.card : ℝ)/D.card)*centered X D v

/-- Decrease the fraction on X up to the first box constraint. -/
noncomputable def lowerHalf (f : V → ℝ) (X D : Finset V) (p : ℝ) (v : V) : ℝ :=
  f v - amplitude p ((X.card : ℝ)/D.card)*centered X D v

/-- The two extreme amplitudes preserve half mass and their weighted
energies cancel the linear term. -/
theorem asymmetric_endpoints (G : Finset (V × V)) (hG : Ordered G)
    (f : V → ℝ) (hf : FractionalHalf f) (X D : Finset V)
    (hXD : X ⊆ D) (hX : Independent G X) (hX0 : X.Nonempty) (hX1 : X.card < D.card)
    (p : ℝ) (hp : 0 < p ∧ p < 1) (hhost : ∀ v ∈ D, f v = p) :
    let t := (X.card : ℝ) / D.card
    let a := amplitude p t
    let b := amplitude (1-p) t
    FractionalHalf (upperHalf f X D p) ∧ FractionalHalf (lowerHalf f X D p) ∧
      a * energy G (upperHalf f X D p) + b * energy G (lowerHalf f X D p) =
      (a+b)*(energy G f-a*b*(t*(cross G D X-t*inside G D))) := by
  let t := (X.card : ℝ)/D.card
  let a := amplitude p t
  let b := amplitude (1-p) t
  let h := centered X D
  let x := fun v => f v + b*h v
  let y := fun v => f v - a*h v
  have hD0 : 0 < (D.card : ℝ) := by exact_mod_cast (hX0.card_pos.trans hX1)
  have ht0 : 0 < t := div_pos (by exact_mod_cast hX0.card_pos) hD0
  have ht1 : t < 1 := (div_lt_one hD0).2 (by exact_mod_cast hX1)
  have ht' : 0 < 1-t := sub_pos.mpr ht1
  have hfar : 0 < 1-p := sub_pos.mpr hp.2
  have ha0 : 0 < a := lt_min (div_pos hp.1 ht') (div_pos hfar ht0)
  have hb0 : 0 < b := lt_min (div_pos hfar ht') (div_pos (by linarith only [hp.1]) ht0)
  have ha1 : a*(1-t) ≤ p := (le_div_iff₀ ht').1 (min_le_left _ _)
  have ha2 : a*t ≤ 1-p := (le_div_iff₀ ht0).1 (min_le_right _ _)
  have hb1 : b*(1-t) ≤ 1-p := (le_div_iff₀ ht').1 (min_le_left _ _)
  have hb2 : b*t ≤ p := by
    have hb := (le_div_iff₀ ht0).1 (min_le_right ((1-p)/(1-t)) ((1-(1-p))/t))
    change b*t ≤ 1-(1-p) at hb
    linarith only [hb]
  have hZ (v : V) (hv : v ∉ D) : h v = 0 := by
    have hnv : v ∉ X := fun h => hv (hXD h)
    simp [h,centered,indicator,hv,hnv]
  have hsum : (∑ v, h v) = 0 := by
    have hh : h = fun v => indicator X v - t*indicator D v := rfl
    rw [hh,Finset.sum_sub_distrib,← Finset.mul_sum,indicator_sum,indicator_sum]
    dsimp [t]
    rw [div_mul_cancel₀ _ hD0.ne',sub_self]
  have hx : FractionalHalf x := by
    refine ⟨?_,?_⟩
    · intro v
      by_cases hv : v ∈ D
      · have hvf := hhost v hv
        by_cases hvX : v ∈ X
        · have hz : h v = 1-t := by simp [h,centered,t,indicator,hv,hvX]
          change 0 ≤ f v+b*h v ∧ f v+b*h v ≤ 1
          rw [hz,hvf]
          exact ⟨add_nonneg hp.1.le (mul_nonneg hb0.le ht'.le),by linarith only [hb1]⟩
        · have hz : h v = -t := by simp [h,centered,t,indicator,hv,hvX]
          change 0 ≤ f v+b*h v ∧ f v+b*h v ≤ 1
          rw [hz,hvf]
          constructor <;> nlinarith only [hb2,mul_nonneg hb0.le ht0.le,hp.2]
      · simpa [x,hZ v hv] using hf.1 v
    · simp only [x,Finset.sum_add_distrib,← Finset.mul_sum,hsum,mul_zero,add_zero,hf.2]
  have hy : FractionalHalf y := by
    refine ⟨?_,?_⟩
    · intro v
      by_cases hv : v ∈ D
      · have hvf := hhost v hv
        by_cases hvX : v ∈ X
        · have hz : h v = 1-t := by simp [h,centered,t,indicator,hv,hvX]
          change 0 ≤ f v-a*h v ∧ f v-a*h v ≤ 1
          rw [hz,hvf]
          constructor <;> linarith only [ha1,mul_nonneg ha0.le ht'.le,hp.2]
        · have hz : h v = -t := by simp [h,centered,t,indicator,hv,hvX]
          change 0 ≤ f v-a*h v ∧ f v-a*h v ≤ 1
          rw [hz,hvf]
          constructor <;> nlinarith only [ha2,mul_nonneg ha0.le ht0.le,hp.1]
      · simpa [y,hZ v hv] using hf.1 v
    · simp only [y,Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_zero,sub_zero,hf.2]
  have hhsel : h = selection X ∅ D (-t) := by
    funext v
    by_cases hv : v ∈ D <;> simp [h,centered,t,selection,indicator,sub_eq_add_neg,hv]
  have hDir : energy G h = -t*(cross G D X-t*inside G D) := by
    rw [hhsel,selection_energy G hG,inside_independent G hG X hX,cross_symm G X D]
    have he : inside G (∅ : Finset V) = 0 := by simp [SmallOrderGreedy.inside_card,inducedEdges]
    have hx : cross G X ∅ = 0 := by simp [cross]
    have hd : cross G (∅ : Finset V) D = 0 := by simp [cross,degreeInto]
    rw [he,hx,hd]
    ring
  have he : a*energy G x+b*energy G y =
      (a+b)*(energy G f+a*b*energy G h) := by
    unfold energy
    simp only [x,y,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hDir] at he
  refine ⟨hx,hy,?_⟩
  change a*energy G x+b*energy G y=(a+b)*(energy G f-a*b*(t*(cross G D X-t*inside G D)))
  rw [he]
  ring

/-- At least one of the two extreme amplitudes meets the balanced bound. -/
theorem exists_asymmetric_half (G : Finset (V × V)) (hG : Ordered G)
    (f : V → ℝ) (hf : FractionalHalf f) (X D : Finset V)
    (hXD : X ⊆ D) (hX : Independent G X) (hX0 : X.Nonempty) (hX1 : X.card < D.card)
    (p : ℝ) (hp : 0 < p ∧ p < 1) (hhost : ∀ v ∈ D, f v = p) :
    ∃ g : V → ℝ, FractionalHalf g ∧ (∀ v ∉ D, g v = f v) ∧
      energy G g ≤ energy G f -
        amplitude p ((X.card : ℝ)/D.card) * amplitude (1-p) ((X.card : ℝ)/D.card) *
          (((X.card : ℝ)/D.card) * (cross G D X - ((X.card : ℝ)/D.card)*inside G D)) := by
  let t := (X.card : ℝ)/D.card
  let a := amplitude p t
  let b := amplitude (1-p) t
  let B := energy G f-a*b*(t*(cross G D X-t*inside G D))
  let x := upperHalf f X D p
  let y := lowerHalf f X D p
  have hD0 : 0 < (D.card : ℝ) := by exact_mod_cast (hX0.card_pos.trans hX1)
  have ht0 : 0 < t := div_pos (by exact_mod_cast hX0.card_pos) hD0
  have ht1 : t < 1 := (div_lt_one hD0).2 (by exact_mod_cast hX1)
  have ht' : 0 < 1-t := sub_pos.mpr ht1
  have hfar : 0 < 1-p := sub_pos.mpr hp.2
  have ha0 : 0 < a := lt_min (div_pos hp.1 ht') (div_pos hfar ht0)
  have hb0 : 0 < b := lt_min (div_pos hfar ht') (div_pos (by linarith only [hp.1]) ht0)
  obtain ⟨hx,hy,he⟩ := asymmetric_endpoints G hG f hf X D hXD hX hX0 hX1 p hp hhost
  change a*energy G x+b*energy G y=(a+b)*B at he
  have hZ (v : V) (hv : v ∉ D) : centered X D v = 0 := by
    have hnv : v ∉ X := fun h => hv (hXD h)
    simp [centered,indicator,hv,hnv]
  change ∃ g, FractionalHalf g ∧ (∀ v ∉ D, g v=f v) ∧ energy G g ≤ B
  by_cases hh : energy G x ≤ B
  · exact ⟨x,hx,fun v hv => by simp [x,upperHalf,hZ v hv],hh⟩
  · have hyB : energy G y ≤ B := by
      by_contra! hy'
      have hu := add_lt_add (mul_lt_mul_of_pos_left (lt_of_not_ge hh) ha0)
        (mul_lt_mul_of_pos_left hy' hb0)
      nlinarith only [hu,he]
    exact ⟨y,hy,fun v hv => by simp [y,lowerHalf,hZ v hv],hyB⟩

/-- Stronger necessary inequality at any edge and any proper, nonempty
independent subset of its residual host. -/
theorem edge_asymmetric_strict (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hn : 0 < N) (hbad : Counterexample G)
    (u v : V) (huv : Adj G u v) (X : Finset V)
    (hXR : X ⊆ remainder G u v) (hi : Independent G X)
    (hx0 : X.Nonempty) (hx1 : X.card < (remainder G u v).card) :
    let p := pickRate G u v
    let q := pickRate G v u
    let R := remainder G u v
    let t := (X.card : ℝ)/R.card
    (N : ℝ)^2/50 + amplitude p t * amplitude q t *
      (t*(cross G R X-t*inside G R)) <
      p*q*((G.card : ℝ)-cross G (neighbors G u) (neighbors G v)) := by
  let p := pickRate G u v
  let q := pickRate G v u
  let R := remainder G u v
  let t := (X.card : ℝ)/R.card
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hn
  have hu : degree G u < (N : ℝ)/2 := by linarith only [degree_barrier G hG htri hn hbad u,hnR]
  have hv : degree G v < (N : ℝ)/2 := by linarith only [degree_barrier G hG htri hn hbad v,hnR]
  obtain ⟨hp,hq,hpq,hf,hg,hmix⟩ := edge_halves G hG htri u v huv hu hv
  have hpq' : p+q=1 := hpq
  have hrow (a b : V) (z : V) (hz : z ∈ remainder G a b) :
      edgeHalf G a b z = pickRate G a b := by
    have ha : z ∉ neighbors G a := fun ha =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ ha)
    simp [edgeHalf,selection,indicator,hz,ha]
  obtain ⟨x,hx',_,hcX⟩ := exists_asymmetric_half G hG _ hf X R hXR hi hx0 hx1 p
    ⟨hp,by linarith only [hpq',hq]⟩ (hrow u v)
  have hrow' (z : V) (hz : z ∈ R) : edgeHalf G v u z=q :=
    hrow v u z (by simpa [R,remainder,Finset.union_comm (neighbors G v) (neighbors G u)] using hz)
  obtain ⟨y,hy',_,hcY⟩ := exists_asymmetric_half G hG _ hg X R hXR hi hx0 hx1 q
    ⟨hq,by linarith only [hpq',hp]⟩ hrow'
  have h1 : 1-p=q := by linarith only [hpq']
  have h2 : 1-q=p := by linarith only [hpq']
  rw [h1] at hcX
  rw [h2,mul_comm (amplitude q t) (amplitude p t)] at hcY
  let gain := amplitude p t*amplitude q t*(t*(cross G R X-t*inside G R))
  let B := (N : ℝ)^2/50
  have hX := fractional_energy_strict G hG hn hbad x hx'
  have hY := fractional_energy_strict G hG hn hbad y hy'
  change B < _ at hX hY
  have hXp : B+gain < energy G (edgeHalf G u v) := by
    change _ ≤ _-gain at hcX
    linarith only [hX,hcX]
  have hYp : B+gain < energy G (edgeHalf G v u) := by
    change _ ≤ _-gain at hcY
    linarith only [hY,hcY]
  have hh := add_lt_add (mul_lt_mul_of_pos_left hXp hq) (mul_lt_mul_of_pos_left hYp hp)
  rw [← add_mul,add_comm q p,hpq',one_mul] at hh
  exact hh.trans_eq hmix

end Erdos128Research.Clebsch.AsymmetricResidual
