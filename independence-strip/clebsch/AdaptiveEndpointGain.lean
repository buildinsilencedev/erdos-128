import clebsch.AsymmetricResidual

open scoped BigOperators
open Erdos128Research.Clebsch
open Erdos128Research.Clebsch.Transfer
open Erdos128Research.Clebsch.IndependenceBarrier
open Erdos128Research.Clebsch.OrderedGraphTransport
open Erdos128Research.Clebsch.CodegreeBarrier
open Erdos128Research.Clebsch.AsymmetricResidual
open Erdos128Research.Clebsch.ResidualHostVariance (centered)

namespace Erdos128Research.Clebsch.AdaptiveEndpointGain

variable {V : Type*} [Fintype V] [LinearOrder V]
local notation "N" => Fintype.card V

/-- Linear term in the expansion of the unordered edge energy. -/
def slope (G : Finset (V × V)) (f h : V → ℝ) : ℝ :=
  ∑ e ∈ G, (f e.1 * h e.2 + f e.2 * h e.1)

omit [Fintype V] [LinearOrder V] in
theorem energy_polynomial (G : Finset (V × V)) (f h : V → ℝ) (s : ℝ) :
    energy G (fun v => f v+s*h v) =
      energy G f + s*slope G f h + s^2*energy G h := by
  unfold slope energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype V] [LinearOrder V] in
private theorem slope_add_left (G : Finset (V × V)) (f g h : V → ℝ) :
    slope G (fun v => f v + g v) h = slope G f h + slope G g h := by
  unfold slope
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype V] [LinearOrder V] in
private theorem slope_add_right (G : Finset (V × V)) (f g h : V → ℝ) :
    slope G f (fun v => g v + h v) = slope G f g + slope G f h := by
  unfold slope
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype V] [LinearOrder V] in
private theorem slope_scale_left (G : Finset (V × V)) (c : ℝ) (f h : V → ℝ) :
    slope G (fun v => c*f v) h = c*slope G f h := by
  unfold slope
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype V] [LinearOrder V] in
private theorem slope_scale_right (G : Finset (V × V)) (c : ℝ) (f h : V → ℝ) :
    slope G f (fun v => c*h v) = c*slope G f h := by
  unfold slope
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem slope_indicators (G : Finset (V × V)) (hG : Ordered G) (P X : Finset V) :
    slope G (indicator P) (indicator X) = cross G P X := by
  have he := energy_polynomial G (indicator P) (indicator X) 1
  have hs := selection_energy G hG P X ∅ 0
  have hz : inside G (∅ : Finset V) = 0 := by simp [inside,energy,indicator]
  norm_num [selection,hz] at hs
  simp only [one_mul,one_pow] at he
  have hfun : selection P X ∅ 0 = fun v => indicator P v+indicator X v := by
    funext v
    simp [selection]
  rw [hfun] at hs
  change energy G (fun v => indicator P v+indicator X v) =
    inside G P+slope G (indicator P) (indicator X)+inside G X at he
  linarith only [he,hs]

/-- The mixed energy on stored edges equals the symmetric incidence sum. -/
theorem slope_eq_bilinear (G : Finset (V × V)) (hG : Ordered G) (f h : V → ℝ) :
    slope G f h = bilinear G f h := by
  have hswap : bilinear G h f = bilinear G f h := by
    unfold bilinear
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hsym : edgeIndicator G v u = edgeIndicator G u v := by
      simp only [edgeIndicator,adj_symm G v u]
    rw [hsym]
    ring
  have hadd : bilinear G (fun v => f v+h v) (fun v => f v+h v) =
      bilinear G f f+bilinear G h f+bilinear G f h+bilinear G h h := by
    unfold bilinear
    simp only [mul_add,add_mul,Finset.sum_add_distrib,add_assoc]
  have ht := twice_energy G hG (fun v => f v+h v)
  rw [hadd,hswap,twice_energy G hG f,twice_energy G hG h] at ht
  have hp := energy_polynomial G f h 1
  simp only [one_mul,one_pow] at hp
  linarith only [ht,hp]

/-- Centered cross-count at the edge seed. The host can be smaller than
the residual on which the original selection is uniform. -/
theorem seed_slope (G : Finset (V × V)) (hG : Ordered G)
    (P R X D : Finset V) (p : ℝ) :
    let t := (X.card : ℝ)/D.card
    slope G (selection P ∅ R p) (centered X D) =
      cross G P X-t*cross G P D+p*(cross G R X-t*cross G R D) := by
  dsimp only
  have hf : selection P ∅ R p = fun v => indicator P v + p*indicator R v := by
    funext v
    simp [selection,indicator]
  unfold centered
  rw [hf]
  simp only [sub_eq_add_neg, ← neg_mul, slope_add_right, slope_scale_right,
    slope_add_left, slope_scale_left, slope_indicators G hG]
  ring

/-- The quadratic coefficient for an independent centered direction. -/
theorem direction_energy (G : Finset (V × V)) (hG : Ordered G)
    (X D : Finset V) (hX : Independent G X) :
    let t := (X.card : ℝ)/D.card
    energy G (centered X D) = -t*(cross G D X-t*inside G D) := by
  let t := (X.card : ℝ)/D.card
  have hs : centered X D = selection X ∅ D (-t) := by
    funext v
    by_cases hd : v ∈ D <;> simp [centered,selection,indicator,t,sub_eq_add_neg,hd]
  rw [hs,selection_energy G hG,inside_independent G hG X hX,cross_symm G X D]
  have he : inside G (∅ : Finset V) = 0 := by simp [inside,energy,indicator]
  have hx : cross G X ∅ = 0 := by simp [cross]
  have hd : cross G (∅ : Finset V) D = 0 := by simp [cross,degreeInto]
  rw [he,hx,hd]
  ring

/-- Exact gain over the balanced mean, the two terms corresponding to
opposite signs of the shifted first-order coefficient. -/
def signGain (a b J : ℝ) : ℝ := a*max J 0+b*max (-J) 0

theorem endpoint_min (F L H a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (F-a*L-a^2*H) (F+b*L-b^2*H) =
      F-a*b*H-signGain a b (L+(a-b)*H) := by
  let J := L+(a-b)*H
  have h₁ : F-a*L-a^2*H = F-a*b*H-a*J := by dsimp [J]; ring
  have h₂ : F+b*L-b^2*H = F-a*b*H+b*J := by dsimp [J]; ring
  rw [h₁,h₂]
  change min (F-a*b*H-a*J) (F-a*b*H+b*J)=F-a*b*H-signGain a b J
  by_cases hJ : 0 ≤ J
  · rw [min_eq_left (by linarith only [mul_nonneg ha hJ,mul_nonneg hb hJ])]
    simp [signGain,max_eq_left hJ,max_eq_right (neg_nonpos.mpr hJ)]
  · have hJ' : J ≤ 0 := (lt_of_not_ge hJ).le
    rw [min_eq_right (by linarith only [mul_nonpos_of_nonneg_of_nonpos ha hJ',
      mul_nonpos_of_nonneg_of_nonpos hb hJ'])]
    simp [signGain,max_eq_right hJ',max_eq_left (neg_nonneg.mpr hJ')]

theorem signGain_lower (a b J : ℝ) : min a b*|J| ≤ signGain a b J := by
  by_cases h : 0 ≤ J
  · simpa [signGain,abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      using (mul_le_mul_of_nonneg_right (min_le_left a b) h)
  · have hj : J ≤ 0 := (lt_of_not_ge h).le
    have hh := neg_nonneg.mpr hj
    simpa [signGain,abs_of_nonpos hj,max_eq_right hj,max_eq_left hh]
      using (mul_le_mul_of_nonneg_right (min_le_right a b) hh)

/-- Exact correction from choosing the cheaper maximal feasible step. -/
noncomputable def gain (G : Finset (V × V)) (f : V → ℝ) (X D : Finset V) (p : ℝ) : ℝ :=
  let t := (X.card : ℝ)/D.card
  let a := amplitude p t
  let b := amplitude (1-p) t
  let H := t*(cross G D X-t*inside G D)
  a*b*H+signGain a b (slope G f (centered X D)+(a-b)*H)

theorem best_endpoint_energy (G : Finset (V × V)) (hG : Ordered G)
    (f : V → ℝ) (X D : Finset V) (hX : Independent G X)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hx : X.Nonempty) (hxd : X.card < D.card) :
    min (energy G (lowerHalf f X D p)) (energy G (upperHalf f X D p)) =
      energy G f-gain G f X D p := by
  let t := (X.card : ℝ)/D.card
  let a := amplitude p t
  let b := amplitude (1-p) t
  let h := centered X D
  let H := t*(cross G D X-t*inside G D)
  have hD : 0 < (D.card : ℝ) := by exact_mod_cast hx.card_pos.trans hxd
  have ht : 0 < t := div_pos (by exact_mod_cast hx.card_pos) hD
  have h1 : 0 < 1-t := sub_pos.mpr ((div_lt_one hD).2 (by exact_mod_cast hxd))
  have ha : 0 ≤ a := le_min (div_nonneg hp.1 h1.le) (div_nonneg (sub_nonneg.mpr hp.2) ht.le)
  have hb : 0 ≤ b := le_min (div_nonneg (sub_nonneg.mpr hp.2) h1.le)
    (div_nonneg (by linarith only [hp.1]) ht.le)
  have he : energy G h = -H := by
    have he := direction_energy G hG X D hX
    dsimp only at he
    simpa only [h,H,t,neg_mul] using he
  have hL : lowerHalf f X D p = (fun v => f v+(-a)*h v) := by
    funext v
    change f v-a*h v=f v+(-a)*h v
    ring
  have hU : upperHalf f X D p = (fun v => f v+b*h v) := rfl
  rw [hL,hU,energy_polynomial,energy_polynomial,he]
  change min (energy G f+(-a)*slope G f h+(-a)^2*(-H))
    (energy G f+b*slope G f h+b^2*(-H)) = _
  change _ = energy G f-(a*b*H+signGain a b (slope G f h+(a-b)*H))
  have hA : energy G f+(-a)*slope G f h+(-a)^2*(-H) =
    energy G f-a*slope G f h-a^2*H := by ring
  have hB : energy G f+b*slope G f h+b^2*(-H) =
    energy G f+b*slope G f h-b^2*H := by ring
  rw [hA,hB,endpoint_min _ _ _ _ _ ha hb]
  ring

theorem exists_best_endpoint (G : Finset (V × V)) (hG : Ordered G)
    (f : V → ℝ) (hf : FractionalHalf f) (X D : Finset V)
    (hXD : X ⊆ D) (hX : Independent G X) (hx : X.Nonempty) (hxd : X.card < D.card)
    (p : ℝ) (hp : 0 < p ∧ p < 1) (hhost : ∀ v ∈ D, f v=p) :
    ∃ g : V → ℝ, (g=lowerHalf f X D p ∨ g=upperHalf f X D p) ∧
      FractionalHalf g ∧ (∀ v ∉ D, g v=f v) ∧ energy G g=energy G f-gain G f X D p := by
  obtain ⟨hU,hL,_⟩ := asymmetric_endpoints G hG f hf X D hXD hX hx hxd p hp hhost
  have he := best_endpoint_energy G hG f X D hX p ⟨hp.1.le,hp.2.le⟩ hx hxd
  have hz (v : V) (hv : v ∉ D) : centered X D v=0 := by
    have hn : v ∉ X := fun hh => hv (hXD hh)
    simp [centered,indicator,hn,hv]
  by_cases h : energy G (lowerHalf f X D p) ≤ energy G (upperHalf f X D p)
  · exact ⟨_,Or.inl rfl,hL,fun v hv => by simp [lowerHalf,hz v hv],(min_eq_left h).symm.trans he⟩
  · exact ⟨_,Or.inr rfl,hU,fun v hv => by simp [upperHalf,hz v hv],(min_eq_right (le_of_not_ge h)).symm.trans he⟩

/-- The two edge seeds may have distinct hosts and directions. Each
chooses its cheaper endpoint before the edge weights are applied. -/
theorem edge_adaptive_strict (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hn : 0 < N) (hbad : Counterexample G)
    (u v : V) (huv : Adj G u v) (X D Y E : Finset V)
    (hXD : X ⊆ D) (hDR : D ⊆ remainder G u v)
    (hYE : Y ⊆ E) (hER : E ⊆ remainder G u v)
    (hX : Independent G X) (hY : Independent G Y)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hxd : X.card < D.card) (hye : Y.card < E.card) :
    let p := pickRate G u v
    let q := pickRate G v u
    (N : ℝ)^2/50 + q*gain G (edgeHalf G u v) X D p + p*gain G (edgeHalf G v u) Y E q <
      p*q*((G.card : ℝ)-cross G (neighbors G u) (neighbors G v)) := by
  let p := pickRate G u v
  let q := pickRate G v u
  let T := (N : ℝ)^2/50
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
  have hR : remainder G v u = remainder G u v := by simp [remainder,Finset.union_comm]
  obtain ⟨x,_,hx',_,hcX⟩ := exists_best_endpoint G hG _ hf X D hXD hX hx hxd p
    ⟨hp,by linarith only [hpq',hq]⟩ (fun z hz => hrow u v z (hDR hz))
  obtain ⟨y,_,hy',_,hcY⟩ := exists_best_endpoint G hG _ hg Y E hYE hY hy hye q
    ⟨hq,by linarith only [hpq',hp]⟩ (fun z hz => hrow v u z (hR ▸ hER hz))
  have htx := fractional_energy_strict G hG hn hbad x hx'
  have hty := fractional_energy_strict G hG hn hbad y hy'
  rw [hcX] at htx
  rw [hcY] at hty
  change T < _ at htx hty
  have htx' : T+gain G (edgeHalf G u v) X D p < energy G (edgeHalf G u v) := by
    linarith only [htx]
  have hty' : T+gain G (edgeHalf G v u) Y E q < energy G (edgeHalf G v u) := by
    linarith only [hty]
  have hs := add_lt_add (mul_lt_mul_of_pos_left htx' hq) (mul_lt_mul_of_pos_left hty' hp)
  have hjoin : q*(T+gain G (edgeHalf G u v) X D p)+p*(T+gain G (edgeHalf G v u) Y E q) =
      T+q*gain G (edgeHalf G u v) X D p+p*gain G (edgeHalf G v u) Y E q := by
    nlinarith only [congrArg (fun z : ℝ => z*T) hpq']
  change _ < q*energy G (edgeHalf G u v)+p*energy G (edgeHalf G v u) at hs
  rw [hjoin,hmix] at hs
  exact hs

/-- Reverse weak adaptive inequality certifies an exact floor-half. -/
theorem sparse_half_of_adaptive (G : Finset (V × V)) (hG : Ordered G)
    (htri : TriangleFree G) (hn : 0 < N)
    (u v : V) (huv : Adj G u v) (X D Y E : Finset V)
    (hXD : X ⊆ D) (hDR : D ⊆ remainder G u v)
    (hYE : Y ⊆ E) (hER : E ⊆ remainder G u v)
    (hX : Independent G X) (hY : Independent G Y)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hxd : X.card < D.card) (hye : Y.card < E.card)
    (hcost : let p := pickRate G u v
             let q := pickRate G v u
             p*q*((G.card : ℝ)-cross G (neighbors G u) (neighbors G v)) ≤
               (N : ℝ)^2/50 + q*gain G (edgeHalf G u v) X D p + p*gain G (edgeHalf G v u) Y E q) :
    ∃ S : Finset V, S.card = N/2 ∧ ((inducedEdges G S).card : ℝ) ≤ (N : ℝ)^2/50 := by
  by_contra hbad
  exact (not_lt_of_ge hcost)
    (edge_adaptive_strict G hG htri hn hbad u v huv X D Y E hXD hDR hYE hER hX hY hx hy hxd hye)

end Erdos128Research.Clebsch.AdaptiveEndpointGain
