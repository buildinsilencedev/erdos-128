import A.Expansion
noncomputable section
namespace AstraA
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {w x y : V → ℝ} {G : Graph V} {h a : ℝ}

lemma edge_bound {b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b)
    (had : ∀ i j, G.adj i j → D G w i + D G w j ≤ b) :
    Q G w ≤ M w*b/4 := by
  let y := fun i => w i * D G w i
  have d (i) : D G y i ≤ (b - D G w i)*D G w i := by
    unfold D M
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases h : G.adj i j
    · have z : D G w j ≤ b - D G w i := by linarith [had i j h]
      simpa [cut,y,h,D,M,mul_comm] using mul_le_mul_of_nonneg_left z (hw j)
    simp [cut,h]
  by_cases h : b = 0
  · have e (i) : D G w i ≤ 0 := by
      by_cases u : ∃ j, G.adj i j
      · obtain ⟨j,hij⟩ := u
        linarith [had i j hij,D0 G hw j]
      push Not at u
      simp [D,M,cut,u]
    unfold Q
    rw [h,mul_zero]; linarith [Ebound hw (fun i _ => e i)]
  have k : E G y w + E G w y ≤ b * E G w w := by
    unfold E
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    dsimp [y] at *
    linarith only [mul_le_mul_of_nonneg_left (d i) (hw i)]
  rw [Esymm G w y] at k
  have l : b*E G w w - b^2/4*M w ≤ E G y w := by
    unfold E M
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    dsimp [y]
    linarith only [mul_nonneg (show 0 ≤ w i from hw i) (sq_nonneg (D G w i-b/2))]
  unfold Q
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hb (Ne.symm h))
  linarith

lemma negQ (G : Graph V) (hw : 0 ≤ w) : 0 ≤ Q G w :=
  div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (D0 G hw i)) (by norm_num)

lemma forced_cost {r : V → ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hxr : x+r ≤ w)
    (hi : Ind G x) (hl : M x ≤ 2*M w/5) (hu : 3*M w/5 ≤ M x+M r)
    (hm : 0 < M w) (bad : ¬ Has G w (3*M w/5) (M w^2/20)) :
    M r*(4*M x/5-2*M w/25) < E G x r + Q G r := by
  let t := (3*M w/5 - M x)/M r
  have hp : 0 < M r := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have hu' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have te : t*M r = 3*M w/5-M x := div_mul_cancel₀ _ hp.ne'
  have hh := scale01 hr ht hu'
  by_contra! he
  apply bad
  refine ⟨x + t • r,fun i => add_nonneg (hx i) (hh.1 i),fun i => (add_le_add le_rfl (hh.2 i)).trans (hxr i),?_,?_⟩
  · rw [Madd,Mscale]
    linarith
  rw [Qadd,Qind hx hi, Qscale,Esymm,Escale,Esymm G r x]
  have tq := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) (negQ G hr)
  have e := mul_le_mul_of_nonneg_left he ht
  rw [←mul_assoc,te] at e
  linarith only [e,tq,sq_nonneg (M x-7*M w/20)]

lemma small (ha : MaxI G w a) (hw : 0 ≤ w) (hm : 0 < M w) (hα : a ≤ 2*M w/5)
    (hh : Has G w (M w/2) (M w^2/50)) :
    Has G w (3*M w/5) (M w^2/20) := by
  by_cases h : Q G w ≤ M w*(7*M w/20)/2
  · have e := quota hw hh (a:=7*M w/20) (by unfold Q at h; linarith) (v:=M w/10) (by linarith) (by linarith)
    rw [show M w/2+M w/10 = 3*M w/5 by ring] at e
    exact e.weaken (by nlinarith [sq_nonneg (M w)])
  obtain ⟨i,j,he,hs⟩ : ∃ i j, G.adj i j ∧ 7*M w/10 < D G w i + D G w j := by
    by_contra! H
    exact h (by linarith [edge_bound hw (by linarith : 0 ≤ 7*M w/10) H])
  let x := cut (G.adj i) w
  let y := cut (G.adj j) w
  let r := w-(x+y)
  have hx := cut0 (G.adj i) hw
  have hy := cut0 (G.adj j) hw
  have hr : 0 ≤ r := by
    intro k
    apply sub_nonneg.mpr
    simp only [x,y,Pi.add_apply,cut]
    split <;> split
    · exact (G.free he (by assumption) (by assumption)).elim
    all_goals simp [show 0 ≤ w k from hw k]
  have eq : x+y+r = w := add_sub_cancel _ _
  have em : M x + M y + M r = M w := by rw [←Madd,←Madd,eq]
  have X : M x ≤ 2*M w/5 := (degree ha hw i).trans hα
  have Y : M y ≤ 2*M w/5 := (degree ha hw j).trans hα
  change 7*M w/10 < M x + M y at hs
  by_contra bad
  have f := forced_cost hx hr (show x+r ≤ w by
    calc
      _ ≤ x+y+r := fun i => add_le_add (le_add_of_nonneg_right (hy i)) le_rfl
      _ = w := eq) (Nind G w i) X (by linarith) hm bad
  have g := forced_cost hy hr (show y+r ≤ w by
    calc
      _ ≤ x+y+r := fun i => add_le_add (le_add_of_nonneg_left (hx i)) le_rfl
      _ = w := eq) (Nind G w j) Y (by linarith) hm bad
  have k := Ebound hr (G:=G) (y:=w) (fun i _ => (degree ha hw i).trans hα)
  rw [Esymm,←eq,Eadd,Eadd,eq] at k
  change M r * (4*M x/5-2*M w/25) < E G x r + Q G r at f
  change M r * (4*M y/5-2*M w/25) < E G y r + Q G r at g
  unfold Q at f g
  linarith only [f,g,k,mul_le_mul_of_nonneg_left hs.le (M0 hr)]

lemma raiseQuota (ha : MaxI G w a) (hw : 0 ≤ w) (hx : 0 ≤ x) (hxw : x ≤ w)
    (hl : M x ≤ h) (hu : h ≤ M w) : Has G w h (Q G x + (h-M x)*a) := by
  obtain ⟨z,hz,hzu,ez⟩ := thin (x:=w-x) (fun i => sub_nonneg.mpr (hxw i))
    (sub_nonneg.mpr hl) (by rw [Msub];linarith)
  obtain ⟨p,q⟩ := extend hx hz hzu
  refine ⟨_,p,q,by rw [Madd,ez];ring,?_⟩
  rw [Qadd]
  have e := Ebound hz (G:=G) (y:=z+x) (fun i _ => (Dmono G q i).trans (degree ha hw i))
  rw [Esymm,Eadd,Esymm G x z,ez] at e
  have l := negQ G hz
  unfold Q at *
  linarith

theorem quota5 (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2/50))
    (hl : 3*M w/5 ≤ h) (hu : h ≤ M w) : Has G w h (M w*(h-M w/2)/2) := by
  rcases (M0 hw).eq_or_lt with h0|hp
  · have z : h = 0 := by linarith
    simpa [z,←h0] using hh
  obtain ⟨a,ha⟩ := existsMaxI G hw
  by_cases hα : a ≤ 2*M w/5
  · obtain ⟨x,hx,hxw,ex,qx⟩ := small ha hw hp hα hh
    apply (raiseQuota ha hw hx hxw (by linarith) hu).weaken
    nlinarith [mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hl)]
  obtain ⟨x,hx,hxw,ix,ex⟩ := ha.1
  have qx := Qind hx ix
  by_cases hbig : M w/2 ≤ a
  · by_cases hh' : h ≤ a
    · obtain ⟨z,hz,hzx,ez⟩ := thin hx (by linarith : 0 ≤ h) (by linarith)
      refine ⟨_,hz,hzx.trans hxw,ez,?_⟩
      rw [Qind hz (ix.sub hzx)]
      exact div_nonneg (mul_nonneg hp.le (by linarith)) (by norm_num)
    apply (raiseQuota ha hw hx hxw (by linarith) hu).weaken
    rw [qx,ex]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ a+M w/2-h by linarith)]
  let y := w-x
  have hy : 0 ≤ y := fun i => sub_nonneg.mpr (hxw i)
  let c := cut (fun i => M x / 2 < D G x i) y
  have hc : Ind G c := by
    intro i j hi hj he
    have hd := Dpair hx he
    simp only [c, cut] at hi hj
    split at hi <;> split at hj <;> linarith
  have hcm := ha.2 c (cut0 _ hy) ((cutle _ hy).trans fun i => sub_le_self _ (hx i)) hc
  have pl : 0 ≤ y-c := fun i => sub_nonneg.mpr (cutle _ hy i)
  have ph : M w-2*a ≤ M (y-c) := by
    rw [Msub,show M y = M w-M x by unfold y; rw [Msub]]
    linarith
  obtain ⟨d,hd,hdu,hdm⟩ := thin pl (by linarith : 0 ≤ M w-2*a) ph
  have du : d ≤ w-x := hdu.trans (fun i => sub_le_self (y i) (cut0 _ hy i))
  have de : E G d x ≤ M d*(M x/2) := by
    apply Ebound hd
    intro i hi
    by_contra! he
    have z := hdu i
    simp [c,cut,he] at z
    linarith
  obtain ⟨p,q⟩ := extend hx hd du
  apply (raiseQuota ha hw p q (by rw [Madd]; linarith) hu).weaken
  rw [Qadd,Madd,qx,hdm,ex]
  rw [hdm,ex] at de
  have mq := mantel G hd
  rw [hdm] at mq
  unfold Q
  linarith only [de,mq,mul_nonneg (show 0 ≤ M w-2*a by linarith)
    (show 0 ≤ h-M w+a by linarith)]

end AstraA
