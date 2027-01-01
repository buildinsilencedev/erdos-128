import B.Graph
import A.Reserve
/- Adaptations of checkpoint A/Expansion, Quota, B/Graph, B/Restore and B/Rectangle.
   The original sources are unchanged. Only the comparison and error budgets change. -/
noncomputable section
namespace Excess
open Finset Astra AstraA
open scoped Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w x : V → ℝ} {a h g ε : ℝ}

def Lower (G : Graph V) (w : V → ℝ) (g : ℝ) :=
  ∀ s, 0 ≤ s → s ≤ w → M s = 1/2 → 1/50 + g ≤ Q G s

def Pieces (G : Graph V) (w : V → ℝ) (g : ℝ) :=
  ∀ x, 0 ≤ x → x ≤ w → (∀ i, 0 < x i → x i = w i) → 0 < M x → M x < 1 →
    ∃ s, 0 ≤ s ∧ s ≤ x ∧ M s = M x/2 ∧ Q G s < M x^2/50 + g*M x

lemma failure (hg : 0 < g) (low : Lower G w g) : Fail G w := by
  rintro ⟨s,h1,h2,h3,h4⟩
  linarith [low _ h1 h2 h3]

lemma errorPiece (hg : 0 < g) (hh : Pieces G w g) (hx : 0 ≤ x) (hu : x ≤ w)
    (hs : ∀ i, 0 < x i → x i = w i) (hm : M x < 1) :
    ∃ ε, 0 ≤ ε ∧ (ε < g*M x ∨ (ε = 0 ∧ M x = 0)) ∧ Has G x (M x/2) (M x^2/50 + ε) := by
  rcases (M0 hx).eq_or_lt with he|he
  · exact ⟨0,le_rfl,.inr ⟨rfl,he.symm⟩,0,le_rfl,hx,
      by rw [←he];simp [M],by rw [←he];simp [Q,E]⟩
  obtain ⟨s,h1,h2,h3,h4⟩ := hh _ hx hu hs he hm
  let e := max 0 (Q G s - M x^2/50)
  refine ⟨e,le_max_left _ _,?_,s,h1,h2,h3,?_⟩
  · exact .inl (max_lt (mul_pos hg he) (by linarith))
  · linarith [show Q G s - M x^2/50 ≤ e from le_max_right _ _]

lemma sumError {x y u v : ℝ} (hg : 0 < g) (hm : x+y ≤ 1)
    (hx : u < g*x ∨ (u = 0 ∧ x = 0)) (hy : v < g*y ∨ (v = 0 ∧ y = 0)) :
    u+v < g := by
  have := mul_le_mul_of_nonneg_left hm hg.le
  rcases hx with h|⟨h,h'⟩ <;> rcases hy with k|⟨k,k'⟩ <;> subst_vars <;> linarith
theorem quotaE (heps : 0 ≤ ε) {v : ℝ} (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2/50 + ε))
    (hd : E G w w ≤ M w*a) (hv : 0 ≤ v) (hvu : v ≤ M w/2) :
    Has G w (M w/2+v) ((M w-2*v)^2/50 + v*a + ε) := by
  by_cases he : M w = 0
  · have : v = 0 := by linarith
    simpa [this] using hh
  have hm := lt_of_le_of_ne (M0 hw) (Ne.symm he)
  obtain ⟨s,hs,hu,hsm,hq⟩ := hh
  have hx : ∃ x, 0 ≤ x ∧ x ≤ w ∧ M x = M w/2 ∧ Q G x ≤ M w^2/50 + ε ∧ E G x w ≤ Q G w := by
    by_cases hc : E G s w ≤ Q G w
    · exact ⟨s, hs, hu, hsm,hq,hc⟩
    refine ⟨w-s,fun i => sub_nonneg.mpr (hu i),fun i => sub_le_self _ (hs i),by rw [Msub,hsm];ring,?_,?_⟩
    · rw [Qsub,Esymm G w s]
      linarith
    · rw [Esub]
      unfold Q at *
      linarith
  obtain ⟨x,hx,hxu,hxm,hxq,hxw⟩ := hx
  let t := 2*v/M w
  have ht : 0 ≤ t := div_nonneg (by linarith) hm.le
  have htu : t ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  have htm : t*M w = 2*v := div_mul_cancel₀ _ he
  obtain ⟨hl,hl'⟩ := scale01 hx (sub_nonneg.mpr htu) (sub_le_self _ ht)
  obtain ⟨hr,hr'⟩ := scale01 hw ht htu
  refine ⟨(1-t) • x + t • w,fun i => add_nonneg (hl i) (hr i),?_,?_,?_⟩
  · intro i
    change (1-t)*x i + t*w i ≤ w i
    nlinarith [mul_le_mul_of_nonneg_left (hxu i) (sub_nonneg.mpr htu)]
  · rw [Madd,Mscale,Mscale,hxm]
    linarith
  · rw [Qadd,Qscale,Qscale,Escale,Esymm,Escale,Esymm G w x]
    have h1 := mul_le_mul_of_nonneg_left hxq (sq_nonneg (1-t))
    have h2 := mul_le_mul_of_nonneg_left hxw (mul_nonneg (sub_nonneg.mpr htu) ht)
    have h3 : t*Q G w ≤ v*a := by
      unfold Q
      have hk := mul_le_mul_of_nonneg_left hd ht
      rw [←mul_assoc,htm] at hk
      linarith
    have h4 : (1-t)^2*(M w^2/50) = (M w-2*v)^2/50 := by
      rw [←htm]; ring
    linarith [mul_le_mul_of_nonneg_right (show (1-t)^2 ≤ 1 by nlinarith) heps]

lemma smallE (heps : 0 ≤ ε) (ha : MaxI G w a) (hw : 0 ≤ w) (hm : 0 < M w) (hα : a ≤ 2*M w/5)
    (hh : Has G w (M w/2) (M w^2/50 + ε)) :
    Has G w (3*M w/5) (M w^2/20 + ε) := by
  by_cases h : Q G w ≤ M w*(7*M w/20)/2
  · have e := quotaE heps hw hh (a:=7*M w/20) (by unfold Q at h; linarith) (v:=M w/10) (by linarith) (by linarith)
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
  suffices Has G w (3*M w/5) (M w^2/20) from this.weaken (by linarith)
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

theorem quota5E (heps : 0 ≤ ε) (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2/50 + ε))
    (hl : 3*M w/5 ≤ h) (hu : h ≤ M w) : Has G w h (M w*(h-M w/2)/2 + ε) := by
  rcases (M0 hw).eq_or_lt with h0|hp
  · have z : h = 0 := by linarith
    simpa [z,←h0] using hh
  obtain ⟨a,ha⟩ := existsMaxI G hw
  by_cases hα : a ≤ 2*M w/5
  · obtain ⟨x,hx,hxw,ex,qx⟩ := smallE heps ha hw hp hα hh
    apply (raiseQuota ha hw hx hxw (by linarith) hu).weaken
    nlinarith [mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hl)]
  suffices Has G w h (M w*(h-M w/2)/2) from this.weaken (by linarith)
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

theorem priceE (heps : 0 ≤ ε) {a v B : ℝ} (hw : 0 ≤ w)
    (ha : MaxI G w a) (hh : Has G w (M w/2) (M w^2/50 + ε))
    (hp : Price (M w) a v B) : Has G w (M w/2+v) (B+ε) := by
  have hn := M0 hw
  cases hp with
  | half => simpa using hh
  | full =>
    rw [show M w/2+M w/2 = M w by ring]
    exact ⟨w,hw,le_rfl,rfl,by unfold Q; nlinarith only [heps,AstraA.mantel G hw]⟩
  | deg v lo hi =>
    exact (quotaE heps hw hh (Ebound hw (fun i _ => degree ha hw i)) lo hi).weaken (by nlinarith)
  | mantel v lo hi =>
    exact (quotaE heps hw hh (AstraA.mantel G hw) lo hi).weaken (by nlinarith)
  | large v lo hi =>
    exact (quota5E heps (h := M w/2+v) hw hh (by linarith) (by linarith)).weaken (by nlinarith)
  | thin v lo hi =>
    rcases hn.eq_or_lt with he|he
    · have hz : v = 0 := by linarith
      simpa [← he,hz] using hh
    obtain ⟨s,h0,h1,h2,h3⟩ := quota5E heps hw hh le_rfl (by linarith)
    let t := (M w/2+v)/(3*M w/5)
    have ht : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    obtain ⟨ht0,ht1⟩ := scale01 h0 (show 0 ≤ t by unfold t; positivity) ht
    refine ⟨_,ht0,ht1.trans h1,?_,?_⟩
    · rw [Mscale,h2,div_mul_cancel₀ _ (by positivity)]
    · rw [Qscale]
      apply (mul_le_mul_of_nonneg_left h3 (sq_nonneg t)).trans
      have ht2 : t^2 ≤ 1 := by nlinarith [show 0 ≤ t by unfold t; positivity]
      have he' : t^2 * (M w*(3*M w/5-M w/2)/2) = 5*(M w+2*v)^2/144 := by
        unfold t
        field_simp
        ring
      linarith [mul_le_mul_of_nonneg_right ht2 heps]

theorem expansionE {α : ℝ} (ha : MaxI G w α) (hm : M w = 1) (hw : 0 ≤ w)
    (hg : 0 < g) (low : Lower G w g) (hh : Pieces G w g) (hx : 0 ≤ x) (hxu : x ≤ w)
    (hi : Ind G x) (hxp : 0 < M x) (hsat : ∀ i, 0 < x i → x i = w i) :
    3/(5*α)*M x < M (cut (Near G x) w) := by
  have hf := failure hg low
  obtain ⟨hal,hau⟩ := bounds ha hm hw hf
  have hap : 0 < α := by linarith
  let n := cut (Near G x) w
  have hn : 0 ≤ n := cut0 _ hw
  have hnu : n ≤ w := cutle _ hw
  let r := (w-n)-x
  have hr : 0 ≤ r := by
    intro i
    apply sub_nonneg.mpr
    change x i ≤ w i - (if Near G x i then w i else 0)
    split
    · next he =>
        obtain ⟨j,hj,hji⟩ := he
        rw [sub_self]
        exact le_of_not_gt (fun hp => hi j i hj hp hji)
    · simpa using (hxu i)
  have hru : r ≤ w := fun i => (sub_le_self (w i - n i) (hx i)).trans (sub_le_self _ (hn i))
  have he : r+x = w-n := sub_add_cancel _ _
  have hupper : r+x ≤ w := by rw [he]; exact fun i => sub_le_self _ (hn i)
  have hrm : M r = 1-M x-M n := by unfold r;rw [Msub,Msub,hm];ring
  have hrn : ∀ j, 0 < r j → ¬ Near G x j := by
    intro j hj hn'
    simp [r,n,cut,hn'] at hj
    exact not_lt_of_ge (hx j) hj
  have hrd : ∀ i, 0 < r i → D G r i ≤ α-M x := by
    intro i _
    let d := cut (G.adj i) r
    have hd : 0 ≤ d := cut0 _ hr
    have hdu : d ≤ r := cutle _ hr
    have hd' : Ind G d := Nind _ _ _
    have hdi : Ind G (d+x) := by
      intro j k hj hk hjk
      simp only [Pi.add_apply] at hj hk
      by_cases hjd : 0 < d j <;> by_cases hkd : 0 < d k
      · exact hd' j k hjd hkd hjk
      · exact hrn j (hjd.trans_le (hdu j)) ⟨k,by linarith,G.symm hjk⟩
      · exact hrn k (hkd.trans_le (hdu k)) ⟨j,by linarith,hjk⟩
      · exact hi j k (by linarith) (by linarith) hjk
    have hl := ha.2 (d+x) (fun j => add_nonneg (hd j) (hx j))
      (fun j => (add_le_add_left (hdu j) (x j)).trans (hupper j)) hdi
    rw [Madd] at hl
    exact le_sub_iff_add_le.mpr hl
  have hsatR : ∀ i, 0 < r i → r i = w i := by
    intro i hp
    have hni := hrn i hp
    have he' : x i = 0 := by
      rcases (show 0 ≤ x i from hx i).eq_or_lt with hi'|hi'
      · exact hi'.symm
      · have hb : r i + x i ≤ w i := hupper i
        linarith [hsat i hi']
    simp [r,n,cut,hni,he']
  have hrlt : M r < 1 := by linarith [M0 hn]
  obtain ⟨ε,heps,he',hrh⟩ := errorPiece hg hh hr hru hsatR hrlt
  have hε : ε < g := by simpa using sumError (y := 0) (v := 0) hg (by linarith) he' (.inr ⟨rfl,rfl⟩)
  have hjoin : ∀ s y, 0 ≤ s → s ≤ r → 0 ≤ y → y ≤ x → M s+M y = 1/2 →
      Q G s ≤ 1/50 + ε → False := by
    intro s y hs hsu hy hyu hsmy hq
    have hc := low (s+y) (fun i => add_nonneg (hs i) (hy i))
      (fun i => (add_le_add (hsu i) (hyu i)).trans (hupper i)) (by rwa [Madd])
    linarith only [hc,hq,hε,disjoint_cost hi hyu hy hs (fun j hj => hrn j (hj.trans_le (hsu j)))]
  have hxa := ha.2 x hx hxu hi
  by_contra! hbad
  change M n ≤ _ at hbad
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 5*α)] at hbad
  have hc : M n*α ≤ 3/5*M x := by linarith
  have hnp := M0 hn
  have hrp := M0 hr
  by_cases h : M n ≤ M x
  · obtain ⟨s,hs,hsu,hsm,hq⟩ := hrh
    obtain ⟨y,hy,hyu,hym⟩ := thin hx (show 0 ≤ (M x+M n)/2 by linarith) (by linarith)
    exact hjoin s y hs hsu hy hyu (by linarith) (by nlinarith [show M r ≤ 1 by linarith])
  by_cases h' : M n ≤ 1/2
  · obtain ⟨s,hs,hsu,hsm,hq⟩ := quotaE heps hr hrh (Ebound hr hrd)
      (show 0 ≤ (M n-M x)/2 by linarith) (by linarith)
    apply hjoin s x hs hsu hx le_rfl (by linarith)
    rw [hrm] at hq
    linarith [middle hal (lt_of_not_ge h) (by linarith) hc hxa]
  have hnu' : M n ≤ 3/5 := by
    apply le_of_mul_le_mul_right _ hap
    linarith
  have hm' : M (r+x) = 1-M n := by rw [Madd,hrm]; ring
  have hl := large ha hm (show 0 ≤ r+x from fun j => add_nonneg (hr j) (hx j))
    hupper (by linarith) (by linarith) (by linarith)
  apply hf
  apply hl.weaken
  have hq := disjoint_cost hi le_rfl hx hr hrn
  have hq' : Q G r ≤ M r*(α-M x)/2 :=
    div_le_div_of_nonneg_right (Ebound hr hrd) (by norm_num)
  rw [hrm] at hq'
  rw [hm']
  linarith [upper hap (by linarith : 1/2 ≤ M n) hc hxa (by linarith)]



variable {α δ : ℝ}
lemma residualHallE (ha : MaxI G w α) (hm : M w = 1) (hw : ∀ i, 0 < w i)
    (hg : 0 < g) (low : Lower G w g) (hh : Pieces G w g) (z : V → ℝ) (hz : 0 ≤ z)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 3/(5*α)*l)
    (hb : ∀ i, l*w i ≤ z i ∧ z i ≤ u*w i)
    (X Y : Finset V) (hxy : ∀ i ∈ X, ∀ j ∈ Y, ¬ G.adj i j) :
    (∑ i ∈ X, z i) + (∑ j ∈ Y, z j) ≤ ∑ i, z i := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  let S := X ∩ Y
  let x := cut (· ∈ S) w
  have hx : 0 ≤ x := cut0 _ hw0
  have hxu : x ≤ w := cutle _ hw0
  have hmbr (i : V) (hi : 0 < x i) : i ∈ X ∧ i ∈ Y := by
    simp only [x,cut,S,mem_inter] at hi
    split at hi
    · assumption
    · linarith
  have hi : Ind G x := fun i j h1 h2 => hxy i (hmbr i h1).1 j (hmbr j h2).2
  have hsat : ∀ i, 0 < x i → x i = w i := by
    intro i hip
    simp [x,cut,S,hmbr i hip]
  have hs : ∑ i ∈ S, z i ≤ ∑ i ∈ (X∪Y)ᶜ, z i := by
    have h1 : ∑ i ∈ S, z i ≤ u*M x := by
      unfold x
      rw [cutSum,mul_sum]
      exact sum_le_sum fun i _ => (hb i).2
    rcases (M0 hx).eq_or_lt with he|he
    · rw [←he,mul_zero] at h1
      exact h1.trans (sum_nonneg fun i _ => hz i)
    have h2 := expansionE ha hm hw0 hg low hh hx hxu hi he hsat
    have h3 : l * M (cut (Near G x) w) ≤ ∑ i ∈ (X∪Y)ᶜ, z i := by
      rw [←cutSum]
      unfold M
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hn : Near G x i
      · obtain ⟨j,hj,hji⟩ := hn
        have hm' := hmbr j hj
        have hn' : i ∉ X ∪ Y := by
          intro h
          rcases mem_union.mp h with h|h
          · exact hxy i h j hm'.2 (G.symm hji)
          · exact hxy j hm'.1 i h hji
        rw [show cut (Near G x) w i = w i from ite_eq_left ⟨j,hj,hji⟩,
          show cut (· ∈ (X∪Y)ᶜ) z i = z i from ite_eq_left (mem_compl.mpr hn')]
        exact (hb i).1
      · rw [show cut (Near G x) w i = 0 from ite_eq_right hn,mul_zero]
        exact cut0 _ hz i
    linarith only [h1,h3,mul_le_mul_of_nonneg_right hu he.le,mul_le_mul_of_nonneg_left h2.le hl]
  rw [←sum_union_inter,←sum_add_sum_compl (X ∪ Y)]
  exact add_le_add le_rfl hs


theorem symmetricReserveE (ha : MaxI G w α) (hm : M w = 1) (hw : ∀ i, 0 < w i)
    (hg : 0 < g) (low : Lower G w g) (hh : Pieces G w g) (hd : ∀ i, δ ≤ D G w i) :
    ∃ P : V → V → ℝ, (∀ i j, P i j = P j i) ∧
       (∀ i j, floorEntry G w (reserve α δ) i j ≤ P i j) ∧
       (∀ i j, ¬ G.adj i j → P i j = 0) ∧ (∀ i, ∑ j, P i j = w i) := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  obtain ⟨hal,hau⟩ := bounds ha hm hw0 (failure hg low)
  obtain ⟨i,_⟩ := nonempty (show 0 < M w by linarith)
  have hda := (hd i).trans (degree ha hw0 i)
  have hap : 0 < α := by linarith
  have hdp : 0 < 3/5-δ := by linarith
  let k := reserve α δ
  have hk : 0 ≤ k := div_nonneg (by linarith) (mul_pos hap hdp).le
  have he : k*(α*(3/5-δ)) = 3/5-α := div_mul_cancel₀ _ (mul_pos hap hdp).ne'
  have hl : 0 ≤ 1-k*α := by
    apply nonneg_of_mul_nonneg_left _ hdp
    linarith
  have hu : 1-k*δ ≤ 3/(5*α)*(1-k*α) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 5*α)]
    linarith
  let z := fun i => (1-k*D G w i)*w i
  have hz : ∀ i, (1-k*α)*w i ≤ z i ∧ z i ≤ (1-k*δ)*w i := by
    intro j
    constructor <;> apply mul_le_mul_of_nonneg_right _ (hw j).le
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (degree ha hw0 j) hk) _
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hd j) hk) _
  have hz0 : 0 ≤ z := fun j => (mul_nonneg hl (hw j).le).trans (hz j).1
  obtain ⟨P,hP,hr,hc⟩ := route z hz0 (residualHallE ha hm hw hg low hh z hz0 _ _ hl hu hz)
  refine ⟨fun i j => floorEntry G w k i j + (P i j + P j i)/2,?_,?_,?_,?_⟩
  · intro j r
    simp only [floorEntry,cut,show G.adj r j ↔ G.adj j r from ⟨G.symm,G.symm⟩]
    split <;> ring
  · intro j r
    apply le_add_of_nonneg_right
    exact div_nonneg (add_nonneg (hP _ _).1 (hP _ _).1) (by norm_num)
  · intro j r h
    simp [floorEntry,cut,h,(hP j r).2 h,(hP r j).2 (fun h' => h (G.symm h'))]
  · intro j
    simp only [floorEntry,sum_add_distrib,←mul_sum,←sum_div,hr,hc]
    change k*w j*D G w j + (z j + z j)/2 = w j
    unfold z
    ring


theorem fromH (hd : 0 ≤ δ) (hdg : δ < g)
    (H : ∀ x, 0 ≤ x → x ≤ w → 0 < M x → M x < 1 →
      Has G x (M x/2) (M x^2*(1/50+g+δ*(1-M x)))) : Pieces G w g := by
  intro x hx hu _ hp hm
  obtain ⟨s,hs,hsu,hsm,hq⟩ := H _ hx hu hp hm
  refine ⟨s,hs,hsu,hsm,?_⟩
  have h1 : 0 < g-δ*M x := by nlinarith
  linarith [mul_pos (mul_pos hp (sub_pos.mpr hm)) h1]

#check @residualHallE
#print axioms residualHallE
#check @symmetricReserveE
#print axioms symmetricReserveE
#check @fromH
#print axioms fromH

variable [DecidableEq V]
theorem combineE {β : ℝ} {w : V → ℝ} {M : V → V → ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, ∑ j, M i j ≤ 2*w i/5)
    (hn : ∀ s, box univ s → wt w s = 1/2 → β ≤ cost M s) {X Y : Finset V} {u v : V → ℝ}
    (hu : box (X \ Y) u) (hv : box (Y \ X) v) {p c : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ mass w (X ∩ Y))
    (hc : 0 ≤ c) (hc' : c ≤ mass w (X ∪ Y)ᶜ)
    (heq : wt w u + wt w v + p + c = 1/2) :
    β ≤ cost M u + cost M v + rect M X Y + 2*c/5 := by
  obtain ⟨d,hb,hp0⟩ := portion hp hp'
  obtain ⟨t,ht,hc0⟩ := portion hc hc'
  let s i := u i + v i + d i
  have hbox : box univ (fun i => s i + t i) := by
    intro i
    have hh := hu i
    have hh' := hv i
    have hi := hb i
    have he := ht i
    simp only [mem_sdiff,mem_inter,mem_union,mem_compl] at hh hh' hi he
    dsimp [s]
    by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> grind
  have ht0 (i : V) := (ht i).1
  have hb0 : box univ s := by
    intro i
    exact ⟨by dsimp [s]; linarith only [(hu i).1,(hv i).1,(hb i).1],
      by linarith only [(hbox i).2.1,ht0 i],by simp⟩
  have hw0 : wt w (fun i => s i + t i) = 1/2 := by
    simp only [wt,s,add_mul,sum_add_distrib] at heq hp0 hc0 ⊢
    linarith only [heq,hp0,hc0]
  have haux (i j : V) : s i*s j*deleted M X Y i j ≤
      u i*u j*M i j + v i*v j*M i j := by
    unfold deleted
    split
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (hu i).1 (hu j).1) (hm i j))
        (mul_nonneg (mul_nonneg (hv i).1 (hv j).1) (hm i j))
    · have h1 := (hu i).2.2
      have h2 := (hu j).2.2
      have h3 := (hv i).2.2
      have h4 := (hv j).2.2
      have h5 := (hb i).2.2
      have h6 := (hb j).2.2
      simp only [mem_sdiff,mem_inter] at h1 h2 h3 h4 h5 h6
      dsimp [s]
      apply le_of_eq
      grind
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => haux i j
  simp only [sum_add_distrib] at hsum
  have hdel : cost (deleted M X Y) s ≤ cost M u + cost M v := by
    unfold cost
    linarith only [hsum]
  have hh := fill hm hs hd (s := s) (t := t) hbox ht0
  linarith only [hn _ hbox hw0,hh,hdel,restore hm hs X Y hb0,hc0]


omit [DecidableEq V] in
lemma pieceE (hw : 0 ≤ w) (hg : 0 < g) (hh : Pieces G w g)
    {S : Finset V} (hm : mass w S < 1) :
    ∃ ε, 0 ≤ ε ∧ (ε < g*mass w S ∨ (ε = 0 ∧ mass w S = 0)) ∧
      Has G (piece w S) (mass w S/2) ((mass w S)^2/50 + ε) := by
  rw [←piece_mass] at hm ⊢
  apply errorPiece hg hh (cut0 _ hw) (cutle _ hw) _ hm
  intro i hi
  by_cases h : i ∈ S <;> simp [piece,cut,h] at *

omit [DecidableEq V] in
lemma witnessE {S : Finset V} {v B : ℝ}
    (hw : ∀ i, 0 < w i) (heps : 0 ≤ ε)
    (hh : Has G (piece w S) (mass w S/2) ((mass w S)^2/50 + ε))
    (ha : MaxI G (piece w S) a) (hp : Price (mass w S) a v B) :
    ∃ u, box S u ∧ wt w u = mass w S/2+v ∧ cost (edge G w) u ≤ B+ε := by
  rw [←piece_mass] at hh hp ⊢
  exact as_fraction hw (priceE heps (cut0 _ (fun i => (hw i).le : 0 ≤ w)) ha hh hp)

variable {θ : ℝ}
omit [DecidableEq V] in
private theorem row_bound (hw : 0 ≤ w) (hm : M w = 1) (hf : Fail G w) (i : V) :
    ∑ j, edge G w i j ≤ 2*w i/5 := by
  obtain ⟨a,ha⟩ := existsMaxI G hw
  have hd := (degree ha hw i).trans (bounds ha hm hw hf).2.le
  rw [edge_row]
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ w i from hw i)]

private theorem complement_bound (hw : 0 ≤ w) (hm : M w = 1) (hf : Fail G w) (X Y : Finset V) :
    rect (edge G w) Xᶜ Yᶜ ≤ 2*(mass w (X \ Y)+mass w (X ∪ Y)ᶜ)/5 := by
  rw [rect_swap (edge_symm G w)]
  have he : mass w (X \ Y) + mass w (X ∪ Y)ᶜ = mass w Yᶜ := by
    have h1 := mass_split w Y X
    rw [inter_comm Y X] at h1
    have h2 : mass w Y + mass w Yᶜ = ∑ i, w i := sum_add_sum_compl _ _
    linarith only [partition_mass w X Y,h1,h2]
  rw [he]
  unfold mass rect
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro i _
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => edge_nonneg G hw i j)
    (row_bound hw hm hf i)
private theorem sorted (hw : ∀ i, 0 < w i) (hm : M w = 1) (hg : 0 < g)
    (low : Lower G w g) (hh : Pieces G w g) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (X Y : Finset V)
    (ho : mass w (X \ Y) ≤ mass w (Y \ X)) :
    budget θ w X Y + (1-θ)*rect (edge G w) Xᶜ Yᶜ/8 ≤ 50*rect (edge G w) X Y ∧
    (0 < budget 1 w X Y ∨
      (mass w (X ∩ Y) < mass w (X ∪ Y)ᶜ ∧ 0 ≤ budget 1 w X Y) →
      budget 1 w X Y < 50*rect (edge G w) X Y) := by
  have hf := failure hg low
  have hw0 : 0 ≤ w := fun i => (hw i).le
  have hn (S : Finset V) : 0 ≤ mass w S := sum_nonneg fun i _ => hw0 i
  have hT := (partition_mass w X Y).trans hm
  have he := edge_nonneg G hw0
  have hen : 0 ≤ rect (edge G w) X Y := sum_nonneg fun i _ => sum_nonneg fun j _ => he i j
  have hl : ∀ s, box univ s → wt w s = 1/2 → 1/50+g ≤ cost (edge G w) s := by
    intro s hb hs
    rw [cost_eq]
    exact low _ (fun i => mul_nonneg (hb i).1 (hw0 i))
      (fun i => mul_le_of_le_one_left (hw0 i) (hb i).2.1) hs
  have hco := @combineE V _ _ (1/50+g) w (edge G w) he (edge_symm G w) (row_bound hw0 hm hf)
    hl X Y
  obtain ⟨a,ha⟩ := existsMaxI G (show 0 ≤ piece w (X \ Y) from cut0 _ hw0)
  obtain ⟨b,hb⟩ := existsMaxI G (show 0 ≤ piece w (Y \ X) from cut0 _ hw0)
  unfold budget
  simp only [min_eq_left ho,one_mul]
  apply scalarCut (a := a) (hn _) ho (hn _) (hn _) hT hen (complement_bound hw0 hm hf X Y)
    _ (deletion_bound hw hm hf X Y hb) _ hθ hθ'
  · intro hy
    obtain ⟨ex,hx,hx',px⟩ := pieceE hw0 hg hh (ho.trans_lt hy)
    obtain ⟨ey,hy0,hy',py⟩ := pieceE hw0 hg hh hy
    have hsum := sumError hg (by linarith only [hT,hn (X ∩ Y),hn (X ∪ Y)ᶜ]) hx' hy'
    obtain ⟨u,hu,hu',hu''⟩ := witnessE hw hx px ha .half
    obtain ⟨v,hv,hv',hv''⟩ := witnessE hw hy0 py hb .half
    have hp := hn (X ∩ Y)
    have hc := hn (X ∪ Y)ᶜ
    rw [max_def]
    split
    · have h := hco hu hv hp le_rfl (show 0 ≤ (mass w (X ∪ Y)ᶜ - mass w (X ∩ Y))/2 by linarith)
        (by linarith) (by linarith)
      linarith only [hsum,h,hu'',hv'']
    · have h := hco hu hv (show 0 ≤ (mass w (X ∪ Y)ᶜ + mass w (X ∩ Y))/2 by linarith)
        (by linarith) le_rfl hc (by linarith)
      linarith only [hsum,h,hu'',hv'']
  · intro hy v t E F hvt hX hY
    obtain ⟨ex,hx,hx',px⟩ := pieceE hw0 hg hh (ho.trans_lt hy)
    obtain ⟨ey,hy0,hy',py⟩ := pieceE hw0 hg hh hy
    have hsum := sumError hg (by linarith only [hT,hn (X ∩ Y),hn (X ∪ Y)ᶜ]) hx' hy'
    obtain ⟨u,hu,hu',hu''⟩ := witnessE hw hx px ha hX
    obtain ⟨s,hs,hs',hs''⟩ := witnessE hw hy0 py hb hY
    have h := hco hu hs (hn _) le_rfl le_rfl (hn _) (by linarith)
    linarith only [hsum,h,hu'',hs'']

private theorem swap_budget (θ : ℝ) (w : V → ℝ) (X Y : Finset V) :
    budget θ w X Y = budget θ w Y X := by
  unfold budget
  rw [inter_comm X Y,union_comm X Y,min_comm (mass w (X \ Y)) (mass w (Y \ X)),
    add_comm (mass w (X \ Y)) (mass w (Y \ X))]

/-- Equation (2), with its strict θ = 1 endpoint. -/
theorem rectangleE (hw : ∀ i, 0 < w i) (hm : M w = 1) (hg : 0 < g)
    (low : Lower G w g) (hh : Pieces G w g) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (X Y : Finset V) :
    budget θ w X Y + (1-θ)*rect (edge G w) Xᶜ Yᶜ/8 ≤ 50*rect (edge G w) X Y ∧
    (0 < budget 1 w X Y ∨
      (mass w (X ∩ Y) < mass w (X ∪ Y)ᶜ ∧ 0 ≤ budget 1 w X Y) →
      budget 1 w X Y < 50*rect (edge G w) X Y) := by
  rcases le_total (mass w (X \ Y)) (mass w (Y \ X)) with h|h
  · exact sorted hw hm hg low hh hθ hθ' X Y h
  · rw [swap_budget θ w X Y,swap_budget 1 w X Y,inter_comm X Y,union_comm X Y,
      rect_swap (edge_symm G w) X Y,rect_swap (edge_symm G w) Xᶜ Yᶜ]
    exact sorted hw hm hg low hh hθ hθ' Y X h

/-- Equation (1) for the exact same probability weights and every allowed profile. -/
theorem boundedTransportE (hw : ∀ i, 0 < w i) (hm : M w = 1) (hg : 0 < g)
    (low : Lower G w g) (hh : Pieces G w g) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (f : V → ℝ)
    (h : ∀ i, |f i - w i/2| ≤ θ*w i/8) (he : ∑ i, f i = 1/2) :
    ∃ P : V → V → ℝ, (∀ i j, (1-θ)*edge G w i j/8 ≤ P i j ∧ P i j ≤ 50*edge G w i j) ∧
      (∀ i, ∑ j, P i j = f i) ∧ (∀ j, ∑ i, P i j = w j - f j) :=
  profileTransport θ w f (edge G w) hθ hm he h (edge_nonneg G (fun i => (hw i).le))
    fun X Y => (rectangleE hw hm hg low hh hθ hθ' X Y).1


#print Lower
#print Pieces
#check @failure
#print axioms failure
#check @errorPiece
#print axioms errorPiece
#check @sumError
#print axioms sumError
#check @quotaE
#print axioms quotaE
#check @smallE
#print axioms smallE
#check @quota5E
#print axioms quota5E
#check @priceE
#print axioms priceE
#check @expansionE
#print axioms expansionE
#check @combineE
#print axioms combineE
#check @pieceE
#print axioms pieceE
#check @witnessE
#print axioms witnessE
#check @rectangleE
#print axioms rectangleE
#check @boundedTransportE
#print axioms boundedTransportE
end Excess
