import ExcessPieces

/- Optional quantitative refinement in the middle regime of §3.3. -/
noncomputable section
namespace Excess
open Finset Astra AstraA
open scoped Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w x : V → ℝ} {a g δ : ℝ}

theorem quotaRate {c : ℝ} {v : ℝ} (hw : 0 ≤ w) (hh : Has G w (M w/2) (M w^2*c))
    (hd : E G w w ≤ M w*a) (hv : 0 ≤ v) (hvu : v ≤ M w/2) :
    Has G w (M w/2+v) ((M w-2*v)^2*c + v*a) := by
  by_cases he : M w = 0
  · have : v = 0 := by linarith
    simpa [this] using hh
  have hm := lt_of_le_of_ne (M0 hw) (Ne.symm he)
  obtain ⟨s,hs,hu,hsm,hq⟩ := hh
  have hx : ∃ x, 0 ≤ x ∧ x ≤ w ∧ M x = M w/2 ∧ Q G x ≤ M w^2*c ∧ E G x w ≤ Q G w := by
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
    have h4 : (1-t)^2*(M w^2*c) = (M w-2*v)^2*c := by
      rw [←htm]; ring
    linarith

theorem strongerMiddle {α b : ℝ} (ha : MaxI G w α) (hm : M w = 1) (hw : 0 ≤ w)
    (low : Lower G w g)
    (H : ∀ y, 0 ≤ y → y ≤ w → 0 < M y → M y < 1 →
      Has G y (M y/2) (M y^2*(1/50+g+δ*(1-M y))))
    (hx : 0 ≤ x) (hxu : x ≤ w) (hi : Ind G x) (hxp : 0 < M x)
    (hb : M (cut (Near G x) w) = b) (hl : M x < b) (hu : b ≤ 1/2) :
    8*(1/50+g)*b*(1-b)-2*δ*(M x+b)*(1-2*b)^2 ≤ (b-M x)*(α-M x) := by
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
  change M n = b at hb
  rw [hb] at hrm
  have hh := H r hr hru (by linarith) (by linarith)
  obtain ⟨z,hz,hzu,hzm,hq⟩ := quotaRate hr hh (Ebound hr hrd)
    (show 0 ≤ (b-M x)/2 by linarith) (by linarith)
  have hlb := low (z+x) (fun i => add_nonneg (hz i) (hx i))
    (fun i => (add_le_add (hzu i) le_rfl).trans (hupper i)) (by rw [Madd]; linarith)
  have hcost := disjoint_cost hi le_rfl hx hz (fun j hj => hrn j (hj.trans_le (hzu j)))
  rw [hrm] at hq
  linarith only [hlb,hcost,hq]

#check @quotaRate
#print axioms quotaRate
#check @strongerMiddle
#print axioms strongerMiddle
end Excess
