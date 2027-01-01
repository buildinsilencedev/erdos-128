import A.Expansion
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {x w : V → ℝ} {G : Graph V} {a : ℝ}
def psi (u : ℝ) := u^2/2+1/64-(max (1/8-u) 0)^2

theorem drop (u v : ℝ) (h : v≤u) : v*(u-v)≤psi u-psi v := by
  have e := max_le_max (show 1/8-u≤1/8-v by linarith) (le_refl (0:ℝ))
  unfold psi
  nlinarith [le_max_right (1/8-u) 0,sq_nonneg (u-v)]

theorem lower (u : ℝ) : (1/2-u)*u/2≤psi u := by
  unfold psi
  rcases max_choice (1/8-u) 0 with h|h <;> rw [h] <;> nlinarith [sq_nonneg (u-1/8)]

theorem greedy15 (G : Graph V) (hx : 0 ≤ x) (hu : x ≤ w) (hm : M x ≤ 1/2) :
    ∃ y, 0 ≤ y ∧ y ≤ w ∧ M x ≤ M y ∧ M y ≤ 1/2 ∧
      Q G y+psi (1/2-M y) ≤ Q G x+psi (1/2-M x) ∧
      (M y = 1/2 ∨ ∀ i, y i < w i → 1/2-M y ≤ D G y i) := by
  generalize he : (univ.filter fun i => x i < w i ∧ D G x i < 1/2-M x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hp : ∀ i, x i < w i → 1/2-M x ≤ D G x i
    · exact ⟨x,hx,hu,le_rfl,hm,by simp,.inr hp⟩
    push Not at hp
    obtain ⟨i,hi,hp⟩ := hp
    let m := min (w i - x i) (1/2-M x-D G x i)
    let z := fun j => if j = i then m else 0
    have hm0 : 0 ≤ m := le_min (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hp.le)
    have hz : 0 ≤ z := by intro j; dsimp [z]; split <;> simp [hm0]
    have hzu : z ≤ w-x := by
      intro j
      dsimp [z]
      split
      · next he => subst j; exact min_le_left _ _
      · exact sub_nonneg.mpr (hu j)
    have hzm : M z = m := by simp [M,z]
    have hzi : Ind G z := by
      intro j k hj hk e
      simp only [z] at hj hk
      split at hj <;> split at hk <;> try linarith
      subst j; subst k; exact G.free e e e
    have hq : Q G (z+x)+psi (1/2-M (z+x)) ≤ Q G x+psi (1/2-M x) := by
      rw [Qadd, Qind hz hzi,Madd]
      have he' : E G z x = m * D G x i := by simp [E,z,ite_mul]
      rw [he',hzm]
      have l : m≤1/2-M x-D G x i := min_le_right _ _
      linarith only [drop (1/2-M x) (1/2-(m+M x)) (by linarith),mul_nonneg hm0 (sub_nonneg.mpr l)]
    obtain ⟨hy,hyu⟩ := extend hx hz hzu
    have hym : M (z+x) ≤ 1/2 := by rw [Madd,hzm]; linarith [show m ≤ 1/2-M x by linarith [show m≤1/2-M x-D G x i from min_le_right _ _,D0 G hx i]]
    have hyml : M x ≤ M (z+x) := by rw [Madd,hzm]; linarith
    rcases hym.eq_or_lt with h|h
    · exact ⟨_,hy,hyu,hyml,hym,hq,.inl h⟩
    have mono := Dmono G (show x≤z+x from fun j => le_add_of_nonneg_left (hz j))
    have hs : (univ.filter fun j => (z+x) j < w j ∧ D G (z+x) j < 1/2-M (z+x)).card < n := by
      rw [←he]
      apply card_lt_card
      constructor
      · intro j hj
        obtain ⟨_,l,r⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (le_add_of_nonneg_left (hz j)) l,by linarith [mono j]⟩
      · intro hl
        obtain ⟨_,l,r⟩ := mem_filter.mp (hl (mem_filter.mpr ⟨mem_univ i,hi,hp⟩))
        rw [Madd,hzm] at r
        rcases min_choice (w i-x i) (1/2-M x-D G x i) with g|g
        · change m=w i-x i at g
          simp [z,g] at l
        change m=1/2-M x-D G x i at g
        linarith [mono i]
    obtain ⟨y,h1,h2,h3,h4,h5,h6⟩ := ih _ hs hy hyu hym rfl
    exact ⟨y,h1,h2,hyml.trans h3,h4,by linarith,h6⟩


theorem terminal (ha : MaxI G w a) (hm : M w=1)
    (hx : 0≤x) (hu : x≤w) (hax : a≤M x) (hxm : M x≤1/2) (xp : 0<M x) :
    Has G w (1/2) (Q G x+psi (1/2-M x)) := by
  obtain ⟨y,hy,hyu,hyl,hym,hyq,stop⟩ := greedy15 G hx hu hxm
  let u := 1/2-M y
  have ht : 0≤u := sub_nonneg.mpr hym
  have hlow : M y*u/2≤psi u := by simpa [u] using lower u
  apply Has.weaken _ (show Q G y+M y*u/2≤Q G x+psi (1/2-M x) by linarith)
  rcases stop with he|stop
  · exact ⟨y,hy,hyu,he,by simp [u,he]⟩
  obtain ⟨d,hd,hdu,hdm,hdp⟩ := pairSelect ha hy hyu (hax.trans hyl) (by linarith)
  rw [hm] at hdm
  have hl : ∀ i, 0 < d i → u ≤ D G y i := fun i hi => stop i (sub_pos.mp (hi.trans_le (hdu i)))
  obtain ⟨i,hi⟩ := good G hy (by linarith) hd hl hdp
  let e := cut (G.adj i) d
  have he : 0 ≤ e := cut0 _ hd
  have heu : e ≤ d := cutle _ hd
  have hei : Ind G e := Nind _ _ _
  by_cases h : u ≤ M e
  · obtain ⟨z,hz,hzu,hzm⟩ := thin he ht h
    obtain ⟨h1,h2⟩ := extend hy hz (hzu.trans (heu.trans hdu))
    refine ⟨_,h1,h2,by rw [Madd,hzm]; unfold u; ring,?_⟩
    rw [Qadd,Qind hz (hei.sub hzu)]
    have hb := Ebound hz (fun j hj => hdp j (hj.trans_le ((hzu.trans heu) j)))
    rw [hzm] at hb
    linarith
  have hd' : u+u ≤ M d := by unfold u; linarith
  have hr : 0 ≤ d-e := fun j => sub_nonneg.mpr (heu j)
  obtain ⟨f,hf,hfu,hfm⟩ := thin hr (show 0 ≤ u-M e by linarith) (by rw [Msub]; linarith)
  have hfd : f ≤ d := hfu.trans fun j => sub_le_self _ (he j)
  have hz : 0 ≤ f+e := fun j => add_nonneg (hf j) (he j)
  have hzu : f+e ≤ d := fun j => le_sub_iff_add_le.mp (hfu j)
  obtain ⟨h1,h2⟩ := extend hy hz (hzu.trans hdu)
  refine ⟨_,h1,h2,by rw [Madd,Madd,hfm]; unfold u;ring,?_⟩
  rw [Qadd,Qadd,Qind he hei,Eadd]
  have hb := Ebound hf (fun j hj => hdp j (hj.trans_le (hfd j)))
  have hfe := Ebound hf (fun j _ => Dle G he j)
  have hff : Q G f ≤ M f*M f/2 := by
    unfold Q
    exact div_le_div_of_nonneg_right (Ebound hf (fun j _ => Dle G hf j)) (by norm_num)
  rw [hfm] at hb hfe hff
  change E G e y - (u+M y/2)*M e ≤ -u*M d/2 at hi
  linarith only [hi,hb,hfe,hff,mul_le_mul_of_nonneg_left hd' ht,
    sq_nonneg (M e-u)]



theorem maxPos (ha : MaxI G w a) (nw : 0≤w) (mw : M w=1) : 0<a := by
  obtain ⟨i,h⟩ := AstraA.nonempty (show 0<M w by linarith)
  let z := cut (·=i) w
  have zi : Ind G z := by
    intro j k p q e
    simp only [z,cut] at p q
    split at p <;> split at q <;> try linarith
    subst j;subst k;exact G.free e e e
  exact lt_of_lt_of_le (show 0<M z by simpa [M,z,cut] using h)
    (ha.2 z (cut0 _ nw) (cutle _ nw) zi)

theorem psiFormula (u : ℝ) : psi u=(1/2-u)*u/2+(max (u-1/8) 0)^2 := by
  unfold psi
  rcases le_total u (1/8) with h|h
  · rw [max_eq_left (by linarith : 0≤1/8-u),max_eq_right (by linarith : u-1/8≤0)];ring
  rw [max_eq_right (by linarith : 1/8-u≤0),max_eq_left (by linarith : 0≤u-1/8)];ring

theorem extensionD1 (G : Graph V) (mw : M w=1) (nx : 0≤x) (cap : x≤w) (m : M x≤1/2) :
    Has G w (1/2) (Q G x+psi (1/2-M x)) := by
  have nw := nx.trans cap
  obtain ⟨a,ha⟩ := existsMaxI G nw
  have p := maxPos ha nw mw
  rcases le_total a (M x) with h|h
  · exact terminal ha mw nx cap h m (p.trans_le h)
  obtain ⟨y,ny,cy,ind,eq⟩ := ha.1
  have n : 0≤Q G x := div_nonneg (sum_nonneg fun i _ => mul_nonneg (nx i) (D0 G nx i)) (by norm_num)
  rcases le_total a (1/2) with b|b
  · have t := terminal ha mw ny cy eq.ge (eq.trans_le b) (by linarith)
    rw [Qind ny ind,eq] at t
    exact t.weaken (by linarith [drop (1/2-M x) (1/2-a) (by linarith), mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)])
  obtain ⟨z,nz,cz,mz⟩ := thin ny (by norm_num : (0:ℝ)≤1/2) (by linarith)
  refine ⟨z,nz,cz.trans cy,mz,?_⟩
  rw [Qind nz (ind.sub cz)]
  linarith [lower (1/2-M x),mul_nonneg (M0 nx) (sub_nonneg.mpr m)]

theorem cap15 (G : Graph V) (mw : M w=1) (nw : 0≤w) :
    Has G w (1/2) (3/80) := by
  obtain ⟨a,ha⟩ := existsMaxI G nw
  rcases le_total a (3/10) with h|h
  · have deg (i) : D G w i≤a := ha.2 _ (cut0 _ nw) (cutle _ nw) (Nind G w i)
    have q : Q G w≤3/20 := by
      unfold Q
      have ee := Ebound nw (fun i _ => deg i)
      rw [mw] at ee
      linarith
    obtain ⟨l,u⟩ := scale01 nw (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    refine ⟨_,l,u,?_,?_⟩
    · rw [Mscale,mw,mul_one]
    rw [Qscale];linarith
  obtain ⟨y,ny,cy,ind,eq⟩ := ha.1
  obtain ⟨z,nz,cz,mz⟩ := thin ny (by norm_num : (0:ℝ)≤3/10) (by linarith)
  have t := extensionD1 G mw nz (cz.trans cy) (by linarith)
  rw [Qind nz (ind.sub cz),mz] at t
  exact t.weaken (by norm_num [psi,max_def])

end AuditXV
