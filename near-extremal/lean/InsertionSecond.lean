import InsertionLaw
import Saturation
namespace Insertion
open Finset Filter Topology AstraA Checkpoint
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {w h s b : V → ℝ} {G : Graph V} {N : Finset V} {β δ : ℝ}

theorem strictActive (hm : M w = 1) (d : ℝ)
    (ho : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, Exchange.Half (w+t • h) x ∧ Q G x < β+t*d)
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    :
    ∃ s b, Exchange.Half w s ∧ (Exchange.free w s).card ≤ 1 ∧ Q G s = β ∧
      M b = 0 ∧ E G b s ≤ d ∧
      (∀ i, s i = 0 → 0 ≤ b i) ∧ (∀ i, s i = w i → b i ≤ h i) ∧
      (E G b s = d → Q G b < 0) ∧
      ∃ k, ∀ i, i ≠ k → (s i = w i ∧ b i = h i) ∨ (s i = 0 ∧ b i = 0) := by
  have : Nonempty V := by
    obtain ⟨i,_⟩ := AstraA.nonempty (x := w) (by linarith : 0 < M w)
    exact ⟨i⟩
  have hpat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : Finset V × V,
      let u := form w (1/2) p + t • form h 0 p
      Exchange.Half (w+t • h) u ∧ Q G u < β+t*d := by
    filter_upwards [ho] with t ht
    obtain ⟨x,hx,hq⟩ := ht
    obtain ⟨s,hs,hf,hc⟩ := Exchange.cheaper (ms G) (md G) (mn G)
      (s := x) (w := w+t • h) hx
    rw [eqCost,eqCost] at hc
    obtain ⟨p,e⟩ := pattern hs hf
    refine ⟨p,?_⟩
    rw [affine] at e
    rw [← e]
    exact ⟨hs,hc.trans_lt hq⟩
  obtain ⟨p,fp⟩ := frequently_exists.mp hpat.frequently
  let s := form w (1/2) p
  let b := form h 0 p
  have ff : ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Exchange.Half (w+t • h) (s+t • b) ∧
      Q G s + t*E G b s + t^2*Q G b < β+t*d := by
    exact (fp.and_eventually self_mem_nhdsWithin).mono fun t ht =>
      ⟨ht.2,ht.1.1,by rw [← cost_line];exact ht.1.2⟩
  obtain ⟨t,ht,hts,htq⟩ := ff.exists
  have hbox (i : V) : 0 ≤ s i ∧ s i ≤ w i :=
    ⟨ge_of_tendsto_of_frequently (lim_line (s i) (b i)) (ff.mono fun _ e => (e.2.1.1 i).1),
      le_of_tendsto_of_tendsto_of_frequently (lim_line (s i) (b i)) (lim_line (w i) (h i))
        (ff.mono fun _ e => (e.2.1.1 i).2)⟩
  have hm' : ∃ᶠ t : ℝ in 𝓝[>] 0, M s + t*M b = 1/2 := ff.mono fun t e => by
    rw [← Mscale,← Madd]; exact e.2.1.2
  have hs : M s = 1/2 := le_antisymm
    (le_of_tendsto_of_frequently (lim_line _ _) (hm'.mono fun _ e => e.le))
    (ge_of_tendsto_of_frequently (lim_line _ _) (hm'.mono fun _ e => e.ge))
  have hb : M b = 0 := by
    obtain ⟨u,he,hu⟩ := (hm'.and_eventually self_mem_nhdsWithin).exists
    exact (mul_eq_zero.mp (show u*M b = 0 by linarith)).resolve_left (ne_of_gt hu)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Q G s = β := by
    apply le_antisymm _ (hl s ⟨hbox,hs⟩)
    have l := (lim_line (Q G s) (E G b s)).add ((hid.pow 2).mul_const (Q G b))
    simpa using le_of_tendsto_of_tendsto_of_frequently l (lim_line β d) (ff.mono fun _ e => e.2.2.le)
  have he : E G b s ≤ d := by
    apply le_of_tendsto_of_frequently (lim_line (E G b s) (Q G b))
    exact ff.mono fun u e => le_of_mul_le_mul_left (by nlinarith only [e.2.2,hc]) e.1
  refine ⟨s,b,⟨hbox,hs⟩,form_free w s p rfl,hc,hb,he,?_,?_,?_,?_⟩
  · intro i e
    have h1 : 0 ≤ s i+t*b i := (hts.1 i).1
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  · intro i e
    have h1 : s i+t*b i ≤ w i+t*h i := (hts.1 i).2
    exact le_of_mul_le_mul_left (by linarith) ht
  · intro e
    change E G b s = d at e
    rw [e,hc] at htq
    exact neg_of_mul_neg_right (show t^2*Q G b < 0 by linarith) (sq_pos_of_pos ht).le


  · refine ⟨p.2,fun i hi => ?_⟩
    by_cases h' : i ∈ p.1 <;> simp [s,b,form,hi,h']

def full (w s h : V → ℝ) := cut (fun i => s i = w i) h

theorem shift {u l : ℝ} (hs : Exchange.Half w s)
    (hz : ∀ i, w i = 0 → h i = 0) (hl : valid G w s l) (hu : valid G w s u) :
    (∑ i, h i*price G s u i) = (∑ i, h i*price G s l i)+(u-l)*M (full w s h) := by
  unfold M
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold price full cut
  rcases (hs.1 i).2.eq_or_lt with e|e
  · simp only [e,ite_true]
    rcases (hs.1 i).1.eq_or_lt with e'|e'
    · rw [hz i (e.symm.trans e'.symm)];ring
    · rw [max_eq_left (sub_nonneg.mpr (hu.1 i e')),max_eq_left (sub_nonneg.mpr (hl.1 i e'))];ring
  · simp [e.ne,max_eq_right (sub_nonpos.mpr (hu.2 i e)),max_eq_right (sub_nonpos.mpr (hl.2 i e))]

theorem slope_eq (hb : M b = 0) (he : M (full w s h) = 0)
    (hz : ∀ i, w i = 0 → h i = 0)
    (hp : ∃ k, ∀ i, i ≠ k → (s i = w i ∧ b i = h i) ∨ (s i = 0 ∧ b i = 0)) :
    b = full w s h := by
  obtain ⟨k,hk⟩ := hp
  have eq (i : V) (hi : i ≠ k) : b i = full w s h i := by
    rcases hk i hi with ⟨a,c⟩|⟨a,c⟩
    · simp [full,cut,a,c]
    · unfold full cut
      split
      · rename_i e
        exact c.trans (hz i (e.symm.trans a)).symm
      · exact c
  funext i
  by_cases hi : i = k
  · subst i
    have h1 : M b = b k + ∑ j ∈ univ.erase k, b j := (add_sum_erase _ b (mem_univ k)).symm
    have h2 : M (full w s h) = full w s h k + ∑ j ∈ univ.erase k, full w s h j :=
      (add_sum_erase _ _ (mem_univ k)).symm
    have h3 : (∑ j ∈ univ.erase k, b j) = ∑ j ∈ univ.erase k, full w s h j :=
      sum_congr rfl fun j hj => eq j (mem_erase.mp hj).1
    linarith
  exact eq i hi

/-- A zero price pairing in a first-order critical direction forces a
    negative full-set curvature if every small positive step decreases cost. -/
theorem curvature (hm : M w = 1)
    (ho : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, Exchange.Half (w+t • h) x ∧
      Q G x < β+t*(δ*(∑ i ∈ N, h i)))
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    (hz : ∀ i, w i = 0 → h i = 0)
    (L : Corner G w β → ℝ) (hv : ∀ s, valid G w s.val (L s))
    (ha : ∀ s, (∑ i, h i*adjP G s.val (L s) δ N i) = 0)
    (hg : ∀ s, M (full w s.val h) = 0 ∨
      ∃ a, 0 < a ∧ valid G w s.val (L s-a) ∧ valid G w s.val (L s+a)) :
    ∃ s : Corner G w β, M (full w s.val h) = 0 ∧ Q G (full w s.val h) < 0 := by
  obtain ⟨s,b,hs,fr,q,hb,he,h0,h1,hq,hp⟩ := strictActive hm _ ho hl
  let k : Corner G w β := ⟨s,hs,fr,q⟩
  have hc := ha k
  rw [adjust] at hc
  change (∑ i, h i*price G s (L k) i) + _ = 0 at hc
  have hd := lower_linear hs (hv k) hb h0 h1
  have eq : M (full w s h) = 0 := by
    rcases hg k with e|⟨a,hpos,hu,ht⟩
    · exact e
    have h2 := lower_linear hs hu hb h0 h1
    have h3 := lower_linear hs ht hb h0 h1
    rw [shift hs hz (hv k) hu] at h2
    rw [shift hs hz (hv k) ht] at h3
    exact (mul_eq_zero.mp (show a*M (full w s h) = 0 by linarith)).resolve_left hpos.ne'
  refine ⟨k,eq,?_⟩
  change Q G (full w s h) < 0
  rw [← slope_eq hb eq hz hp]
  exact hq (by linarith)

omit [Fintype V] in
def compatible (G : Graph V) (h : V → ℝ) := ∀ i j, G.adj i j → 0 ≤ h i*h j

theorem nonnegative (s w : V → ℝ) (hc : compatible G h) :
    0 ≤ Q G (full w s h) := by
  unfold Q E
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  unfold D M
  rw [mul_sum]
  apply sum_nonneg
  intro j _
  unfold full cut
  split_ifs <;> first | exact hc i j (by assumption) | simp

theorem bigger (hne : h ≠ 0) (hp : 0 ≤ ∑ i, w i*h i) {t : ℝ} (ht : 0 < t) :
    (∑ i, (w i)^2) < ∑ i, ((w+t • h) i)^2 := by
  have h2 : 0 < ∑ i, h i^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact (sq_pos_of_ne_zero hi).trans_le
      (single_le_sum (f := fun j => h j ^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have e : (∑ i, ((w+t • h) i)^2) =
      (∑ i, (w i)^2) + 2*t*(∑ i, w i*h i) + t^2*(∑ i, h i^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  linarith only [mul_nonneg (show 0 ≤ 2*t by positivity) hp,mul_pos (sq_pos_of_pos ht) h2]

open Slots
variable {U : Type*} [Fintype U] {H : Graph (Host U)} {v g : Host U → ℝ}

theorem tie (best : Best δ (v,β)) (ass : Slots.Assigned H v) (hw : 0 ≤ v) (hm : M v = 1)
    (hz : ∀ i, v i = 0 → g i = 0) (hh : M g = 0) (hne : g ≠ 0)
    (hp : 0 ≤ ∑ i, v i*g i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x, Exchange.Half (v+t • g) x ∧
      Q H x < β+t*(δ*(∑ i ∈ newSlots U, g i)) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ v + t • g := by
    apply eventually_all.mpr
    intro i
    rcases (show 0 ≤ v i from hw i).eq_or_lt with e|e
    · exact Eventually.of_forall fun t => by simp [hz i e.symm,← e]
    · exact ((lim_line (v i) (g i)).eventually (lt_mem_nhds e)).mono fun _ he => le_of_lt he
  filter_upwards [hpos,self_mem_nhdsWithin] with t ht ht'
  let u := v+t • g
  have hM : M u = 1 := by unfold u; rw [Madd,Mscale,hm,hh];ring
  obtain ⟨b,d,x,h0,h1,h2,h3⟩ := Slots.attained H ht hM
  have au : Slots.Assigned H u := by
    intro S hi hy
    apply ass S hi
    intro i h
    refine lt_of_le_of_ne (hw _) ?_
    intro he
    have e : u (.inl i) = 0 := by simp [u,hz _ he.symm,← he]
    exact (hy i h).ne' e
  obtain ⟨o,r⟩ := best.2 (u,b) (Set.mem_iUnion.mpr ⟨H,d,au⟩)
  have lt := lt_of_le_of_ne o (fun he =>
    (not_le_of_gt (bigger hne hp (show 0 < t from ht'))) (r he))
  refine ⟨x,⟨fun i => ⟨h0 i,h1 i⟩,h2⟩,h3.trans_lt ?_⟩
  simp only [objective,marked,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum] at lt
  linarith only [lt]

theorem separation (best : Best δ (v,β)) (ass : Slots.Assigned H v)
    (dom : Domain H (v,β)) (hz : ∀ i, v i = 0 → g i = 0) (hh : M g = 0)
    (hc : compatible H g) (L : Corner H v β → ℝ) (hv : ∀ s, valid H v s.val (L s))
    (ha : ∀ s, (∑ i, g i*adjP H s.val (L s) δ (newSlots U) i) = 0)
    (hg : ∀ s, M (full v s.val g) = 0 ∨
      ∃ a, 0 < a ∧ valid H v s.val (L s-a) ∧ valid H v s.val (L s+a)) :
    g = 0 := by
  by_contra hn
  rcases le_total 0 (∑ i, v i*g i) with hp|hp
  · obtain ⟨s,_,hq⟩ := curvature dom.2.1 (tie best ass dom.1 dom.2.1 hz hh hn hp)
      dom.2.2.2 hz L hv ha hg
    exact (not_lt_of_ge (nonnegative s.val v hc)) hq
  · have hz' : ∀ i, v i = 0 → (-g) i = 0 := by intro i hi; simp [hz i hi]
    have hh' : M (-g) = 0 := by simp [M,sum_neg_distrib,show ∑ i, g i = 0 from hh]
    have hp' : 0 ≤ ∑ i, v i*(-g) i := by simpa [sum_neg_distrib] using neg_nonneg.mpr hp
    have ha' : ∀ s, (∑ i, (-g) i*adjP H s.val (L s) δ (newSlots U) i) = 0 := by
      intro s; simp [sum_neg_distrib,ha]
    have hg' : ∀ s, M (full v s.val (-g)) = 0 ∨
        ∃ a, 0 < a ∧ valid H v s.val (L s-a) ∧ valid H v s.val (L s+a) := by
      intro s
      rcases hg s with he|he
      · left
        have e : full v s.val (-g) = -full v s.val g := by funext i; simp [full,cut];split <;> simp
        rw [e]; unfold M at he ⊢;simp [sum_neg_distrib,he]
      · exact .inr he
    obtain ⟨s,_,hq⟩ := curvature dom.2.1 (tie best ass dom.1 dom.2.1 hz' hh' (neg_ne_zero.mpr hn) hp')
      dom.2.2.2 hz' L hv ha' hg'
    have hc' : compatible H (-g) := by intro i j he; simpa using hc i j he
    exact (not_lt_of_ge (nonnegative s.val v hc')) hq

#print compatible
#print full
#check @separation
#print axioms separation
end
end Insertion
