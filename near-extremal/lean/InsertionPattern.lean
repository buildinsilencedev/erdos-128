import InsertionBase
import InsertionMini

namespace Insertion
open Finset Filter Topology AstraA Checkpoint
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {w h s : V → ℝ} {G : Graph V} {N : Finset V} {β δ : ℝ}

def form (u : V → ℝ) (b : ℝ) (p : Finset V × V) (i : V) :=
  if i = p.2 then b - ∑ j ∈ p.1, u j else if i ∈ p.1 then u i else 0

theorem pattern [Nonempty V] (hs : Exchange.Half w s) (hf : (Exchange.free w s).card ≤ 1) :
    ∃ p, s = form w (1/2) p := by
  obtain ⟨k,hk⟩ : ∃ k, ∀ i ∈ Exchange.free w s, i = k := by
    by_cases hn : (Exchange.free w s).Nonempty
    · obtain ⟨k,hk⟩ := hn
      exact ⟨k,fun _ hi => card_le_one.mp hf _ hi _ hk⟩
    · exact ⟨Classical.arbitrary V, fun i hi => (hn ⟨i,hi⟩).elim⟩
  let F := univ.filter fun i => i ≠ k ∧ s i = w i
  have hh (i : V) (hi : i ≠ k) : s i = if i ∈ F then w i else 0 := by
    by_cases he : s i = w i
    · simp [F,hi,he]
    · have hz : s i = 0 := by
        by_contra hn
        exact hi (hk i (mem_filter.mpr ⟨mem_univ i,lt_of_le_of_ne (hs.1 i).1 (Ne.symm hn),
          lt_of_le_of_ne (hs.1 i).2 he⟩))
      rw [ite_eq_right (by simp [F,he])]; exact hz
  have he : (∑ i, s i) = s k + ∑ j ∈ F, w j := by
    have ht (i : V) : s i = (if i = k then s k else 0) + if i ∈ F then w i else 0 := by
      by_cases hi : i = k
      · subst i; simp [F]
      · simp [hi,hh i hi]
    calc
      _ = ∑ i, ((if i = k then s k else 0) + if i ∈ F then w i else 0) :=
        sum_congr rfl fun i _ => ht i
      _ = _ := by simp [sum_add_distrib]
  refine ⟨(F,k),?_⟩
  funext i
  by_cases hi : i = k
  · subst i; simp [form]; linarith only [he,hs.2]
  · simpa [form,hi] using hh i hi

omit [Fintype V] in
theorem affine (w h : V → ℝ) (p : Finset V × V) (t : ℝ) :
    form (w+t • h) (1/2) p = form w (1/2) p + t • form h 0 p := by
  funext i
  simp only [form,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  split_ifs <;> ring

theorem form_free (w s : V → ℝ) (p : Finset V × V) (e : s = form w (1/2) p) :
    (Exchange.free w s).card ≤ 1 := by
  have ht : Exchange.free w s ⊆ {p.2} := by
    intro i hi
    apply mem_singleton.mpr
    by_contra h
    have hx := (mem_filter.mp hi).2
    rw [e] at hx
    simp [form,h] at hx
    split at hx <;> linarith
  exact (card_le_card ht).trans (by simp)

theorem cost_line (G : Graph V) (s b : V → ℝ) (t : ℝ) :
    Q G (s+t • b) = Q G s + t*E G b s + t^2*Q G b := by
  rw [Qadd,Qscale,Esymm,Escale]

theorem lim_line (a b : ℝ) :
    Tendsto (fun t : ℝ => a+t*b) (𝓝[>] 0) (𝓝 a) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using (hid.mul_const b).const_add a

/-- An affine representative along arbitrarily small positive steps.
    The perturbed half only needs to meet the penalized upper bound. -/
theorem active (hw : 0 ≤ w) (hm : M w = 1) (ho : Optimal G w N β δ)
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    (hh : M h = 0) (hz : ∀ i, w i = 0 → 0 ≤ h i)
    (hi : ∀ i, i ∉ N → w i = 0 → h i = 0) :
    ∃ s b, Exchange.Half w s ∧ (Exchange.free w s).card ≤ 1 ∧ Q G s = β ∧
      M b = 0 ∧ E G b s ≤ δ*(∑ i ∈ N, h i) ∧
      (∀ i, s i = 0 → 0 ≤ b i) ∧ (∀ i, s i = w i → b i ≤ h i) ∧
      (E G b s = δ*(∑ i ∈ N, h i) → Q G b ≤ 0) := by
  have : Nonempty V := by
    obtain ⟨i,_⟩ := AstraA.nonempty (x := w) (by linarith : 0 < M w)
    exact ⟨i⟩
  let d := δ*(∑ i ∈ N, h i)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ w + t • h := by
    apply eventually_all.mpr
    intro i
    rcases (show 0 ≤ w i from hw i).eq_or_lt with e|e
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (hw i) (mul_nonneg (le_of_lt ht) (hz i e.symm))
    · exact ((lim_line (w i) (h i)).eventually (lt_mem_nhds e)).mono fun _ he => (le_of_lt he)
  have hpat : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : Finset V × V,
      let u := form w (1/2) p + t • form h 0 p
      Exchange.Half (w+t • h) u ∧ Q G u ≤ β+t*d := by
    filter_upwards [hp] with t ht
    obtain ⟨x,hx,hxw,hxm,hq⟩ := ho (w+t • h) ht (by rw [Madd,Mscale,hm,hh];ring)
      (by intro i h' h''; simp [h'',hi i h' h''])
    obtain ⟨s,hs,hf,hc⟩ := Exchange.cheaper (ms G) (md G) (mn G)
      (s := x) (w := w+t • h) ⟨fun i => ⟨hx i,hxw i⟩,hxm⟩
    rw [eqCost,eqCost] at hc
    obtain ⟨p,e⟩ := pattern hs hf
    refine ⟨p,?_⟩
    rw [affine] at e
    rw [← e]
    refine ⟨hs,hc.trans ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,← mul_sum] at hq
    unfold d
    linarith only [hq]
  obtain ⟨p,fp⟩ := frequently_exists.mp hpat.frequently
  let s := form w (1/2) p
  let b := form h 0 p
  have ff : ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Exchange.Half (w+t • h) (s+t • b) ∧
      Q G s + t*E G b s + t^2*Q G b ≤ β+t*d := by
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
    simpa using le_of_tendsto_of_tendsto_of_frequently l (lim_line β d) (ff.mono fun _ e => e.2.2)
  have he : E G b s ≤ d := by
    apply le_of_tendsto_of_frequently (lim_line (E G b s) (Q G b))
    exact ff.mono fun u e => le_of_mul_le_mul_left (by nlinarith only [e.2.2,hc]) e.1
  refine ⟨s,b,⟨hbox,hs⟩,form_free w s p rfl,hc,hb,he,?_,?_,?_⟩
  · intro i e
    have h1 : 0 ≤ s i+t*b i := (hts.1 i).1
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  · intro i e
    have h1 : s i+t*b i ≤ w i+t*h i := (hts.1 i).2
    exact le_of_mul_le_mul_left (by linarith) ht
  · intro e
    change E G b s = d at e
    rw [e,hc] at htq
    exact nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos ht)

#print axioms active
end
end Insertion
