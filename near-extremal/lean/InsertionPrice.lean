import InsertionPattern

namespace Insertion
open Finset AstraA Checkpoint
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {w h s b : V → ℝ} {G : Graph V} {N : Finset V} {β δ l : ℝ}

def Corner (G : Graph V) (w : V → ℝ) (β : ℝ) :=
  {s : V → ℝ // Exchange.Half w s ∧ (Exchange.free w s).card ≤ 1 ∧ Q G s = β}

instance instCornerFinite : Finite (Corner G w β) := by
  let _ := Exchange.finite_vertices w (1/2)
  exact Finite.of_injective (β := Exchange.vertices w (1/2)) (fun s : Corner G w β =>
    (⟨s.val,s.property.1.1,s.property.1.2,s.property.2.1⟩ : Exchange.vertices w (1/2)))
    (by intro a b he; exact Subtype.ext (congrArg (fun v : Exchange.vertices w (1/2) => v.val) he))

noncomputable instance instCornerFintype : Fintype (Corner G w β) := Fintype.ofFinite _

def valid (G : Graph V) (w s : V → ℝ) (l : ℝ) :=
  (∀ i, 0 < s i → D G s i ≤ l) ∧ (∀ i, s i < w i → l ≤ D G s i)

def price (G : Graph V) (s : V → ℝ) (l : ℝ) (i : V) := max (l-D G s i) 0
def adjP (G : Graph V) (s : V → ℝ) (l δ : ℝ) (N : Finset V) (i : V) :=
  price G s l i + if i ∈ N then δ else 0

theorem lower_linear (hs : Exchange.Half w s) (hv : valid G w s l)
    (hb : M b = 0) (h0 : ∀ i, s i = 0 → 0 ≤ b i) (h1 : ∀ i, s i = w i → b i ≤ h i) :
    0 ≤ E G b s + ∑ i, h i*price G s l i := by
  have hl : (∑ i, b i*l) ≤ E G b s + ∑ i, h i*price G s l i := by
    unfold E
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold price
    rcases le_total l (D G s i) with he|he
    · rw [max_eq_right (sub_nonpos.mpr he)]
      rcases (hs.1 i).1.eq_or_lt with hp|hp
      · nlinarith only [mul_le_mul_of_nonneg_left he (h0 i hp.symm)]
      · rw [le_antisymm he (hv.1 i hp)]; ring_nf; exact le_rfl
    · rw [max_eq_left (sub_nonneg.mpr he)]
      rcases (hs.1 i).2.eq_or_lt with hp|hp
      · nlinarith only [mul_le_mul_of_nonneg_right (h1 i hp) (sub_nonneg.mpr he)]
      · rw [le_antisymm he (hv.2 i hp)]; ring_nf; exact le_rfl
  unfold M at hb
  rwa [← sum_mul,hb,zero_mul] at hl

theorem weighted_price (hs : Exchange.Half w s) (hv : valid G w s l) :
    ∑ i, w i*price G s l i = l/2-2*Q G s := by
  have h : (∑ i, w i*price G s l i) = (∑ i, s i)*l-E G s s := by
    unfold E
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold price
    rcases (hs.1 i).2.eq_or_lt with he|he
    · rw [← he]
      rcases (hs.1 i).1.eq_or_lt with e|e
      · rw [← e];ring
      · rw [max_eq_left (sub_nonneg.mpr (hv.1 i e))];ring
    · rw [max_eq_right (sub_nonpos.mpr (hv.2 i he))]
      rcases (hs.1 i).1.eq_or_lt with e|e
      · rw [← e];ring
      · rw [le_antisymm (hv.1 i e) (hv.2 i he)];ring
  rw [h,hs.2]
  unfold Q
  ring

theorem adjust (s h : V → ℝ) :
    (∑ i, h i*adjP G s l δ N i) = (∑ i, h i*price G s l i) + δ*(∑ i ∈ N, h i) := by
  simp [adjP,mul_add,mul_ite,sum_add_distrib,← sum_mul,mul_comm δ]

theorem directional (hw : 0 ≤ w) (hm : M w = 1) (ho : Optimal G w N β δ)
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    (L : Corner G w β → ℝ) (hv : ∀ s, valid G w s.val (L s))
    (hh : M h = 0) (hz : ∀ i, w i = 0 → 0 ≤ h i)
    (hi : ∀ i, i ∉ N → w i = 0 → h i = 0) :
    ∃ s : Corner G w β, 0 ≤ ∑ i, h i*adjP G s.val (L s) δ N i := by
  obtain ⟨s,b,hs,fr,q,hb,hc,h0,h1,_⟩ := active hw hm ho hl hh hz hi
  let a : Corner G w β := ⟨s,hs,fr,q⟩
  refine ⟨a,?_⟩
  rw [adjust]
  exact le_trans (lower_linear hs (hv a) hb h0 h1)
    (by rw [add_comm];exact add_le_add_right hc _)

/-- Common adjusted law from the derivative against any nonnegative mixture
    of moves from the current weight to one allowed label. -/
theorem common (hw : 0 ≤ w) (hm : M w = 1) (ho : Optimal G w N β δ)
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    (L : Corner G w β → ℝ) (hv : ∀ s, valid G w s.val (L s)) :
    ∃ p : Corner G w β → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      ∀ i, 0 < w i ∨ i ∈ N →
        (∑ s, p s*(L s/2-2*β))+δ*(∑ j ∈ N, w j) ≤
          ∑ s, p s*adjP G s.val (L s) δ N i := by
  let K := {i : V // 0 < w i ∨ i ∈ N}
  let q (s : Corner G w β) := adjP G s.val (L s) δ N
  let A (s : Corner G w β) (k : K) := (∑ i, w i*q s i)-q s k.val
  have dir (z : K → ℝ) (hz : ∀ k, 0 ≤ z k) : ∃ s, (∑ k, z k*A s k) ≤ 0 := by
    let h i := ∑ k : K, z k*((if i = k.val then (1:ℝ) else 0)-w i)
    have hh : M h = 0 := by
      unfold M h
      rw [sum_comm]
      apply sum_eq_zero
      intro k _
      unfold M at hm
      simp [← mul_sum,sum_sub_distrib,hm]
    have h0 (i : V) (hi : w i = 0) : 0 ≤ h i := by
      apply sum_nonneg
      intro k _
      rw [hi,sub_zero]
      apply mul_nonneg (hz k)
      split <;> norm_num
    have h1 (i : V) (hi : i ∉ N) (he : w i = 0) : h i = 0 := by
      apply sum_eq_zero
      intro k _
      have hn : i ≠ k.val := by
        rintro rfl
        rcases k.property with a|a
        · linarith
        · contradiction
      simp [hn,he]
    obtain ⟨s,hs⟩ := directional hw hm ho hl L hv hh h0 h1
    refine ⟨s,?_⟩
    have he : (∑ i, h i*q s i) = -(∑ k, z k*A s k) := by
      unfold h A
      simp only [sum_mul]
      rw [sum_comm,← sum_neg_distrib]
      apply sum_congr rfl
      intro k _
      simp [mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,ite_mul]
      ring
    exact neg_nonneg.mp (he ▸ hs : 0 ≤ -(∑ k, z k*A s k))
  obtain ⟨a,_⟩ := dir (fun _ => 0) (fun _ => le_rfl)
  have : Nonempty (Corner G w β) := ⟨a⟩
  obtain ⟨p,hp,hp1,h⟩ := minimax A dir
  refine ⟨p,hp,hp1,fun i hi => ?_⟩
  have hs (s : Corner G w β) : A s ⟨i,hi⟩ =
      (L s/2-2*β)+δ*(∑ j ∈ N, w j)-adjP G s.val (L s) δ N i := by
    unfold A q
    rw [adjust,weighted_price s.property.1 (hv s),s.property.2.2]
  have ht := h ⟨i,hi⟩
  simp only [hs,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hp1,one_mul] at ht
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hp1,one_mul]
  exact sub_nonpos.mp ht

#print axioms common
end
end Insertion
