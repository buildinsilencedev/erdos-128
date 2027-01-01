import InsertionPrice
import CompactSlots
namespace Insertion
open Finset AstraA
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {w x : V → ℝ} {G : Graph V} {N : Finset V} {β δ : ℝ}

/-- The normalized deletion comparison, including fractional deletions. -/
theorem subweight (ho : Optimal G w N β δ) (hd : 0 ≤ δ)
    (hx : 0 ≤ x) (hu : x ≤ w) (hr : 0 < M x) (hr' : M x ≤ 1) :
    Has G x (M x/2) ((M x)^2*(β+δ*(1-M x))) := by
  let u := (M x)⁻¹ • x
  have hu0 : 0 ≤ u := fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hx i)
  have hm : M u = 1 := by unfold u;rw [Mscale,inv_mul_cancel₀ hr.ne']
  have he : M x • u = x := by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hl : (∑ i ∈ N, (u i-w i)) ≤ 1-M x := by
    calc
      _ ≤ ∑ i ∈ N, (1-M x)*u i := by
        apply sum_le_sum
        intro i _
        have h : M x*u i ≤ w i := by change (M x • u) i ≤ w i; rw [he]; exact hu i
        linarith
      _ ≤ ∑ i, (1-M x)*u i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => mul_nonneg (sub_nonneg.mpr hr') (hu0 i)
      _ = _ := by unfold M at hm;rw [← mul_sum,hm,mul_one]
  obtain ⟨s,h0,h1,h2,h3⟩ := ho u hu0 hm (by
    intro i _ e
    have hh : x i = 0 := le_antisymm ((hu i).trans e.le) (hx i)
    simp [u,hh])
  refine ⟨M x • s,fun i => mul_nonneg hr.le (h0 i),?_,?_,?_⟩
  · exact le_trans (show M x • s ≤ M x • u from
      fun i => mul_le_mul_of_nonneg_left (h1 i) hr.le) he.le
  · rw [Mscale,h2];ring
  · rw [Qscale]
    exact mul_le_mul_of_nonneg_left (h3.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hl hd) _)) (sq_nonneg _)

theorem strict_subweight (ho : Optimal G w N β δ) (hd : 0 ≤ δ) (hg : 1/50+δ < β)
    (hx : 0 ≤ x) (hu : x ≤ w) (hr : 0 < M x) (hr' : M x < 1) :
    ∃ s, 0 ≤ s ∧ s ≤ x ∧ M s = M x/2 ∧ Q G s < M x^2/50+(β-1/50)*M x := by
  obtain ⟨s,h0,h1,h2,h3⟩ := subweight ho hd hx hu hr hr'.le
  refine ⟨s,h0,h1,h2,h3.trans_lt ?_⟩
  have h := mul_pos (mul_pos hr (sub_pos.mpr hr'))
    (show 0 < β-1/50-δ*M x by nlinarith only [hg,mul_le_mul_of_nonneg_left hr'.le hd])
  nlinarith only [h]

def Indep (G : Graph V) (I : Finset V) := ∀ i ∈ I, ∀ j ∈ I, ¬ G.adj i j
def Assigned (G : Graph V) (w : V → ℝ) (N : Finset V) :=
  ∀ I : Finset V, Indep G I → (∀ i ∈ I, 0 < w i) →
    ∃ j ∈ N, ∀ i ∈ I, i ∉ N → G.adj j i

def avg (p : Corner G w β → ℝ) (i : V) := ∑ s, p s*s.val i
def κ (p L : Corner G w β → ℝ) := ∑ s, p s*(L s/2-2*β)

theorem identity (hw : 0 ≤ w) (hm : M w = 1) (L p : Corner G w β → ℝ)
    (hv : ∀ s, valid G w s.val (L s))
    (h1 : (∑ s, p s) = 1)
    (ha : ∀ i, 0 < w i ∨ i ∈ N → κ p L+δ*(∑ j ∈ N, w j) ≤
      ∑ s, p s*adjP G s.val (L s) δ N i) :
    ∀ i, 0 < w i → ∑ s, p s*price G s.val (L s) i =
      κ p L+δ*((∑ j ∈ N, w j)-(if i ∈ N then 1 else 0)) := by
  let c := κ p L+δ*(∑ j ∈ N, w j)
  let q (s : Corner G w β) := adjP G s.val (L s) δ N
  let f i := w i*((∑ s, p s*q s i)-c)
  have hf : ∑ i, f i = 0 := by
    unfold f
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_sum]
    have eq : ∀ s : Corner G w β, ∑ i, w i*q s i =
        L s/2-2*β+δ*(∑ j ∈ N, w j) := by
      intro s
      unfold q
      rw [adjust,weighted_price s.property.1 (hv s),s.property.2.2]
    have ht (i : V) (s : Corner G w β) : w i*(p s*q s i) = p s*(w i*q s i) := by ring
    simp only [ht]
    rw [sum_comm]
    simp only [← mul_sum,eq,mul_add,sum_add_distrib,← sum_mul,h1,one_mul]
    unfold M at hm
    simp [c,κ,hm]
  have h0 (i : V) : 0 ≤ f i := by
    rcases (show 0 ≤ w i from hw i).eq_or_lt with e|e
    · simp [f,← e]
    exact mul_nonneg e.le (sub_nonneg.mpr (ha i (.inl e)))
  intro i hi
  have h2 := (single_le_sum (f := f) (fun j _ => h0 j) (mem_univ i)).trans hf.le
  have h3 := nonpos_of_mul_nonpos_right h2 hi
  have e := le_antisymm (sub_nonpos.mp h3) (ha i (.inl hi))
  unfold q adjP c at e
  rw [show (∑ s, p s * (price G s.val (L s) i + if i ∈ N then δ else 0)) =
      (∑ s, p s*price G s.val (L s) i) + (if i ∈ N then δ else 0) by
        simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul]] at e
  split_ifs at e ⊢ <;> linarith

theorem slot_assignment {U : Type*} [Fintype U] {H : Graph (Slots.Host U)}
    {u : Slots.Host U → ℝ} (h : Slots.Assigned H u) : Assigned H u (Slots.newSlots U) := by
  intro I hi hp
  let S := univ.filter fun i : U => Sum.inl i ∈ I
  have hs : Slots.independent H S :=
    fun _ a _ b => hi _ (mem_filter.mp a).2 _ (mem_filter.mp b).2
  have hh := h S hs (fun _ a => hp _ (mem_filter.mp a).2)
  refine ⟨.inr S,mem_image.mpr ⟨S,mem_univ _,rfl⟩,?_⟩
  rintro (i|j) he hn
  · exact hh i (mem_filter.mpr ⟨mem_univ _,he⟩)
  · exact (hn (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim

theorem insertion (hw : 0 ≤ w) (hm : M w = 1) (ho : Optimal G w N β δ)
    (hl : ∀ s, Exchange.Half w s → β ≤ Q G s)
    (has : Assigned G w N)
    (L : Corner G w β → ℝ) (hv : ∀ s, valid G w s.val (L s)) :
    ∃ p : Corner G w β → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      (∀ i, 0 < w i → ∑ s, p s*price G s.val (L s) i =
        κ p L+δ*((∑ j ∈ N, w j)-(if i ∈ N then 1 else 0))) ∧
      (∀ i ∈ N, κ p L-δ*(1-(∑ j ∈ N, w j)) ≤ ∑ s, p s*price G s.val (L s) i) ∧
      ∀ I : Finset V, Indep G I → (∀ i ∈ I, 0 < w i) →
        κ p L-δ*(1-(∑ j ∈ N, w j))-(∑ i ∈ I ∩ N, avg p i) ≤
          ∑ s, p s*max (L s-(∑ i ∈ I, s.val i)) 0 := by
  obtain ⟨p,hp,h1,ha⟩ := common hw hm ho hl L hv
  have hn (i : V) (hi : i ∈ N) : κ p L-δ*(1-(∑ j ∈ N, w j)) ≤
      ∑ s, p s*price G s.val (L s) i := by
    have h := ha i (.inr hi)
    change κ p L+δ*(∑ j ∈ N, w j) ≤ _ at h
    simp only [adjP,hi,ite_true,mul_add,sum_add_distrib,← sum_mul,h1,one_mul] at h
    unfold κ at h ⊢
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul] at h ⊢
    linarith
  refine ⟨p,hp,h1,identity hw hm L p hv h1 ha,hn,?_⟩
  intro I hi hiw
  obtain ⟨j,hj,hji⟩ := has I hi hiw
  have hb (s : Corner G w β) : price G s.val (L s) j ≤
      max (L s-(∑ i ∈ I, s.val i)) 0 + (∑ i ∈ I ∩ N, s.val i) := by
    have h0 (i : V) : 0 ≤ s.val i := (s.property.1.1 i).1
    have ht : (∑ i ∈ I \ N, s.val i) ≤ D G s.val j := by
      calc
        _ = ∑ i ∈ I \ N, cut (G.adj j) s.val i := by
          apply sum_congr rfl
          intro i h
          simp [cut,hji i (mem_sdiff.mp h).1 (mem_sdiff.mp h).2]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => cut0 (G.adj j) (show 0 ≤ s.val from h0) i)
    have hx : 0 ≤ ∑ i ∈ I ∩ N, s.val i := sum_nonneg fun i _ => h0 i
    apply max_le
    · linarith only [sum_inter_add_sum_sdiff I N s.val,ht,le_max_left (L s-(∑ i ∈ I, s.val i)) 0]
    · exact add_nonneg (le_max_right _ _) hx
  apply sub_le_iff_le_add.mpr
  apply (hn j hj).trans
  unfold avg
  rw [sum_comm (s := I ∩ N),← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (hb s) (hp s)

#print Optimal
#print Corner
#print Assigned
#print valid
#print price
#print κ
#print avg
#check @strict_subweight
#check @insertion
#print axioms strict_subweight
#print axioms insertion
end
end Insertion
