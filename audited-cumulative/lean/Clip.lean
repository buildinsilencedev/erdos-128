import Schedule
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}
variable {K : ℕ} {S : Type} [Fintype S] {x : S → V → ℝ} {e : ℝ}

def keep (h a : V → ℝ) (i : V) := if h i ≤ 1 then a i else 0
def cap (h : V → ℝ) (i : V) := min (h i) 1

theorem trim {h : V → ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) {q : ℝ}
    (hq : 0 ≤ q) (le : q ≤ M (keep h a)) :
    ∃ u, 0 ≤ u ∧ u ≤ a ∧ M u = q ∧
      Exchange.dot u h + (M a - M (keep h a)) ≤ Exchange.dot a (cap h) := by
  let v := keep h a
  have vn : 0 ≤ v := by intro i; simp only [v,keep]; split; exact ha i; exact le_rfl
  have ve : v ≤ a := by intro i; simp only [v,keep]; split; exact le_rfl; exact ha i
  let t := q / M v
  have hn : 0 ≤ t := div_nonneg hq (hq.trans le)
  have ub : t ≤ 1 := by
    by_cases e : M v = 0
    · simp [t,e]
    exact (div_le_iff₀ (lt_of_le_of_ne (hq.trans le) (Ne.symm e))).mpr (by simpa using le)
  have uv : t • v ≤ v := fun i => mul_le_of_le_one_left (vn i) ub
  refine ⟨t • v,fun i => mul_nonneg hn (vn i),uv.trans ve,?_,?_⟩
  · rw [Mscale]
    by_cases e : M v = 0
    · rw [e,mul_zero]
      exact le_antisymm hq (le.trans e.le)
    exact div_mul_cancel₀ _ e
  · simp only [Exchange.dot,M,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have z := mul_le_mul_of_nonneg_right (show (t • v) i ≤ v i from uv i) (hh i)
    by_cases e : h i ≤ 1
    · simpa [v,keep,e,cap,min_eq_left e] using z
    · simp only [v,keep,e,ite_false,zero_mul] at z
      simp only [keep,e,ite_false,cap,min_eq_right (le_of_not_ge e)]
      linarith

theorem lost {u : V → ℝ} (G : Graph V) (hu : u ≤ a) (hb : 0 ≤ b) (hm : M b ≤ 1/2) :
    Exchange.B (matrix G) a b - Exchange.B (matrix G) u b ≤ (M a-M u)/2 := by
  simp only [Exchange.B,Exchange.dot,M,← sum_sub_distrib,← sub_mul,sum_div]
  apply sum_le_sum
  intro i _
  have d : Exchange.deg (matrix G) b i ≤ 1/2 := by
    apply le_trans _ hm
    apply sum_le_sum
    intro j _
    simp only [matrix,ite_mul,one_mul,zero_mul]
    split
    · exact le_rfl
    exact hb j
  linarith only [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (hu i))]

theorem clipped (hs : Exchange.Half w s) {h : V → ℝ} (hh : 0 ≤ h)
    (cov : ∀ u v, Exchange.Legal (matrix G) s (w-s) u v →
      Exchange.B (matrix G) u v ≤ Exchange.dot (u+v) h)
    (leg : Exchange.Legal (matrix G) s (w-s) a b) :
    Exchange.B (matrix G) a b ≤ Exchange.dot (a+b) (cap h) := by
  have ha : 0 ≤ a := fun i => (leg.left i).1
  have hb : 0 ≤ b := fun i => (leg.right i).1
  have kn (d : V → ℝ) (hd : 0 ≤ d) : 0 ≤ M (keep h d) := by
    apply sum_nonneg
    intro i _
    unfold keep
    split
    · exact hd i
    exact le_rfl
  have hq := le_min (kn a ha) (kn b hb)
  obtain ⟨u,un,ua,um,uc⟩ := trim ha hh hq (min_le_left _ _)
  obtain ⟨v,vn,vb,vm,vc⟩ := trim hb hh hq (min_le_right _ _)
  have uv : Exchange.Legal (matrix G) s (w-s) u v := by
    refine ⟨fun i => ⟨un i,(ua i).trans (leg.left i).2⟩,
      fun i => ⟨vn i,(vb i).trans (leg.right i).2⟩,um.trans vm.symm,?_,?_⟩
    · exact fun i j hi hj => leg.ia i j
        (ne_of_gt ((lt_of_le_of_ne (un i) (Ne.symm hi)).trans_le (ua i)))
        (ne_of_gt ((lt_of_le_of_ne (un j) (Ne.symm hj)).trans_le (ua j)))
    · exact fun i j hi hj => leg.ib i j
        (ne_of_gt ((lt_of_le_of_ne (vn i) (Ne.symm hi)).trans_le (vb i)))
        (ne_of_gt ((lt_of_le_of_ne (vn j) (Ne.symm hj)).trans_le (vb j)))
  have ma : M a ≤ 1/2 := (sum_le_sum (s:=univ) (fun i _ => (leg.left i).2)).trans hs.2.le
  have eq : M a = M b := leg.eq
  have mb : M b ≤ 1/2 := eq ▸ ma
  have mu : M u ≤ 1/2 := (sum_le_sum (s:=univ) (fun i _ => ua i)).trans ma
  have f := lost G ua hb mb
  have g := lost G vb un mu
  rw [Exchange.symm (ms G) b u,Exchange.symm (ms G) v u] at g
  have billAdd (m n l : V → ℝ) : Exchange.dot (m+n) l = Exchange.dot m l + Exchange.dot n l := by
    simp [Exchange.dot,add_mul,sum_add_distrib]
  have c := cov _ _ uv
  rw [billAdd] at c
  rw [billAdd]
  have la : 0 ≤ M a - M (keep h a) := by
    apply sub_nonneg.mpr
    apply sum_le_sum
    intro i _
    unfold keep
    split
    · exact le_rfl
    exact ha i
  have lb : 0 ≤ M b - M (keep h b) := by
    apply sub_nonneg.mpr
    apply sum_le_sum
    intro i _
    unfold keep
    split
    · exact le_rfl
    exact hb i
  rcases le_total (M (keep h a)) (M (keep h b)) with e|e
  · rw [min_eq_left e] at um vm
    linarith
  · rw [min_eq_right e] at um vm
    linarith

theorem capLevels (δ : ℝ) (hd : 0 ≤ δ) {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∃ m : Fin n → ℝ, (∀ i, 0 ≤ m i) ∧ ∀ r, level δ m r = min (level δ l r) 1 := by
  induction n with
  | zero => exact ⟨l,hl,by simp [level]⟩
  | succ n ih =>
    let f (i : Fin n) := l i.castSucc
    obtain ⟨m,hm,eq⟩ := ih f (fun i => hl _)
    let b := ∑ i, f i
    let a := l (Fin.last n)
    let d := min (b+a) 1 - min b 1
    have dp : 0 ≤ d := sub_nonneg.mpr (min_le_min_right 1 (le_add_of_nonneg_right (hl _)))
    let v : Fin (n+1) → ℝ := Fin.lastCases d m
    refine ⟨v,fun i => Fin.lastCases (by simpa [v] using dp)
      (fun j => by simpa [v] using hm j) i,?_⟩
    intro r
    unfold level
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [v,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_last,Fin.val_castSucc]
    change level δ m r + (if (n:ℝ)*δ ≤ r then d else 0) =
      min (level δ f r + (if (n:ℝ)*δ ≤ r then a else 0)) 1
    rw [eq]
    split
    · next e =>
      have z : level δ f r = b := by
        apply sum_congr rfl
        intro i _
        exact ite_eq_left ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hd).trans e)
      rw [z]
      unfold d
      ring
    · simp

theorem boundedAlternative [Nonempty S] (hw : Prob w) (hx : ∀ t, Corner G w (x t)) :
    ¬ Pool G w L x K e ↔ ∃ l : Fin (K+1) → ℝ, (∀ j, 0 ≤ l j) ∧
      (∀ r, level (mesh K) l r ≤ 1) ∧ Monotone (level (mesh K) l) ∧
      Covers G w L x (level (mesh K) l) ∧ Strict G w L x e (level (mesh K) l) := by
  refine ⟨fun no => ?_,fun ⟨_,hl,_,_,c,d⟩ p => weak p hl c d⟩
  obtain ⟨l,hl,c,d⟩ := (alternative hw).mp no
  obtain ⟨m,hm,z⟩ := capLevels (mesh K) (by unfold mesh; positivity) l hl
  refine ⟨m,hm,fun r => by rw [z]; exact min_le_right _ _,increasing hm _,?_,?_⟩
  · intro t a b leg
    let u := level (mesh K) l ∘ rad G L (x t)
    have un : 0 ≤ u := by
      intro i
      simp only [u,Function.comp_apply,level]
      apply sum_nonneg
      intro j _
      split
      · exact hl _
      exact le_rfl
    rw [show level (mesh K) m ∘ rad G L (x t) = cap u from funext fun _ => z _]
    exact clipped (hx t).1 un (c t) leg
  · intro t
    apply lt_of_le_of_lt _ (d t)
    apply sum_le_sum
    intro i _
    simp only [Function.comp_apply,z]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw.1 i)

end Hist
