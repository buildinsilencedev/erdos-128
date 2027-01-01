import Mathlib.Topology.Order.Lattice
import Fields
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def score (ω : I → ℝ) (X : S → I → ℝ) (η : ℝ) (k : I → ℝ) (s : S) :=
  ∑ i, ω i*k i*(X s i-η)
def joint (p : S → ℝ) (X : S → I → ℝ) (i : I) := av p (fun s => X s i)
def positive (ω : I → ℝ) (X : S → I → ℝ) (η : ℝ) (p : S → ℝ) :=
  ∑ i, ω i*max (joint p X i-η) 0

theorem average (hp : Prob p) (ω : I → ℝ) (X : S → I → ℝ) (η : ℝ) (k : I → ℝ) :
    av p (score ω X η k) = ∑ i, ω i*k i*(joint p X i-η) := by
  unfold score
  rw [swap]
  simp only [avMul,avSub,ac hp,joint]

theorem game [Nonempty S] (ω : I → ℝ) (hn : ∀ i, 0 ≤ ω i) (X : S → I → ℝ) (η : ℝ) :
    ∃ (k : I → ℝ) (p : S → ℝ) (v : ℝ), (∀ i, 0 ≤ k i ∧ k i ≤ 1) ∧ Prob p ∧
      (∀ s, v ≤ score ω X η k s) ∧ (∃ s, score ω X η k s = v) ∧
      positive ω X η p = v ∧
      (∀ u : I → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∃ s, score ω X η u s ≤ v) ∧
      (∀ q, Prob q → v ≤ positive ω X η q) := by
  let val (k : I → ℝ) := univ.inf' univ_nonempty (score ω X η k)
  have cont : Continuous val := by
    unfold val
    apply Continuous.finset_inf'_apply (f:=fun s k => score ω X η k s)
    intro s _
    unfold score
    fun_prop
  obtain ⟨k,hk,m⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:I → ℝ) ≤ fun _ => 1 from fun _ => zero_le_one)) cont.continuousOn
  have upper (u : I → ℝ) (h : ∀ i, 0 ≤ u i ∧ u i ≤ 1) : ∃ s, score ω X η u s ≤ val k := by
    obtain ⟨s,_,hs⟩ := exists_min_image univ (score ω X η u) univ_nonempty
    exact ⟨s,(le_inf' _ _ (fun j hj => hs j hj)).trans (m (show u ∈ Set.Icc 0 (fun _ => 1)
      from ⟨fun i => (h i).1,fun i => (h i).2⟩))⟩
  have low (s : S) : val k ≤ score ω X η k s := inf'_le _ (mem_univ _)
  have lb (q : S → ℝ) (hq : Prob q) : val k ≤ positive ω X η q := by
    have a := avg_le hq low
    rw [ac hq,average hq] at a
    apply a.trans
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hn i)
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (show 0 ≤ k i from hk.1 i)).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hk.2 i))
  let A (s : S) (d : I → Prop) := score ω X η (fun i => if d i then 1 else 0) s-val k
  have resp (q : (I → Prop) → ℝ) (hq : Prob q) : ∃ s, av q (A s) ≤ 0 := by
    let u (i : I) := av q (fun d => if d i then 1 else 0)
    have box (i : I) : 0 ≤ u i ∧ u i ≤ 1 := by
      constructor
      · exact sum_nonneg fun d _ => mul_nonneg (hq.1 d) (by dsimp; split <;> norm_num)
      exact (avg_le hq (f:=fun d => if d i then (1:ℝ) else 0) (g:=fun _ => 1)
        (fun d => by split <;> norm_num)).trans_eq (ac hq _)
    obtain ⟨s,hs⟩ := upper u box
    refine ⟨s,?_⟩
    unfold A score
    rw [avSub,ac hq,swap]
    apply sub_nonpos.mpr
    apply le_trans _ hs
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    unfold av u
    simp only [av,mul_sum,sum_mul]
    exact sum_congr rfl fun d _ => by ring
  obtain ⟨q,hq,c⟩ := minimix A resp
  have box (i : I) : 0 ≤ k i ∧ k i ≤ 1 := ⟨hk.1 i,hk.2 i⟩
  obtain ⟨s,hs⟩ := upper k box
  refine ⟨k,q,val k,box,hq,low,⟨s,le_antisymm hs (low s)⟩,le_antisymm ?_ (lb q hq),upper,lb⟩
  have z := c (fun i => 0 ≤ joint q X i-η)
  unfold A at z
  rw [avSub,ac hq,average hq] at z
  apply le_trans _ (sub_nonpos.mp z)
  apply sum_le_sum
  intro i _
  by_cases e : 0 ≤ joint q X i-η
  · simp [e]
  simp [e,max_eq_right (le_of_not_ge e)]

end Joint
