import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

variable {C : Type} [Fintype C] {z : C → ℝ} {A B O : C → V → ℝ} {R : S → V → Prop}

theorem two {q : J → ℝ} {T : J → V → Prop} (hp : Prob p) (hq : Prob q)
    (cover : ∀ i j, G.adj i j → θ ≤ joint p (both R) (i,j))
    (inc : ∀ i, φ ≤ av q (fun j => if T j i then 1 else 0))
    (pn : 0 ≤ φ) (hz : 0 ≤ z) (f : Family G w O A B) :
    ∃ s j U V', 0 < p s ∧ 0 < q j ∧ Family G w O U V' ∧
      (∀ c, Sub (A c) (B c) (U c) (V' c) (fun i => R s i ∨ T j i)) ∧
      φ*(θ*total G z A B) ≤ total G z U V' := by
  have an (c) : 0 ≤ A c := fun i => ((f c).2.left i).1
  have bn (c) : 0 ≤ B c := fun i => ((f c).2.right i).1
  obtain ⟨s,hs,b⟩ := first hp cover hz an bn
  choose d hd using fun c => tags G (an c) (bn c) (show M (A c) = M (B c) from (f c).2.eq) (R s)
  choose U V' ok using fun j c => (hd c).2.2 (T j)
  obtain ⟨j,hj,e⟩ := pick hq (fun j => total G z (U j) (V' j))
  refine ⟨s,j,U j,V' j,hs,hj,fun c => ⟨(f c).1,legal (f c).2 (ok j c).1⟩,
    fun c => (ok j c).1,(mul_le_mul_of_nonneg_left b pn).trans (le_trans ?_ e)⟩
  unfold total
  rw [swap,mul_sum]
  apply sum_le_sum
  intro c _
  rw [avMul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hz c)
  have dn : 0 ≤ d c := (hd c).1.elim (fun h => h.symm ▸ an c) (fun h => h.symm ▸ bn c)
  have eq : M (d c) = M (A c) := by
    rcases (hd c).1 with h|h
    · rw [h]
    rw [h]; exact (f c).2.eq.symm
  have u : φ*M (A c) ≤ av q (fun j => M (cut (T j) (d c))) := by
    rw [←eq]
    unfold M
    rw [swap,mul_sum]
    apply sum_le_sum
    intro i _
    have h (j) : cut (T j) (d c) i = d c i*(if T j i then 1 else 0) := by simp [cut, mul_ite]
    simp only [h,avMul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inc i) (dn i)
  have yn : 0 ≤ Y G (A c) (B c) (R s) := (massBound G (cut0 _ (an c)) (cut0 _ (bn c))).1
  rcases (M0 (an c)).eq_or_lt with h|h
  · have l := (hd c).2.1
    rw [← h,mul_zero] at l
    rw [le_antisymm l yn,mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hq.1 i)
      (massBound G (ok i c).1.1 (ok i c).1.2.2.1).1
  apply (mul_le_mul_iff_left₀ h).mp
  have l := avg_le hq (fun j => (ok j c).2)
  simp only [mul_comm (E G (U _ c) (V' _ c)) (M (A c)),avMul] at l
  linarith only [l,mul_le_mul_of_nonneg_left u yn]

end Joint
