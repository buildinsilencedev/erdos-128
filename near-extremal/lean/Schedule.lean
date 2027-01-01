import Grid
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}
variable {K : ℕ} {S : Type} [Fintype S] {x : S → V → ℝ} {e : ℝ}

theorem posMass {t : V → ℝ} (leg : Exchange.Legal (matrix G) s t a b)
    (hg : 0 < Exchange.B (matrix G) a b) : 0 < ∑ i, (a+b) i := by
  by_contra! h
  have z (i : V) : a i = 0 := by
    have u := (single_le_sum (f:=a+b) (fun j _ =>
      add_nonneg (leg.left j).1 (leg.right j).1) (mem_univ i)).trans h
    rw [Pi.add_apply] at u
    linarith [(leg.left i).1,(leg.right i).1]
  simp [Exchange.B,Exchange.dot,z] at hg

theorem alternative [Nonempty S] (hw : Prob w) :
    ¬ Pool G w L x K e ↔ ∃ l : Fin (K+1) → ℝ, (∀ j, 0 ≤ l j) ∧
      Covers G w L x (level (mesh K) l) ∧ Strict G w L x e (level (mesh K) l) := by
  refine ⟨fun fail => ?_,fun ⟨_,hl,c,d⟩ p => weak p hl c d⟩
  let A := matrix G
  let F (t : S) := Exchange.Column A (x t) (w-x t)
  let _ : ∀ t, Fintype (F t) := fun t => @Fintype.ofFinite _ (Exchange.finite_columns _ _ _)
  let C := {u : Σ t, F t // 0 < Exchange.B A u.2.val.1 u.2.val.2}
  let _ : Fintype C := Fintype.ofFinite _
  let o (c : C) := c.val.1
  let a (c : C) := c.val.2.val.1
  let b (c : C) := c.val.2.val.2
  let R (t : S) := tailMass K (rad G L (x t)) w
  let T (c : C) := tailMass K (rad G L (x (o c))) (a c+b c)
  let H (t : S) := Exchange.B A (x t) w - 2/25 - e
  let g (c : C) := Exchange.B A (a c) (b c)
  have hr (t : S) (i) : 0 ≤ R t i := by
    apply sum_nonneg
    intro j _
    split
    · exact hw.1 j
    · exact le_rfl
  have ht (c : C) : 0 < T c 0 := by
    unfold T
    rw [bottom K (rad G L (x (o c))) _ (fun _ => abs_nonneg _)]
    exact posMass c.val.2.property.1 c.property
  obtain ⟨l,hl,cov,cost⟩ := separate R T H g hr 0 ht
    (fun ⟨p,z,hp,hz,r,f⟩ => fail ⟨C,inferInstance,o,a,b,p,z,hp,hz,
      fun c => c.val.2.property.1,r,f⟩)
  refine ⟨l,hl,?_,fun t => by simpa only [R,bill,H,A] using cost t⟩
  intro t u v leg
  let h := level (mesh K) l ∘ rad G L (x t)
  have add (m n : V → ℝ) : Exchange.dot (m+n) h = Exchange.dot m h + Exchange.dot n h + 0 := by
    simp [Exchange.dot,add_mul,sum_add_distrib]
  rw [add]
  apply Exchange.lift_dual (mn G) leg
  intro col
  rw [← add]
  by_cases hg : 0 < Exchange.B A col.val.1 col.val.2
  · have z := cov ⟨⟨t,col⟩,hg⟩
    unfold T at z
    rw [bill] at z
    exact z
  apply (not_lt.mp hg).trans
  apply sum_nonneg
  intro i _
  apply mul_nonneg (add_nonneg (col.property.1.left i).1 (col.property.1.right i).1)
  simp only [h,Function.comp_apply,level]
  apply sum_nonneg
  intro j _
  split
  · exact hl j
  · exact le_rfl

end Hist
