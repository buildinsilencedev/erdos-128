import Median
import InsertionLaw
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

theorem shift {d f : V → ℝ} {l r c : ℝ} (hw : 0 ≤ w) (a : Low w d l) (b : Low w f r)
    (h : ∀ i, d i ≤ f i + c) : l ≤ r+c :=
  a.2 _ (b.1.trans (Mmono (monoCut hw fun i hi => (h i).trans (add_le_add_left hi c))))

theorem repair (G : Graph V) (hw : 0 ≤ w) (hm : M w = 1) (hu : 0 ≤ u) (le : u ≤ w) :
    ∃ s l, Exchange.Half w s ∧ Low w (D G s) l ∧
      Q G s + l*(M u-1/2) - 3*(M u-1/2)^2/2 ≤ Q G u ∧
      ∀ p, M (cut p s) ≤ M (cut p u) + |M u-1/2| := by
  obtain ⟨L,hL⟩ := quantile hw hm (D G u)
  have qb (v : V → ℝ) (vn : 0 ≤ v) : Q G v ≤ M v^2/2 := by
    unfold Q
    rw [sq]
    exact div_le_div_of_nonneg_right (Ebound vn fun i _ => Dle G vn i) (by norm_num)
  rcases le_total (1/2:ℝ) (M u) with h|h
  · obtain ⟨v,vn,vl,vm,live⟩ := takePart hw hm hu le _ (above hw hm hL) h
    obtain ⟨l,hl⟩ := quantile hw hm (D G (u-v))
    have z := shift hw hl hL (c:=0) (fun i => by
      rw [add_zero]; exact Dmono G (sub_le_self _ vn) i)
    have low : M v * L ≤ E G v u := by
      unfold M E
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rcases (show 0 ≤ v i from vn i).eq_or_lt with e|e
      · simp [←e]
      exact mul_le_mul_of_nonneg_left (live i e) e.le
    refine ⟨u-v,l,⟨fun i => ⟨sub_nonneg.mpr (vl i),(sub_le_self _ (vn i)).trans (le i)⟩,
      show M (u-v) = 1/2 by rw [Msub,vm]; ring⟩,hl,?_,?_⟩
    · rw [Qsub,Esymm G u v,← vm]
      nlinarith [qb v vn,mul_le_mul_of_nonneg_left (show l ≤ L by linarith) (M0 vn)]
    · intro p
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply Mmono
      intro i
      by_cases e : p i <;> simp [cut,e,show 0 ≤ v i from vn i]
  · have a : M (w-u) = 1 - M u := by rw [Msub,hm]
    obtain ⟨v,vn,vl,vm,live⟩ := takePart hw hm (sub_nonneg.mpr le) (sub_le_self _ hu) _ hL.1
      (by linarith : 1/2 ≤ M (w-u))
    obtain ⟨l,hl⟩ := quantile hw hm (D G (u+v))
    have z := shift hw hL hl (c:=0) (fun i => by
      rw [add_zero]; exact Dmono G (le_add_of_nonneg_right vn) i)
    have b : M u-1/2 = -M v := by linarith
    refine ⟨u+v,l,⟨fun i => ⟨add_nonneg (hu i) (vn i),by
      have e := vl i; simp only [Pi.sub_apply] at e; rw [Pi.add_apply]; linarith⟩,
      show M (u+v) = 1/2 by rw [Madd]; linarith⟩,hl,?_,?_⟩
    · rw [Qadd,Esymm G u v,b]
      nlinarith [qb v vn,Ebound vn live,mul_le_mul_of_nonneg_left (show L ≤ l by linarith) (M0 vn)]
    · intro p
      rw [b,abs_neg,abs_of_nonneg (M0 vn)]
      have e : cut p (u+v) ≤ cut p u + v := by
        intro i
        by_cases y : p i <;> simp [cut,y,show 0 ≤ v i from vn i]
      exact (Mmono e).trans_eq (Madd _ _)

end Pressure
