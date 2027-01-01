import A.Expansion
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def Low (w d : V → ℝ) (l : ℝ) :=
  1/2 ≤ M (cut (fun i => d i ≤ l) w) ∧
  ∀ y, 1/2 ≤ M (cut (fun i => d i ≤ y) w) → l ≤ y

omit [Fintype V] in
theorem monoCut {p q : V → Prop} (hw : 0 ≤ w) (h : ∀ i, p i → q i) :
    cut p w ≤ cut q w := by
  intro i
  by_cases e : p i
  · simp [cut,e,h i e]
  simpa [cut,e] using (show 0 ≤ cut q w i from cut0 q hw i)

theorem quantile (hw : 0 ≤ w) (hm : M w = 1) (d : V → ℝ) : ∃ l, Low w d l := by
  have aux (y : ℝ) (h : 1/2 ≤ M (cut (fun i => d i ≤ y) w)) :
      ∃ j, d j ≤ y ∧ 1/2 ≤ M (cut (fun i => d i ≤ d j) w) := by
    obtain ⟨i,hi⟩ := AstraA.nonempty (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h)
    have e : d i ≤ y := by by_contra z; simp [cut,z] at hi
    obtain ⟨j,hj,m⟩ := exists_max_image (univ.filter fun i => d i ≤ y) d
      ⟨i,by simp [e]⟩
    exact ⟨j,(mem_filter.mp hj).2,h.trans (Mmono (monoCut hw fun a ha => m a (by simp [ha])))⟩
  obtain ⟨i,_⟩ := AstraA.nonempty (show 0 < M w by linarith)
  obtain ⟨k,_,m⟩ := exists_max_image univ d ⟨i,mem_univ _⟩
  have all : cut (fun i => d i ≤ d k) w = w := by funext j; simp [cut,m j (mem_univ _)]
  let P (a : V) := 1/2 ≤ M (cut (fun i => d i ≤ d a) w)
  have pk : P k := by unfold P; rw [all,hm]; norm_num
  obtain ⟨j,hj,b⟩ := exists_min_image (univ.filter P) d ⟨k,by simp [pk]⟩
  refine ⟨d j,(mem_filter.mp hj).2,fun y hy => ?_⟩
  obtain ⟨a,l,r⟩ := aux y hy
  exact (b a (mem_filter.mpr ⟨mem_univ _,r⟩)).trans l

theorem above {d : V → ℝ} {l : ℝ} (hw : 0 ≤ w) (hm : M w = 1) (h : Low w d l) :
    1/2 ≤ M (cut (fun i => l ≤ d i) w) := by
  let p (i : V) := d i < l
  have b : M (cut p w) < 1/2 := by
    by_contra! e
    obtain ⟨i,hi⟩ := AstraA.nonempty (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) e)
    have a : p i := by by_contra z; simp [cut,z] at hi
    obtain ⟨j,hj,m⟩ := exists_max_image (univ.filter p) d ⟨i,by simp [a]⟩
    exact not_lt.mpr (h.2 (d j) (e.trans (Mmono (monoCut hw fun k hk => m k
      (mem_filter.mpr ⟨mem_univ _,hk⟩))))) (mem_filter.mp hj).2
  have a : cut p w + cut (fun i => l ≤ d i) w = w := by
    funext i; by_cases e : d i < l <;> simp [p,cut,e,show l ≤ d i ↔ ¬ d i < l from not_lt.symm]
  have r := congrArg M a
  rw [Madd] at r
  linarith

theorem takePart (_hw : 0 ≤ w) (hm : M w = 1) (hu : 0 ≤ u) (le : u ≤ w)
    (p : V → Prop) (hp : 1/2 ≤ M (cut p w)) (h : 1/2 ≤ M u) :
    ∃ v, 0 ≤ v ∧ v ≤ u ∧ M v = M u - 1/2 ∧ ∀ i, 0 < v i → p i := by
  have z : u - cut p u ≤ w - cut p w := by
    intro i; by_cases e : p i <;> simp [cut,e,le i]
  have a := Mmono z
  rw [Msub,Msub] at a
  obtain ⟨v,vn,vl,vm⟩ := thin (cut0 p hu) (sub_nonneg.mpr h) (by linarith)
  refine ⟨v,vn,vl.trans (cutle _ hu),vm,fun i hi => ?_⟩
  by_contra e
  have b := vl i
  simp [cut,e] at b
  exact not_lt.mpr b hi

end Pressure
