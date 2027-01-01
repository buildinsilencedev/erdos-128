import Columns
namespace Exchange
open Finset Classical
noncomputable section
variable {V : Type*} [Fintype V] {A : V → V → ℝ} {w s : Vec V}
theorem transfer (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (s : Vec V) (i j : V) (u : ℝ) :
    Q A (move s i j u) - Q A s =
      u*(deg A s i-deg A s j) - u^2*A i j := by
  have eq : move s i j u = s-spike j u+spike i u := by
    funext k
    simp only [move,spike,Pi.add_apply,Pi.sub_apply]
    split_ifs <;> ring
  rw [eq,raw h (spike_ind d j u) (spike_ind d i u)]
  have spikeB (k : V) (v : Vec V) : B A (spike k u) v = u * deg A v k := by
    simp [B,dot,spike,ite_mul]
  rw [spikeB,spikeB,spikeB]
  have e : deg A (spike i u) j = A i j * u := by simp [deg,spike,mul_ite,h j i]
  rw [e]
  ring

theorem cheaper {s : Vec V} (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (n : ∀ i j, 0 ≤ A i j) (hs : Half w s) :
    ∃ z, Half w z ∧ (free w z).card ≤ 1 ∧ Q A z ≤ Q A s := by
  by_cases c : (free w s).card ≤ 1
  · exact ⟨s,hs,c,le_rfl⟩
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge c)
  obtain ⟨i,hi,j,hj,ne,le⟩ : ∃ i ∈ free w s, ∃ j ∈ free w s, i ≠ j ∧ deg A s i ≤ deg A s j := by
    rcases le_total (deg A s i) (deg A s j) with e|e
    · exact ⟨i,hi,j,hj,ne,e⟩
    · exact ⟨j,hj,i,hi,ne.symm,e⟩
  obtain ⟨p,f,lt⟩ := endpoint (c:=w) (x:=s) hs.1 hi hj ne
  have hy : Half w (move s i j (dist w s i j)) := ⟨f.1,f.2.1.trans hs.2⟩
  obtain ⟨z,hz,fr,q⟩ := cheaper h d n hy
  refine ⟨z,hz,fr,q.trans (sub_nonpos.mp ?_)⟩
  rw [transfer h d]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr le)).trans
    (mul_nonneg (sq_nonneg _) (n i j)))
termination_by (free w s).card
decreasing_by assumption

theorem attained (h : ∀ i j, A i j = A j i) (d : ∀ i, A i i = 0)
    (n : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ s, Half w s ∧ (free w s).card ≤ 1 ∧ ∀ z, Half w z → Q A s ≤ Q A z := by
  have init : Half w (fun i => w i / 2) := by
    constructor
    · intro i
      constructor <;> linarith [hw i]
    · rw [←sum_div,hw1]
  obtain ⟨s,hs,fr,_⟩ := cheaper h d n init
  let _ := finite_vertices w (1/2)
  let _ : Fintype (vertices w (1/2)) := Fintype.ofFinite _
  let u : vertices w (1/2) := ⟨s,hs.1,hs.2,fr⟩
  obtain ⟨a,_,opt⟩ := exists_min_image univ (fun v : vertices w (1/2) => Q A v.val)
    ⟨u,mem_univ _⟩
  refine ⟨a.val,⟨a.property.1,a.property.2.1⟩,a.property.2.2,?_⟩
  intro z hz
  obtain ⟨y,hy,fy,q⟩ := cheaper h d n hz
  exact (opt ⟨y,hy.1,hy.2,fy⟩ (mem_univ _)).trans q
end

end Exchange
