import InsertionMini
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

def Law (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def mean (p f : S → ℝ) := ∑ s, p s*f s

theorem separate [Nonempty S] {D : Type} (A : D → S → ℝ)
    (mix : ∀ (u : Finset D) (z : u → ℝ), (∀ i, 0 ≤ z i) →
      ∃ s, ∑ i, z i*A i.val s ≤ 0) :
    ∃ p, Law p ∧ ∀ d, mean p (A d) ≤ 0 := by
  let P := {p : S → ℝ | Law p}
  have cp : IsCompact P := by
    apply (isCompact_Icc (a := (0:S → ℝ)) (b := fun _ => 1)).of_isClosed_subset
    · exact (isClosed_Ici (a := (0 : S → ℝ))).inter
        (isClosed_eq (by fun_prop : Continuous fun p : S → ℝ => ∑ i, p i) continuous_const)
    · intro p hp
      exact ⟨hp.1,fun i => (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le⟩
  let T := fun d => {p : S → ℝ | mean p (A d) ≤ 0}
  have cl (d) : IsClosed (T d) := isClosed_le (by unfold mean; fun_prop) continuous_const
  have fin (u : Finset D) : (P ∩ ⋂ i ∈ u, T i).Nonempty := by
    obtain ⟨p,n,m,c⟩ := Insertion.minimax (fun s (i : u) => A i.val s) (mix u)
    exact ⟨p,⟨n,m⟩,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => c ⟨i,hi⟩⟩
  obtain ⟨p,h,q⟩ := cp.inter_iInter_nonempty T cl fin
  have z := Set.mem_iInter.mp q
  exact ⟨p,h,z⟩

theorem slope {s w h v d l : ℝ} (low : s=0 → 0 ≤ v) (high : s=w → v ≤ h)
    (ord : d < l → s=w) (rev : l < d → s=0) :
    -h*max (l-d) 0 ≤ (d-l)*v := by
  rcases lt_trichotomy d l with a|a|a
  · rw [max_eq_left (by linarith)]
    nlinarith [high (ord a)]
  · simp [a]
  rw [max_eq_right (by linarith),mul_zero]
  exact mul_nonneg (by linarith) (low (rev a))

theorem entering {a y d l : ℝ} (n : 0 ≤ y) (u : y ≤ a) :
    -a*max (l-d) 0 ≤ (d-l)*y := by
  rcases le_total d l with h|h
  · rw [max_eq_left (by linarith)]; nlinarith
  rw [max_eq_right (by linarith),mul_zero]
  exact mul_nonneg (by linarith) n

theorem velocity (w s h v d : V → ℝ) (a y f : I → ℝ) (l : ℝ)
    (lo : ∀ i, s i=0 → 0 ≤ v i) (hi : ∀ i, s i=w i → v i ≤ h i)
    (o : ∀ i, d i < l → s i=w i) (r : ∀ i, l < d i → s i=0)
    (box : ∀ j, 0 ≤ y j ∧ y j ≤ a j) (quota : (∑ i,v i)+(∑ j,y j)=0) :
    (∑ i,-h i*max (l-d i) 0)+(∑ j,-a j*max (l-f j) 0) ≤
    (∑ i,d i*v i)+(∑ j,f j*y j) := by
  have e := add_le_add (sum_le_sum (s:=univ) fun i _ => slope (lo i) (hi i) (o i) (r i))
    (sum_le_sum (s:=univ) fun j _ => entering (d:=f j) (l:=l) (box j).1 (box j).2)
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at e
  linarith only [e,congrArg (fun x => l*x) quota]

end ExactLaw
