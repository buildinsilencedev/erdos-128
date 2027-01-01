import B.Flow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Astra
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def mass (w : V → ℝ) (X : Finset V) := ∑ i ∈ X, w i

def budget (θ : ℝ) (w : V → ℝ) (X Y : Finset V) :=
  -(mass w (X ∪ Y)ᶜ - mass w (X ∩ Y))/2 +
    θ * min (mass w (X \ Y) + mass w (Y \ X))
      (2 * min (mass w (X \ Y)) (mass w (Y \ X)) + mass w (X ∩ Y) + mass w (X ∪ Y)ᶜ)/8

def cuts (θ : ℝ) (w : V → ℝ) (M : V → V → ℝ) :=
  ∀ X Y : Finset V, budget θ w X Y + (1-θ)*rect M Xᶜ Yᶜ/8 ≤ 50*rect M X Y

omit [Fintype V] in
theorem mass_split (w : V → ℝ) (X Y : Finset V) :
    mass w (X ∩ Y) + mass w (X \ Y) = mass w X := sum_inter_add_sum_sdiff X Y w

theorem partition_mass (w : V → ℝ) (X Y : Finset V) :
    mass w (X \ Y) + mass w (Y \ X) + mass w (X ∩ Y) + mass w (X ∪ Y)ᶜ = ∑ i, w i := by
  have h : mass w (X ∪ Y) + mass w (X ∩ Y) = mass w X + mass w Y := sum_union_inter
  have h' : mass w (X ∪ Y) + mass w (X ∪ Y)ᶜ = ∑ i, w i := sum_add_sum_compl _ _
  have h'' := mass_split w Y X
  rw [inter_comm Y X] at h''
  linarith only [h,h',h'',mass_split w X Y]

private theorem profile (θ : ℝ) (w f : V → ℝ)
    (hw : ∑ i, w i = 1) (hf : ∑ i, f i = 1/2)
    (h : ∀ i, |f i - w i/2| ≤ θ*w i/8) (X Y : Finset V) :
    (∑ i ∈ X, f i) + (∑ i ∈ Y, (w i - f i)) - 1/2 ≤ budget θ w X Y := by
  let g i := f i - w i/2
  have hg (S : Finset V) : mass g S = mass f S - mass w S/2 := by
    simp [mass,g,sum_sub_distrib,sum_div]
  have hh (S : Finset V) : -θ*mass w S/8 ≤ mass g S ∧ mass g S ≤ θ*mass w S/8 := by
    unfold mass
    rw [mul_sum,mul_sum,sum_div,sum_div]
    exact ⟨sum_le_sum fun i _ => by dsimp [g]; linarith only [(abs_le.mp (h i)).1],
      sum_le_sum fun i _ => (abs_le.mp (h i)).2⟩
  have hp := partition_mass g X Y
  have hz : ∑ i, g i = 0 := by simp [g,sum_sub_distrib,← sum_div,hf,hw]
  rw [hz] at hp
  have hx := hh (X \ Y)
  have hy := hh (Y \ X)
  have hi := hh (X ∩ Y)
  have hc := hh (X ∪ Y)ᶜ
  have hh' : mass g (X \ Y) - mass g (Y \ X) ≤
      θ * min (mass w (X \ Y) + mass w (Y \ X))
      (2 * min (mass w (X \ Y)) (mass w (Y \ X)) + mass w (X ∩ Y) + mass w (X ∪ Y)ᶜ)/8 := by
    simp only [min_def]
    split <;> try split
    all_goals linarith only [hx.1,hx.2,hy.1,hy.2,hi.1,hi.2,hc.1,hc.2,hp]
  rw [sum_sub_distrib]
  change mass f X + (mass w Y - mass f Y) - 1/2 ≤ _
  have h1 := mass_split g Y X
  have h2 := mass_split w Y X
  rw [inter_comm Y X] at h1 h2
  unfold budget
  linarith only [hh',h1,h2,hg X,hg Y,mass_split g X Y,mass_split w X Y,partition_mass w X Y,hw]

/-- Apply the cut theorem to every profile, preserving the simultaneous bounds.
    M i j is the directed edge mass, usually w i * w j * A i j. -/
theorem profileTransport (θ : ℝ) (w f : V → ℝ) (M : V → V → ℝ)
    (hθ : 0 ≤ θ) (hw : ∑ i, w i = 1) (hf : ∑ i, f i = 1/2)
    (h : ∀ i, |f i - w i/2| ≤ θ*w i/8) (hm : ∀ i j, 0 ≤ M i j)
    (hc : cuts θ w M) :
    ∃ P : V → V → ℝ, (∀ i j, (1-θ)*M i j/8 ≤ P i j ∧ P i j ≤ 50*M i j) ∧
      (∀ i, ∑ j, P i j = f i) ∧ (∀ j, ∑ i, P i j = w j - f j) := by
  apply transport f (fun j => w j - f j) (fun i j => (1-θ)*M i j/8) (fun i j => 50*M i j)
  · rw [sum_sub_distrib,hw,hf]
    norm_num
  · intro i j
    nlinarith only [hm i j,mul_nonneg hθ (hm i j)]
  · intro X Y
    rw [hf]
    apply (profile θ w f hw hf h X Y).trans
    have ht := hc X Y
    simp only [rect,← sum_div,← mul_sum] at ht ⊢
    linarith only [ht]

#print budget
#print cuts
#check @profileTransport
#print axioms profileTransport
end
end Astra
