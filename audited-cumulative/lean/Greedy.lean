import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
noncomputable section
namespace PivotIX
open Finset Classical
variable {V I : Type} [Fintype V] [Fintype I]

omit [Fintype I] in
theorem greedy (P : Finset I → ℝ) (good : Finset I → Prop) (d : ℝ)
    (low : ∀ S, 0 ≤ P S)
    (step : ∀ S, ¬good S → ∃ i, P (insert i S)+d < P S)
    (k : ℕ) (S : Finset I) (start : P S ≤ (k+1 : ℝ)*d) :
    ∃ T, S ⊆ T ∧ T.card ≤ S.card+k ∧ good T := by
  induction k generalizing S with
  | zero =>
    refine ⟨S,Subset.rfl,by simp,?_⟩
    by_contra h
    obtain ⟨i,u⟩ := step S h
    simp at start
    linarith [low (insert i S)]
  | succ k ih =>
    by_cases a : good S
    · exact ⟨S,Subset.rfl,by omega,a⟩
    obtain ⟨i,u⟩ := step S a
    push_cast at start
    obtain ⟨T,b,c,e⟩ := ih (insert i S) (by linarith)
    have := card_insert_le i S
    exact ⟨T,(subset_insert i S).trans b,by omega,e⟩

def missed (N : I → V → Prop) (S : Finset I) := univ.filter fun v => ∀ i ∈ S, ¬N i v

theorem cover (N : I → V → Prop) (l : ℕ) :
    ∃ S : Finset I, S.card ≤ l ∧ ∀ i,
      (((missed N S).filter (N i)).card : ℝ) ≤ Fintype.card V / (l+1 : ℝ) := by
  let d : ℝ := Fintype.card V / (l+1 : ℝ)
  let good := fun S => ∀ i, (((missed N S).filter (N i)).card : ℝ) ≤ d
  have step (S) (h : ¬good S) : ∃ i,
      ((missed N (insert i S)).card : ℝ)+d < (missed N S).card := by
    unfold good at h
    push Not at h
    obtain ⟨i,u⟩ := h
    have eq : missed N (insert i S)=(missed N S).filter (fun v => ¬N i v) := by
      ext v
      simp [missed,and_comm]
    have t := card_filter_add_card_filter_not (s:=missed N S) (N i)
    refine ⟨i,?_⟩
    rw [eq]
    have e : (((missed N S).filter (N i)).card : ℝ)+
        ((missed N S).filter (fun v => ¬N i v)).card=(missed N S).card := by exact_mod_cast t
    linarith
  have init : ((missed N ∅).card : ℝ) ≤ (l+1 : ℝ)*d := by
    unfold d
    rw [mul_div_cancel₀ _ (by positivity)]
    simp [missed]
  obtain ⟨S,_,c,g⟩ := greedy (fun T => ((missed N T).card : ℝ)) good d
    (fun _ => by positivity) step l ∅ init
  exact ⟨S,by simpa using c,g⟩

theorem edgesBound (N : V → V → Prop) (S : Finset V) (l : ℕ)
    (b : ∀ i, ((S.filter (N i)).card : ℝ) ≤ Fintype.card V / (l+1 : ℝ)) :
    (∑ i ∈ S, ((S.filter (N i)).card : ℝ))/2 ≤
      (Fintype.card V : ℝ)^2/(2*(l+1 : ℝ)) := by
  have c : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have h := sum_le_sum (s:=S) fun i _ => b i
  rw [sum_const,nsmul_eq_mul] at h
  have u := h.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [←mul_div_assoc,←sq] at u
  rw [mul_comm (2:ℝ),←div_div]
  exact div_le_div_of_nonneg_right u (by norm_num)


end PivotIX
