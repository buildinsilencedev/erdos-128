import Sandwich
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

variable {X : Type}

def iid (w : V → ℝ) (step : X → V → X) (F : X → ℝ) : ℕ → X → ℝ
  | 0,x => F x
  | j+1,x => ∑ i,w i*iid w step F j (step x i)

theorem prefixSum (w : V → ℝ) (step : X → V → X) (F : X → ℝ) (n : ℕ) (x : X) :
    total (fun _ => w) step F n x = ∑ j ∈ range n,iid w step F j x := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    rw [total,sum_range_succ']
    simp only [ih,iid,mul_sum]
    rw [sum_comm,add_comm]

omit [Fintype V] in
theorem counts (A : V → V → ℝ) (R : ℕ) (xs : List V) (j : V) :
    (xs.foldl (Next A R) (0 : V → ℝ)) j = -(xs.map (fun i => A i j)).sum / R := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,Next,Pi.add_apply,ih,
      List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,jump]
    ring

theorem centered (w g : V → ℝ) (hw : Law w) (m : ℝ) :
    ∑ i,w i*(g i-∑ j,w j*g j)^2 ≤ ∑ i,w i*(g i-m)^2 := by
  let a := ∑ j,w j*g j
  have t (i) : w i*(g i-m)^2=w i*(g i-a)^2+
      2*(a-m)*(w i*g i-w i*a)+w i*(a-m)^2 := by ring
  simp only [t,sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul,hw.2]
  unfold a
  linarith only [sq_nonneg ((∑ j,w j*g j)-m)]

theorem quotaUnique (w f : V → ℝ) (hw : Law w) (b c : ℝ)
    (hb : half w (fun i => clip (f i+b))) (hc : half w (fun i => clip (f i+c))) (i : V) :
    w i*clip (f i+b)=w i*clip (f i+c) := by
  rcases le_total b c with h|h
  · exact uniqueMass w _ _ hw hb hc (fun j => max_le_max le_rfl
      (min_le_min le_rfl (by linarith))) i
  exact (uniqueMass w _ _ hw hc hb (fun j => max_le_max le_rfl
    (min_le_min le_rfl (by linarith))) i).symm

end MomentX
