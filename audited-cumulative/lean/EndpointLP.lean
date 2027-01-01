import ConeLaw
import Prefix
noncomputable section
namespace BlockGate
open Finset Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]

open ExactLaw

def region {A : Type} (r : A → I → ℝ) (b : A → ℝ) (x : I → ℝ) :=
  ∀ a, b a ≤ ∑ i,r a i*x i
def pay (q : J → ℝ) (d : J → I → ℝ) (x : I → ℝ) (j : J) :=
  q j-∑ i,d j i*x i

theorem bary (u : J → I → ℝ) (z : J → ℝ) (c : I → ℝ) :
    (∑ i,c i*(∑ j,z j*u j i)) = ∑ j,z j*(∑ i,c i*u j i) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem minimax [Nonempty J] {A : Type} (r : A → I → ℝ) (b : A → ℝ)
    (q : J → ℝ) (d : J → I → ℝ) (B : ℝ) :
    (∃ p, Law p ∧ ∀ x, region r b x → mean p (pay q d x) ≤ B) ↔
    ∀ x, region r b x → ∃ j, pay q d x j ≤ B := by
  constructor
  · rintro ⟨p,h,t⟩ x e
    by_contra! z
    obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
      by_contra! w
      have u := sum_nonpos (s:=univ) (fun i _ => w i)
      linarith [h.2]
    have k : (∑ i,p i*B) < mean p (pay q d x) :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (z i).le (h.1 i))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (z i) hi⟩
    rw [←sum_mul,h.2,one_mul] at k
    exact (not_lt.mpr (t x e)) k
  intro h
  let D := {x // region r b x}
  let f := fun (x : D) j => pay q d x.val j-B
  have mixed (u : Finset D) (z : u → ℝ) (n : ∀ k, 0 ≤ z k) :
      ∃ j, ∑ k,z k*f k.val j ≤ 0 := by
    let m := ∑ k,z k
    rcases (show 0 ≤ m from sum_nonneg fun k _ => n k).eq_or_lt with l|l
    · have zero (i) : z i=0 := le_antisymm
        ((single_le_sum (f:=z) (fun j _ => n j) (mem_univ i)).trans l.ge) (n i)
      exact ⟨Classical.arbitrary J,by simp [zero]⟩
    let x := fun i => (∑ k,z k*k.val.val i)/m
    have eq (c : I → ℝ) : (∑ i,c i*x i)*m = ∑ k,z k*(∑ i,c i*k.val.val i) := by
      simp only [x,←mul_div_assoc,←sum_div,div_mul_cancel₀ _ l.ne']
      exact bary (fun k : u => k.val.val) z c
    have e : region r b x := by
      intro a
      apply (mul_le_mul_iff_left₀ l).mp
      rw [eq,mul_comm]
      unfold m
      rw [sum_mul]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (k.val.property a) (n k)
    obtain ⟨j,v⟩ := h x e
    refine ⟨j,?_⟩
    have g := mul_le_mul_of_nonneg_right v l.le
    simp only [pay,sub_mul,eq] at g
    simp only [f,pay,mul_sub,sum_sub_distrib,←sum_mul]
    unfold m at g
    linarith only [g]
  obtain ⟨p,n,t⟩ := separate f mixed
  refine ⟨p,n,fun x e => ?_⟩
  have w := t ⟨x,e⟩
  simp only [f,mean,mul_sub,sum_sub_distrib,←sum_mul,n.2,one_mul] at w
  exact sub_nonpos.mp w

end BlockGate
