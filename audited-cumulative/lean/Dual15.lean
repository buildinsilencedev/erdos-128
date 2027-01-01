import Mathlib.Algebra.BigOperators.Field
import Pressure15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

def pairCost (G : Graph V) (S : V → ℝ) (f : V → V → ℝ) :=
  (∑ i,∑ j,S i*cut (G.adj i) S j*f i j)/2

theorem maxCharge (G : Graph V) (ns : 0≤S) (z : V → ℝ) (nz : ∀ i,0≤z i ∧ z i≤1) :
    pairCost G S (fun i j => max (z i) (z j))≤Q G S-Q G (S-z*S) := by
  unfold pairCost Q
  rw [←sub_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [E,D,M,mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : G.adj i j
  · simp only [cut,ite_eq_left e,Pi.sub_apply,Pi.mul_apply]
    apply (max_choice (z i) (z j)).elim
    · intro h;rw [h]
      linarith only [mul_nonneg (mul_nonneg (show 0≤S i from ns i) (show 0≤S j from ns j))
        (mul_nonneg (sub_nonneg.mpr (nz i).2) (nz j).1)]
    intro h;rw [h]
    linarith only [mul_nonneg (mul_nonneg (show 0≤S i from ns i) (show 0≤S j from ns j))
      (mul_nonneg (sub_nonneg.mpr (nz j).2) (nz i).1)]
  simp [cut,e]

theorem variation115 (G : Graph V) (S z : V → ℝ) :
    4*pairCost G S (fun i j => max (z i) (z j))=
      2*E G (z*S) S+2*pairCost G S (fun i j => |z i-z j|) := by
  have t : E G (z*S) S=E G S (z*S) := Esymm G _ _
  suffices 4*pairCost G S (fun i j => max (z i) (z j))=
      E G (z*S) S+E G S (z*S)+2*pairCost G S (fun i j => |z i-z j|) by linarith
  unfold pairCost
  rw [show ∀ x : ℝ,4*(x/2)=2*x by intro x;ring,show ∀ x : ℝ,2*(x/2)=x by intro x;ring]
  simp only [E,D,M,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.adj i j
  · simp only [cut,ite_eq_left e,Pi.mul_apply]
    rcases le_total (z i) (z j) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  simp [cut,e]

theorem dual115 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y) (pos : 0<Q G S)
    (J z : V → ℝ) (nj : 0≤J) (cj : J≤w-S) (ind : Ind G J) (nz : ∀ i,0≤z i ∧ z i≤1) :
    (∑ i,J i*max (1-D G (S-z*S) i/(4*Q G S)) 0)+
      4*pairCost G S (fun i j => max (z i) (z j))≤M (z*S) := by
  let K := fun i => if 0≤1-D G (S-z*S) i/(4*Q G S) then J i else 0
  have kn : 0≤K := by intro i;change 0≤K i;unfold K;split <;>simp [show 0≤J i from nj i]
  have kc : K≤J := by intro i;unfold K;split <;>simp [show 0≤J i from nj i]
  have hn : 0≤z*S := fun i => mul_nonneg (nz i).1 (ns i)
  have hc : z*S≤S := fun i => mul_le_of_le_one_left (ns i) (nz i).2
  have h := (pressure113 nw mw ns cs ms best _ K hn hc kn (kc.trans cj)).1
  rw [Qind kn (ind.sub kc),Esymm G (S-z*S) K] at h
  have e : (∑ i,J i*max (1-D G (S-z*S) i/(4*Q G S)) 0)=M K-E G K (S-z*S)/(4*Q G S) := by
    simp only [M,E,sum_div,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold K
    split
    next a => rw [max_eq_left a];ring
    next a => rw [max_eq_right (le_of_not_ge a)];ring
  rw [e]
  field_simp
  linarith only [h,mul_nonneg pos.le (sq_nonneg (M (z*S)-M K)),
    mul_le_mul_of_nonneg_left (maxCharge G ns z nz) pos.le]

end AuditXV
