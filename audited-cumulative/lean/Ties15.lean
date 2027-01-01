import Charges15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem ties114 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (θ : V → V → ℝ) (n : ∀ i j,0≤θ i j) (p : ∀ i j,G.adj i j → θ i j+θ j i=1)
    (H K : V → ℝ) (nh : 0≤H) (ch : H≤S) (nk : 0≤K) (ck : K≤w-S)
    (above : ∀ i,4*Q G S*(1-4*charge G θ S i)<D G K i → H i=S i)
    (below : ∀ i,D G K i<4*Q G S*(1-4*charge G θ S i) → H i=0) :
    let q := Q G S-Q G (S-H)
    let d := M H-M K
    let ψ := Q G K+(∑ i,S i*min (D G K i) (4*Q G S*(1-4*charge G θ S i)))-4*Q G S*M K
    4*Q G S*d^2≤ψ ∧ 4*q≤|d|+10*ψ := by
  dsimp only
  have e : (∑ i,S i*min (D G K i) (4*Q G S*(1-4*charge G θ S i)))=
      E G (S-H) K+4*Q G S*(M H-4*∑ i,H i*charge G θ S i) := by
    simp only [E,M,Pi.sub_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (D G K i) (4*Q G S*(1-4*charge G θ S i)) with a|a|a
    · rw [min_eq_left a.le,below i a];ring
    · rw [a,min_self];ring
    rw [min_eq_right a.le,above i a];ring
  rw [e]
  obtain ⟨l,r⟩ := pressure113 nw mw ns cs ms best H K nh ch nk ck
  have g := mul_le_mul_of_nonneg_left (allocation G θ n p H nh ch) (qnon G ns)
  constructor <;>linarith only [l,r,g]

end AuditXV
