import Pressure15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

def charge (G : Graph V) (θ : V → V → ℝ) (x : V → ℝ) (i : V) :=
  ∑ j,θ i j*cut (G.adj i) x j

theorem allocation (G : Graph V) (θ : V → V → ℝ)
    (n : ∀ i j,0≤θ i j) (p : ∀ i j,G.adj i j → θ i j+θ j i=1)
    (H : V → ℝ) (nh : 0≤H) (ch : H≤S) :
    (∑ i,H i*charge G θ S i)≤Q G S-Q G (S-H) := by
  have id : (∑ i,H i*charge G θ H i)=Q G H := by
    unfold Q E D M charge
    rw [eq_div_iff (by norm_num : (2:ℝ)≠0),mul_two]
    conv_lhs => rhs; simp only [mul_sum];rw [sum_comm]
    simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G.adj i j
    · simp only [cut,ite_eq_left e,ite_eq_left (G.symm e)]
      linarith only [congrArg (fun z => z*H i*H j) (p i j e)]
    simp [cut,e,show ¬G.adj j i from fun a => e (G.symm a)]
  rw [(touched G S H).2,←id]
  simp only [E,charge,D,M,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : G.adj i j
  · simp only [cut,ite_eq_left e,Pi.sub_apply]
    linarith only [mul_nonneg (show 0≤H i from nh i)
      (mul_nonneg (show 0≤1-θ i j by linarith [n j i,p i j e]) (sub_nonneg.mpr (ch j)))]
  simp [cut,e]

theorem threshold114 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (θ : V → V → ℝ) (n : ∀ i j,0≤θ i j) (p : ∀ i j,G.adj i j → θ i j+θ j i=1)
    (K : V → ℝ) (nk : 0≤K) (ck : K≤w-S) :
    0≤Q G K+(∑ i,S i*min (D G K i) (4*Q G S*(1-4*charge G θ S i)))-4*Q G S*M K := by
  let H := fun i => if D G K i≤4*Q G S*(1-4*charge G θ S i) then 0 else S i
  have hn : 0≤H := by intro i;change 0≤H i;unfold H;split <;>simp [show 0≤S i from ns i]
  have hc : H≤S := by intro i;unfold H;split <;>simp [show 0≤S i from ns i]
  have h := (pressure113 nw mw ns cs ms best H K hn hc nk ck).1
  have e : (∑ i,S i*min (D G K i) (4*Q G S*(1-4*charge G θ S i)))=
      E G (S-H) K+4*Q G S*(M H-4*∑ i,H i*charge G θ S i) := by
    simp only [E,M,Pi.sub_apply,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold H
    split
    next a => rw [min_eq_left a];ring
    next a => rw [min_eq_right (le_of_not_ge a)];ring
  rw [e]
  have b := qnon G ns
  linarith only [h,mul_nonneg b (sq_nonneg (M H-M K)),
    mul_le_mul_of_nonneg_left (allocation G θ n p H hn hc) b]

theorem ball117a (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (pos : 0<Q G S) (I K : V → ℝ) (ni : 0≤I) (ci : I≤S) (nk : 0≤K) (ck : K≤w-S)
    (i : Ind G I) (k : Ind G K) :
    M K-E G K (S-I)/(4*Q G S)+(M K-M I)^2≤M I-4*E G I S := by
  have h := (pressure113 nw mw ns cs ms best I K ni ci nk ck).1
  have l := (touched G S I).1
  rw [Qind ni i] at l
  rw [Qind nk k,Esymm G (S-I) K,l] at h
  field_simp
  linarith only [h]

theorem two119 (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    (X Y J : V → ℝ) (nx : 0≤X) (ny : 0≤Y) (nj : 0≤J)
    (ix : Ind G X) (iy : Ind G Y) (c : X+Y≤S) (cj : J≤w-S) (m : M X+M Y=M J) :
    E G X S+E G X J+E G Y S+E G Y J-E G X Y≤E G S J+Q G J := by
  have n : 0≤S-(X+Y) := fun i => sub_nonneg.mpr (c i)
  have b := best _ (show 0≤S-(X+Y)+J from fun i => add_nonneg (n i) (nj i)) (by
    intro i
    have t := cj i
    simp only [Pi.add_apply,Pi.sub_apply] at t ⊢
    linarith [show 0≤X i from nx i,show 0≤Y i from ny i])
    (by rw [Madd,Msub,Madd,m,ms];ring)
  rw [Qadd,Qsub,Esymm G S (X+Y),Esub,Eadd,Eadd,Qadd,Qind nx ix,Qind ny iy] at b
  linarith

end AuditXV
