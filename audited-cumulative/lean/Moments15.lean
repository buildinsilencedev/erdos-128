import Charges15
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem joint116 (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y)
    {I : Type} [Fintype I] (p : I → ℝ) (np : 0≤p)
    (H K : I → V → ℝ) (nh : ∀ i,0≤H i) (ch : ∀ i,H i≤S)
    (nk : ∀ i,0≤K i) (ck : ∀ i,K i≤w-S) :
    (∑ i,p i*(4*Q G S*(4*(E G (H i) S-Q G (H i))-(M (H i)-M (K i))+
      (M (H i)-M (K i))^2)))≤∑ i,p i*(E G (S-H i) (K i)+Q G (K i)) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (np i)
  rw [←(touched G S (H i)).1]
  linarith only [(pressure113 nw mw ns cs ms best _ _ (nh i) (ch i) (nk i) (ck i)).1]

theorem sixPower (x : ℝ) (n : 0≤x) (u : x≤1) : 1-x^6≤6*(1-x) := by
  have h (k : ℕ) : 1-x^k≤(k:ℝ)*(1-x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_one₀ n u (n:=k)) (sub_nonneg.mpr u)]
  simpa using h 6

theorem edgeLoss (r : ℝ) (n : -1≤r) (u : r≤1) :
    2-r^6*(1-r)≤13*(1+r) := by
  rcases le_total 0 r with e|e
  · linarith [mul_nonneg (show 0≤r^6 by positivity) (sub_nonneg.mpr u)]
  have h := sixPower (-r) (by linarith) (by linarith)
  have b : (-r)^6≤1 := pow_le_one₀ (by linarith) (by linarith)
  linarith only [h,mul_nonneg (sub_nonneg.mpr b) (show 0≤1+r by linarith)]

theorem factor52 (W r p : V → ℝ) (e : ℝ) (nw : 0≤W)
    (n : ∀ i,-1≤r i) (u : ∀ i,r i≤1) (eq : ∀ i,r i= -1+2*p i)
    (ordered : (∑ i,W i*p i)=2*e) :
    (∑ i,W i*(2-r i^6*(1-r i)))≤52*e := by
  calc
    _ ≤ ∑ i,26*(W i*p i) := sum_le_sum fun i _ => by
      have b : 2-r i^6*(1-r i)≤26*p i := by linarith only [edgeLoss _ (n i) (u i),eq i]
      linarith only [mul_le_mul_of_nonneg_left b (show 0≤W i from nw i)]
    _ = _ := by rw [←mul_sum,ordered];ring

theorem combine125 (eS eT ηS ηT U K N D₀ err H C : ℝ)
    (u : 2/25≤U) (s : eS≤ηS/2) (t : eT≤ηT/2) (k : K≤52*eT) (n : 0≤N)
    (d : D₀≤64*eS) (r : err≤7/4*(12*ηT+8*ηS))
    (h : 8*H*(C-2/25)≤307/1000-4*U+K-N+D₀+err) :
    8*H*(C-2/25)≤ -13/1000+46*ηS+47*ηT := by linarith

theorem petersen (k j : ℝ) (n : 0≤k) (u : k≤6) (p : 0≤j) (q : j≤3) :
    2*k≤4*k+(2-k)*j := by
  rcases le_total k 2 with h|h
  · nlinarith
  nlinarith

end AuditXV
