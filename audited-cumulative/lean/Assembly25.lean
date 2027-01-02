import Overflow25
import Lift25
import Pivot25
namespace AuditXXV
open Finset Classical Exchange
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {K : V → V → ℝ}

theorem bothSigns (W x : Vec V) (δ s r q y A : ℝ)
    (p : 0<δ) (u : δ≤1/75) (n : 0≤r) (cap : s≤1/75)
    (sym : ∀ i j,K i j=K j i) (diag : ∀ i,K i i=0)
    (tri : ∀ i j k,K i j≠0 → K i k≠0 → K j k=0)
    (rates : ∀ i j,0≤K i j ∧ K i j≤1)
    (sp : ∀ z,Box W z → ∑ i,z i<1/2 → ¬Ind K (W-z))
    (opt : ∀ z,Half W z → 1/50+δ≤Q K z)
    (box : Box W x) (mass : ∑ i,x i=(1+s)/2-r)
    (her : y≤(1+s)^2/50) (cost : Q K x=y+q-A) :
    A+(if r≤s/2 then (1/50+δ)*(1+s-2*r)/(1-s+2*r)-(1+s)^2/50-δ
        else -(2*s+s^2)/50-(r-s/2)/4)≤q-δ := by
  apply O1 q δ s r A _ y her cost
  · intro h
    have k := smallSurplus (1/50+δ) (s/2-r) (by linarith) (by linarith)
      (by linarith) (by linarith) W x box (by linarith) sym tri rates opt
    rw [show 1+2*(s/2-r)=1+s-2*r by ring,show 1-2*(s/2-r)=1-s+2*r by ring] at k
    exact k
  intro h
  apply deficit sym diag _ W x _ _ box (by linarith) (by linarith) sp opt
  intro i j a k
  by_cases z : K i k=0
  · rw [z,zero_add];exact (rates j k).2
  rw [tri i j k a z,add_zero]
  exact (rates i k).2

theorem aggregate (π cost miss saving : V → ℝ) (b g : ℝ)
    (n : ∀ i,0≤π i) (mass : ∑ i,π i=1)
    (row : ∀ i,miss i-cost i≥saving i)
    (strict : ∀ i,b<saving i) (score : ∑ i,π i*cost i=g) :
    b<(∑ i,π i*miss i)-g := by
  obtain ⟨i,hi⟩ : ∃ i,0<π i := by
    by_contra! h
    linarith [sum_nonpos (s:=univ) (fun j _ => h j)]
  have e : ∑ j,π j*b<∑ j,π j*(miss j-cost j) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ((strict j).le.trans (row j)) (n j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((strict i).trans_le (row i)) hi⟩
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul,score] using e
end AuditXXV

