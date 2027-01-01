import Charges15
import B.Flow
import Mathlib.Algebra.BigOperators.Field
noncomputable section
namespace AuditXV
open Finset Classical AstraA
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {S w : V → ℝ} {G : Graph V}

theorem slackFlow (J C : V → ℝ) (U : V → V → ℝ) (r : V) (zr : J r=0)
    (nj : 0≤J) (nc : 0≤C) (nu : ∀ i j,0≤U i j)
    (cuts : ∀ X Y : Finset V,(∑ i ∈ X,J i)≤(∑ j ∈ Yᶜ,C j)+Astra.rect U X Y) :
    ∃ P : V → V → ℝ,(∀ i j,0≤P i j ∧ P i j≤U i j) ∧
      (∀ i,∑ j,P i j=J i) ∧ (∀ j,∑ i,P i j≤C j) := by
  let L : V → V → ℝ := fun _ _ => 0
  let B := fun i j => if i=r then C j else U i j
  let R := fun i => J i+if i=r then M C-M J else 0
  have m : M J≤M C := by simpa [M,Astra.rect] using cuts univ ∅
  have nr (i) : 0≤R i := add_nonneg (nj i) (by split <;> linarith)
  have nb (i j) : 0≤B i j := by unfold B;split;exact nc j;exact nu _ _
  have eq : ∑ i,R i=∑ j,C j := by simp [M,R,sum_add_distrib]
  have h (X Y : Finset V) : (∑ i ∈ X,R i)+(∑ j ∈ Y,C j)-(∑ i,R i)≤
      Astra.rect B X Y-Astra.rect L Xᶜ Yᶜ := by
    rw [eq,show Astra.rect L Xᶜ Yᶜ=0 by simp [L,Astra.rect]]
    by_cases e : r∈X
    · have a : (∑ i ∈ X,R i)≤∑ j,C j :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nr i)).trans_eq eq
      have b : (∑ j ∈ Y,C j)≤Astra.rect B X Y := by
        simpa [B,Astra.rect] using (single_le_sum (f:=fun i => ∑ j ∈ Y,B i j)
          (fun i _ => sum_nonneg fun j _ => nb i j) e)
      linarith
    have a : (∑ i ∈ X,R i)=∑ i ∈ X,J i :=
      sum_congr rfl fun i hi => by simp [R,show i≠r from fun t => e (t ▸ hi)]
    have b : Astra.rect B X Y=Astra.rect U X Y :=
      sum_congr rfl fun i hi => by simp [B,show i≠r from fun t => e (t ▸ hi)]
    rw [a,b]
    linarith only [cuts X Y,sum_add_sum_compl Y C]
  obtain ⟨P,p,a,b⟩ := Astra.transport R C L B eq nb h
  refine ⟨fun i j => if i=r then 0 else P i j,fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · by_cases e : i=r
    · simp [e,nu]
    simpa [B,L,e] using p i j
  · by_cases e : i=r
    · simp [e,zr]
    simpa [e,R] using a i
  rw [←b j]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  split
  · exact (p i j).1
  exact le_rfl

theorem onSet (X : Finset V) (y f : V → ℝ) :
    (∑ i,cut (·∈X) y i*f i)=∑ i ∈ X,y i*f i := by
  rw [←sum_subset (subset_univ X) (f:=fun i => cut (·∈X) y i*f i)
    (fun i _ h => by simp [cut,h])]
  exact sum_congr rfl fun i h => by simp [cut,h]

theorem orientedFlow (nw : 0≤w) (mw : M w=1) (ns : 0≤S) (cs : S≤w) (ms : M S=1/2)
    (best : ∀ y,0≤y → y≤w → M y=1/2 → Q G S≤Q G y) (pos : 0<Q G S)
    (θ : V → V → ℝ) (n : ∀ i j,0≤θ i j) (p : ∀ i j,G.adj i j → θ i j+θ j i=1)
    (J : V → ℝ) (nj : 0≤J) (cj : J≤w-S) (ind : Ind G J) :
    ∃ P : V → V → ℝ,(∀ i j,0≤P i j ∧ P i j≤J i*cut (G.adj i) S j/(4*Q G S)) ∧
      (∀ i,∑ j,P i j=J i) ∧ (∀ j,∑ i,P i j≤S j*(1-4*charge G θ S j)) := by
  let C := fun j => S j*(1-4*charge G θ S j)
  let U := fun i j => J i*cut (G.adj i) S j/(4*Q G S)
  have cuts (X Y : Finset V) : (∑ i ∈ X,J i)≤(∑ j ∈ Yᶜ,C j)+Astra.rect U X Y := by
    let K := cut (·∈X) J
    let H := cut (·∈Yᶜ) S
    have nk : 0≤K := cut0 _ nj
    have ck : K≤J := cutle _ nj
    have nh : 0≤H := cut0 _ ns
    have ch : H≤S := cutle _ ns
    have h := (pressure113 nw mw ns cs ms best H K nh ch nk (ck.trans cj)).1
    rw [Qind nk (ind.sub ck),Esymm G (S-H) K] at h
    have row : M K=∑ i ∈ X,J i := by simpa [M,K] using onSet X J (fun _ => 1)
    have col : M H-4*(∑ i,H i*charge G θ S i)=∑ j ∈ Yᶜ,C j := by
      rw [show M H-4*(∑ i,H i*charge G θ S i)=∑ i,H i*(1-4*charge G θ S i) by
        simp only [M,mul_sub,mul_one,sum_sub_distrib,mul_sum];simp [mul_left_comm]]
      exact onSet Yᶜ S (fun i => 1-4*charge G θ S i)
    have bill : E G K (S-H)/(4*Q G S)=Astra.rect U X Y := by
      have g (i) : D G (S-H) i=∑ j ∈ Y,cut (G.adj i) S j := by
        have t : (∑ j ∈ Y,cut (G.adj i) S j)=∑ j,if j∈Y then cut (G.adj i) S j else 0 := by
          simp
        rw [t]
        refine sum_congr rfl fun j _ => ?_
        by_cases b : j∈Y <;>simp [H,cut,b]
      unfold E K
      rw [onSet]
      simp only [g,sum_div,Astra.rect,U,mul_sum]
    rw [←row,←col,←bill]
    field_simp
    linarith only [h,mul_nonneg pos.le (sq_nonneg (M H-M K)),
      mul_le_mul_of_nonneg_left (allocation G θ n p H nh ch) pos.le]
  have nc : 0≤C := by
    intro i
    change 0≤C i
    simpa [Astra.rect] using cuts ∅ ({i} : Finset V)ᶜ
  have zr : ∃ r,J r=0 := by
    by_contra! e
    have all (i) : 0<J i := lt_of_le_of_ne (nj i) (Ne.symm (e i))
    have z := Qind ns (show Ind G S from fun i j _ _ => ind i j (all i) (all j))
    linarith
  obtain ⟨r,z⟩ := zr
  exact slackFlow J C U r z nj nc (fun i j =>
    div_nonneg (mul_nonneg (nj i) (cut0 _ ns j)) (by positivity)) cuts

end AuditXV
