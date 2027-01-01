import Convex13
import Sync13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}
variable {I : Type} [Fintype I]

theorem second87 {K : Type} [Fintype K] (w x : I → ℝ) (p y : K → ℝ) (n : ∀ i,0≤w i)
    (m : ∑ i,w i=∑ i,p i) (mom : ∑ i,w i*x i=∑ i,p i*y i)
    (dom : ∀ t,call w x t≤call p y t) :
    (∑ i,w i*x i^2)≤∑ i,p i*y i^2 := by
  let R := (∑ i,|x i|)+(∑ i,|y i|)
  have u : 0≤∑ i,|x i| := sum_nonneg fun _ _ => abs_nonneg _
  have v : 0≤∑ i,|y i| := sum_nonneg fun _ _ => abs_nonneg _
  let S := insert R (univ.image y)
  refine callOrder w x p y n m mom S (-R) R (by unfold R;linarith)
    (mem_insert_self _ _) ?_ ?_ (fun i => .inl (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
    (fun t _ => dom t) (dom _)
  · intro t h
    rcases mem_insert.mp h with rfl|j
    · unfold R;linarith
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    unfold R
    linarith [single_le_sum (s:=univ) (f:=fun k => |y k|) (fun k _ => abs_nonneg _) (mem_univ i),
      neg_le_abs (y i)]
  intro i
  apply abs_le.mp
  unfold R
  exact (single_le_sum (s:=univ) (f:=fun k => |x k|) (fun k _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_right v)

theorem prefix87 (r target p q : I → ℝ) (w x : V → ℝ) (a b : V → I → ℝ)
    (n : ∀ i,0≤q i) (bn : ∀ i j,0≤b i j)
    (row : ∀ i,∑ j,a i j=w i) (row' : ∀ i,∑ j,b i j=w i)
    (mom : ∀ i,∑ j,r j*a i j=w i*x i) (mom' : ∀ i,∑ j,r j*b i j=w i*x i)
    (col : ∀ j,p j+(∑ i,a i j)=target j) (col' : ∀ j,q j+(∑ i,b i j)=target j)
    (sat : ∀ i,p i≠0 → call p r (r i)=call target r (r i)-call w x (r i)) :
    (∑ i,∑ j,a i j*(r j-x i)^2)≤∑ i,∑ j,b i j*(r j-x i)^2 := by
  have balance (f : I → ℝ) :
      (∑ j,p j*f j)+(∑ i,∑ j,f j*a i j)=(∑ j,q j*f j)+(∑ i,∑ j,f j*b i j) := by
    rw [sum_comm (f:=fun i j => f j*a i j),sum_comm (f:=fun i j => f j*b i j),
      ←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_sum,←mul_sum]
    linarith only [congrArg (fun t => t*f j) (col j),congrArg (fun t => t*f j) (col' j)]
  have m := balance (fun _ => 1)
  simp only [one_mul,mul_one,row,row'] at m
  have m0 := add_right_cancel m
  have g := balance r
  simp only [mom,mom'] at g
  have m1 := add_right_cancel g
  let R := ∑ i,|r i|
  have k : 0≤R := sum_nonneg fun _ _ => abs_nonneg _
  have e (i) : -R≤r i ∧ r i≤R := abs_le.mp (single_le_sum (s:=univ)
    (f:=fun j => |r j|) (fun j _ => abs_nonneg _) (mem_univ i))
  let S := insert R ((univ.filter (fun i => p i≠0)).image r)
  have h : (∑ j,q j*r j^2)≤∑ j,p j*r j^2 := by
    refine callOrder q r p r n m0.symm m1.symm S (-R) R (by linarith) (mem_insert_self _ _) ?_ e ?_ ?_ ?_
    · intro t h
      rcases mem_insert.mp h with rfl|h
      · linarith
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).1
    · intro i
      by_cases g : p i=0
      · exact .inr (.inr g)
      exact .inl (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,g⟩)))
    · intro t h
      rcases mem_insert.mp h with rfl|h
      · simp [call,max_eq_right (sub_nonpos.mpr (e _).2)]
      obtain ⟨i,a,rfl⟩ := mem_image.mp h
      rw [sat i (mem_filter.mp a).2]
      have j := calls w x b r bn row' mom' (r i)
      have f : call target r (r i)=call q r (r i)+call (fun j => ∑ k,b k j) r (r i) := by
        unfold call
        rw [←sum_add_distrib]
        exact sum_congr rfl fun t _ => by rw [←add_mul,col']
      linarith only [f,j]
    unfold call
    simp only [max_eq_left (sub_nonneg.mpr (e _).1),mul_sub,sum_sub_distrib,←sum_mul,m0,m1,le_refl]
  rw [variance87 w x a r row mom,variance87 w x b r row' mom']
  have f := balance (fun j => r j^2)
  rw [sum_comm (f:=fun i j => r j^2*a i j),sum_comm (f:=fun i j => r j^2*b i j)] at f
  simp only [←mul_sum] at f
  simp only [mul_comm (∑ i,a i _) _,mul_comm (∑ i,b i _) _]
  linarith only [f,h]

end AuditXIII
