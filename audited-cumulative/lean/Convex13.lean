import Sync13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}
variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K]
def ev (p v : I → ℝ) (f : ℝ → ℝ) := ∑ i,p i*f (v i)

theorem callOrder (w x : I → ℝ) (p y : K → ℝ) (n : ∀ i,0≤w i)
    (m : ∑ i,w i=∑ i,p i) (mom : ∑ i,w i*x i=∑ i,p i*y i)
    (S : Finset ℝ) (lo hi : ℝ) (_base : lo≤hi) (top : hi∈S)
    (support : ∀ r∈S,lo≤r)
    (xs : ∀ i,lo≤x i ∧ x i≤hi) (ys : ∀ i,y i∈S ∨ y i=lo ∨ p i=0)
    (dom : ∀ t∈S,call w x t≤call p y t) (left : call w x lo≤call p y lo) :
    (∑ i,w i*x i^2)≤∑ i,p i*y i^2 := by
  have make (T : Finset ℝ) (sub : T⊆S) :
      ∃ (f : ℝ → ℝ) (a d : ℝ), ev w x f≤ev p y f ∧ (a=lo ∨ a∈T) ∧ lo≤a ∧
      (∀ t∈T,t≤a) ∧ d≤2*a ∧ (∀ t,t=lo ∨ t∈T → f t=t^2) ∧
      (∀ t,lo≤t → t≤a → t^2≤f t) ∧ ∀ t,a≤t → f t=a^2+d*(t-a) := by
    induction T using Finset.induction_on_max with
    | empty =>
      refine ⟨fun t => lo^2+2*lo*(t-lo),lo,2*lo,?_,.inl rfl,le_rfl,by simp,
        le_rfl,by simp,fun t a b => ?_,fun _ _ => rfl⟩
      · have e (a b : ℝ) : a*(lo^2+2*lo*(b-lo))=2*lo*(a*b)-a*lo^2 := by ring
        simp only [ev,e,sum_sub_distrib,←mul_sum,←sum_mul,m,mom,le_refl]
      rw [le_antisymm a b];simp
    | insert b T h ih =>
      have k := sub (mem_insert_self b T)
      obtain ⟨f,a,d,e,r,l,u,v,q,g,z⟩ := ih (Subset.trans (subset_insert _ _) sub)
      have ab : a≤b := by rcases r with r|r;rw [r];exact support b k;exact (h a r).le
      have ap : 0≤a+b-d := by linarith
      have c : call w x a≤call p y a := by
        rcases r with j|j
        · rw [j];exact left
        exact dom a (sub (mem_insert_of_mem j))
      let F := fun t => f t+(a+b-d)*max (t-a) 0
      have same (t) (p : t≤a) : F t=f t := by simp [F,max_eq_right (sub_nonpos.mpr p)]
      have affine (t) (p : a≤t) : F t=a^2+(a+b)*(t-a) := by
        unfold F
        rw [z t p,max_eq_left (sub_nonneg.mpr p)]
        ring
      refine ⟨F,b,a+b,?_,.inr (mem_insert_self _ _),support b k,?_,by linarith,?_,?_,?_⟩
      · have aux {J : Type} [Fintype J] (w x : J → ℝ) :
            ev w x F=ev w x f+(a+b-d)*call w x a := by
          simp only [ev,F,call,mul_add,sum_add_distrib]
          rw [mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
        rw [aux,aux]
        exact add_le_add e (mul_le_mul_of_nonneg_left c ap)
      · intro t j
        rcases mem_insert.mp j with rfl|j
        · exact le_rfl
        exact (h t j).le
      · intro t j
        rcases j with rfl|j
        · rw [same _ l,q _ (.inl rfl)]
        rcases mem_insert.mp j with rfl|j
        · rw [affine _ ab]; ring
        rw [same _ (u t j),q _ (.inr j)]
      · intro t i j
        rcases le_total t a with a'|a'
        · rw [same t a'];exact g t i a'
        rw [affine t a'];nlinarith
      intro t j
      rw [affine t (ab.trans j)];ring
  obtain ⟨f,a,d,e,_,_,u,_,q,g,_⟩ := make S (Subset.refl _)
  refine le_trans (b:=ev w x f) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (g _ (xs i).1 ((xs i).2.trans (u hi top))) (n i)) (e.trans (le_of_eq ?_))
  refine sum_congr rfl fun i _ => ?_
  rcases ys i with j|j|j
  · rw [q _ (.inr j)]
  · rw [q _ (.inl j)]
  simp [j]

end AuditXIII
