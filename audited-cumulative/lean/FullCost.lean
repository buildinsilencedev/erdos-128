import Segment
import EndpointLP
noncomputable section
namespace BlockGate
open Finset Classical Exchange
variable {I V : Type} [Fintype I] [Fintype V]

def mark (S : Finset V) : V → ℝ := fun i => if i ∈ S then 1 else 0
def price (R : I → Finset V) (S : Finset V) (i : I) : ℝ := (S ∩ R i).card
def loadRow (R : I → Finset V) (z : I → ℝ) (v : V) := ∑ i,z i*mark (R i) v

theorem massMark (S : Finset V) : (∑ v,mark S v)=(S.card : ℝ) := by
  simp [mark]

theorem vertexCost (D : V → V → ℝ) (R : I → Finset V) (z : I → ℝ) (S : Finset V) :
    cost D (loadRow R z) (mark S) = Q D (mark S)+∑ i,z i*price R S i := by
  unfold cost dot loadRow
  simp only [mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [price,←massMark,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases a : v ∈ S <;> by_cases b : v ∈ R i <;> simp [mark,a,b]

theorem affineCost {D : V → V → ℝ} (sym : ∀ i j,D i j=D j i) (diag : ∀ i,D i i=0)
    (c : V → ℝ) (S : Finset V) (i : V) (ni : i ∉ S) (t : ℝ) :
    cost D c (mark S+spike i t) =
      (1-t)*cost D c (mark S)+t*cost D c (mark (insert i S)) := by
  have e : mark (insert i S)=mark S+spike i 1 := by
    funext v
    by_cases h : v=i <;> simp [h,mark,ni,spike]
  have step (u : ℝ) : cost D c (mark S+spike i u)-cost D c (mark S) =
      u*deg D (mark S) i+u*c i := by
    have a := raw sym (a:=0) (by simp [Ind]) (spike_ind diag i u) (mark S)
    have b : B D (spike i u) (mark S)=u*deg D (mark S) i := by
      simp [B,dot,spike,ite_mul]
    have z (v : V → ℝ) : B D 0 v=0 := by simp [B,dot]
    rw [sub_zero,b,z,z] at a
    have k : dot (mark S+spike i u) c=dot (mark S) c+u*c i := by
      simp [dot,spike,add_mul,sum_add_distrib,ite_mul]
    unfold cost
    rw [k]
    linarith
  rw [e]
  linarith only [step t,congrArg (fun x : ℝ => t*x) (step 1)]

theorem shape (s : V → ℝ) (b : Box (fun _ => 1) s)
    (f : (free (fun _ => 1) s).card ≤ 1) :
    ∃ S, s=mark S ∨ ∃ i ∉ S, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ s=mark S+spike i t := by
  let S := univ.filter fun i => s i=1
  have outside (j) (h : j ∉ free (fun _ => 1) s) : s j=mark S j := by
    simp [free] at h
    rcases (b j).1.eq_or_lt with a|a
    · simp [mark,S,←a]
    have u := le_antisymm (b j).2 (h a)
    simp [mark,S,u]
  refine ⟨S,?_⟩
  by_cases a : (free (fun _ => 1) s).Nonempty
  · obtain ⟨i,hi⟩ := a
    have w : 0 < s i ∧ s i < 1 := (mem_filter.mp hi).2
    have ni : i ∉ S := by simp [S,w.2.ne]
    refine Or.inr ⟨i,ni,s i,w.1,w.2,?_⟩
    funext j
    by_cases h : j=i
    · simp [h,mark,ni,spike]
    have out : j ∉ free (fun _ => 1) s := fun hj => h (card_le_one.mp f j hj i hi)
    simpa [spike,h] using outside j out
  exact Or.inl (funext fun j => outside j fun hj => a ⟨j,hj⟩)

def quota (k : ℕ) (S : Finset V) : ℝ := (k : ℝ)-S.card
def allowed (k m : ℕ) (S : Finset V) := 0 ≤ quota k S ∧ quota k S ≤ m

theorem unrestricted {D : V → V → ℝ} (sym : ∀ i j,D i j=D j i) (diag : ∀ i,D i i=0)
    (n : ∀ i j,0 ≤ D i j) (R : I → Finset V) (k m : ℕ) (x : I → ℝ)
    (mass : ∑ i,x i=(m : ℝ)) (l : Finset V → ℝ) (B L : ℝ) (pos : 0 ≤ L)
    (drop : ∀ S i, i ∉ S → allowed k m S → allowed k m (insert i S) → l S-l (insert i S) ≤ L)
    (bad : ∀ S, allowed k m S → B+L/4 < Q D (mark S)+dual x (price R S) (l S) (quota k S))
    (s : V → ℝ) (z : I → ℝ) (b : Box (fun _ => 1) s)
    (h : feasible x z ((k : ℝ)-∑ i,s i)) :
    B < cost D (loadRow R z) s := by
  obtain ⟨y,byy,my,f,cheap⟩ := reduce sym diag n (loadRow R z) _ _ b
  apply lt_of_lt_of_le _ cheap
  rw [←my] at h
  have low := sum_nonneg (s:=univ) (fun i _ => (h.1 i).1)
  have upper := sum_le_sum (s:=univ) (fun i _ => (h.1 i).2)
  rw [mass] at upper
  obtain ⟨S,a|⟨i,ni,t,tn,tu,a⟩⟩ := shape y byy f
  · rw [a,massMark] at h
    rw [a,vertexCost]
    rw [h.2] at low upper
    have good : allowed k m S := ⟨low,upper⟩
    have u := support h (price R S) (l S)
    have v := bad S good
    unfold quota at v
    linarith
  rw [a] at h ⊢
  have total : (∑ v,(mark S+spike i t) v)=(S.card : ℝ)+t := by
    simp [sum_add_distrib,massMark,spike]
  rw [total,←sub_sub] at h
  rw [h.2] at low upper
  have one : (S.card : ℝ)+1 ≤ k := by
    have e : (S.card : ℝ)<k := by linarith
    have e' : S.card < k := by exact_mod_cast e
    exact_mod_cast Nat.succ_le_of_lt e'
  have two : (k : ℝ) ≤ (m : ℝ)+S.card := by
    have e : (k : ℝ)<(m : ℝ)+S.card+1 := by linarith
    have e' : k < m+S.card+1 := by exact_mod_cast e
    exact_mod_cast Nat.le_of_lt_succ e'
  have eq : quota k (insert i S)=quota k S-1 := by
    simp [quota,card_insert_of_notMem ni,sub_sub]
  have gl : allowed k m S := by unfold allowed quota; constructor <;> linarith
  have gr : allowed k m (insert i S) := by
    unfold allowed
    rw [eq]
    unfold quota
    constructor <;> linarith
  have r := bad _ gr
  rw [eq] at r
  rw [affineCost sym diag _ _ _ ni,vertexCost,vertexCost]
  exact segment h _ _ tn.le tu.le (drop S i ni gl gr) pos (bad _ gl) r

end BlockGate
