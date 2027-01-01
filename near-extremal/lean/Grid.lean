import Prices
import MixLP
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}

def mesh (K : ℕ) : ℝ := 1/(2*(K:ℝ))
def level {n : ℕ} (δ : ℝ) (l : Fin n → ℝ) (x : ℝ) :=
  ∑ j, if (j.val:ℝ)*δ ≤ x then l j else 0

theorem increasing {n : ℕ} {l : Fin n → ℝ} (hl : ∀ i, 0 ≤ l i) (δ : ℝ) :
    Monotone (level δ l) := by
  intro x y e
  apply sum_le_sum
  intro i _
  split
  · next h => rw [ite_eq_left (h.trans e)]
  · split
    · exact hl _
    · exact le_rfl

theorem staircase (n : ℕ) (δ x : ℝ) (hd : 0 ≤ δ) (hx : 0 ≤ x) :
    min (n*δ) x ≤ level δ (fun _ : Fin n => δ) x ∧
    level δ (fun _ : Fin n => δ) x ≤ x+δ := by
  unfold level
  induction n with
  | zero => simp [add_nonneg hx hd]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,add_mul,one_mul]
    split
    · next h =>
      rw [min_eq_left h] at ih
      have u : (∑ j : Fin n, if (j.val:ℝ)*δ ≤ x then δ else 0) ≤ n*δ := by
        apply le_trans (b:=∑ _j : Fin n, δ)
        · exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hd
        simp
      exact ⟨(min_le_left _ _).trans (add_le_add_left ih.1 _),add_le_add_left (u.trans h) _⟩
    · next h =>
      rw [add_zero]
      rw [min_eq_right (le_of_not_ge h)] at ih
      exact ⟨(min_le_right _ _).trans ih.1,ih.2⟩

variable {K : ℕ} {S : Type} [Fintype S] {x : S → V → ℝ} {e : ℝ}
def tailMass (K : ℕ) (r u : V → ℝ) (j : Fin (K+1)) :=
  ∑ i, if (j.val:ℝ)*mesh K ≤ r i then u i else 0

theorem bottom (K : ℕ) (r u : V → ℝ) (h : ∀ i, 0 ≤ r i) :
    tailMass K r u 0 = ∑ i, u i := by simp [tailMass,h]

theorem bill (l : Fin (K+1) → ℝ) (r u : V → ℝ) :
    ∑ j, l j*tailMass K r u j = Exchange.dot u (level (mesh K) l ∘ r) := by
  simp only [tailMass,Exchange.dot,Function.comp_apply,level,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [mul_ite,mul_comm]

def Pool (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (x : S → V → ℝ) (K : ℕ) (e : ℝ) :=
  ∃ (C : Type) (_ : Fintype C) (o : C → S) (a b : C → V → ℝ) (p : S → ℝ) (z : C → ℝ),
    Prob p ∧ (∀ c, 0 ≤ z c) ∧
    (∀ c, Exchange.Legal (matrix G) (x (o c)) (w-x (o c)) (a c) (b c)) ∧
    (∀ j, ∑ c, z c*tailMass K (rad G L (x (o c))) (a c+b c) j ≤
      ∑ t, p t*tailMass K (rad G L (x t)) w j) ∧
    ∑ t, p t*(Exchange.B (matrix G) (x t) w - 2/25 - e) ≤
      ∑ c, z c*Exchange.B (matrix G) (a c) (b c)

def Covers (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (x : S → V → ℝ) (h : ℝ → ℝ) :=
  ∀ t a b, Exchange.Legal (matrix G) (x t) (w-x t) a b →
    Exchange.B (matrix G) a b ≤ Exchange.dot (a+b) (h ∘ rad G L (x t))

def Strict (G : Graph V) (w : V → ℝ) (L : (V → ℝ) → ℝ) (x : S → V → ℝ) (e : ℝ) (h : ℝ → ℝ) :=
  ∀ t, Exchange.dot w (h ∘ rad G L (x t)) < Exchange.B (matrix G) (x t) w - 2/25 - e

theorem weak (p : Pool G w L x K e) {l : Fin (K+1) → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hc : Covers G w L x (level (mesh K) l)) : ¬ Strict G w L x e (level (mesh K) l) := by
  intro hs
  obtain ⟨C,_,o,a,b,q,z,hq,hz,leg,res,obj⟩ := p
  have swap {J : Type} [Fintype J] (f : J → ℝ) (r u : J → V → ℝ) :
      ∑ j, l j*(∑ i, f i*tailMass K (r i) (u i) j) =
      ∑ i, f i*Exchange.dot (u i) (level (mesh K) l ∘ r i) := by
    simp only [← bill,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have v := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (res j) (hl j))
  rw [swap z (fun c => rad G L (x (o c))) (fun c => a c+b c),
      swap q (fun t => rad G L (x t)) (fun _ => w)] at v
  have t := obj.trans ((sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hc (o c) _ _ (leg c)) (hz c)).trans v)
  obtain ⟨i,hi⟩ : ∃ i, 0 < q i := by
    by_contra! h
    have u := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith [hq.2]
  exact (not_lt.mpr t) (sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hs j).le (hq.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hs i) hi⟩)

theorem sound (hw : Prob w) (hl : Upper G w L) (hx : ∀ t, Corner G w (x t))
    (hk : 0 < K) {β : ℝ} (hb : ∀ t, β ≤ Q G (x t))
    (p : Pool G w L x K e) : 4*(β-1/50) ≤ e+mesh K := by
  have hd : 0 ≤ mesh K := by unfold mesh; positivity
  let l := fun _ : Fin (K+1) => mesh K
  have err (t : S) (i : V) : rad G L (x t) i ≤ level (mesh K) l (rad G L (x t) i) ∧
      level (mesh K) l (rad G L (x t) i) ≤ rad G L (x t) i + mesh K := by
    have b := bounds hl (hx t) i
    have v := staircase (K+1) _ _ hd b.1
    have eq : (K:ℝ)*mesh K = 1/2 := by unfold mesh; field_simp
    rw [Nat.cast_succ,add_mul,one_mul,eq,min_eq_right (by linarith [b.2])] at v
    exact v
  have cover : Covers G w L x (level (mesh K) l) := by
    intro t a b leg
    apply (payment hw hl (hx t) leg).2.trans
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (err t i).1
      (add_nonneg (leg.left i).1 (leg.right i).1)
  by_contra! h
  apply weak p (l:=l) (fun _ => hd) cover
  intro t
  have u := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (err t i).2 (hw.1 i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul] at u
  apply lt_of_le_of_lt u
  change Exchange.dot w (rad G L (x t)) + mesh K < _
  rw [supply hw hl (hx t)]
  linarith [hb t]

end Hist
