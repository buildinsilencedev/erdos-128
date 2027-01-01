import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

open Hist
variable {K : ℕ} {x r : S → V → ℝ} {e : ℝ}
def Pool (G : Graph V) (w : V → ℝ) (r : S → V → ℝ) (x : S → V → ℝ) (K : ℕ) (e : ℝ) :=
  ∃ (C : Type) (_ : Fintype C) (o : C → S) (a b : C → V → ℝ) (p : S → ℝ) (z : C → ℝ),
    Prob p ∧ (∀ c, 0 ≤ z c) ∧
    (∀ c, Exchange.Legal (matrix G) (x (o c)) (w-x (o c)) (a c) (b c)) ∧
    (∀ j, ∑ c, z c*tailMass K (r (o c)) (a c+b c) j ≤
      ∑ t, p t*tailMass K (r t) w j) ∧
    ∑ t, p t*(Exchange.B (matrix G) (x t) w - 2/25 - e) ≤
      ∑ c, z c*Exchange.B (matrix G) (a c) (b c)

def Covers (G : Graph V) (w : V → ℝ) (r : S → V → ℝ) (x : S → V → ℝ) (h : ℝ → ℝ) :=
  ∀ t a b, Exchange.Legal (matrix G) (x t) (w-x t) a b →
    Exchange.B (matrix G) a b ≤ Exchange.dot (a+b) (h ∘ r t)

def Strict (G : Graph V) (w : V → ℝ) (r : S → V → ℝ) (x : S → V → ℝ) (e : ℝ) (h : ℝ → ℝ) :=
  ∀ t, Exchange.dot w (h ∘ r t) < Exchange.B (matrix G) (x t) w - 2/25 - e

theorem weak (p : Pool G w r x K e) {l : Fin (K+1) → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hc : Covers G w r x (level (mesh K) l)) : ¬ Strict G w r x e (level (mesh K) l) := by
  intro hs
  obtain ⟨C,_,o,a,b,q,z,hq,hz,leg,res,obj⟩ := p
  have swap {J : Type} [Fintype J] (f : J → ℝ) (r u : J → V → ℝ) :
      ∑ j, l j*(∑ i, f i*tailMass K (r i) (u i) j) =
      ∑ i, f i*Exchange.dot (u i) (level (mesh K) l ∘ r i) := by
    simp only [← bill,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have v := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (res j) (hl j))
  rw [swap z (fun c => r (o c)) (fun c => a c+b c),
      swap q (fun t => r t) (fun _ => w)] at v
  have t := obj.trans ((sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hc (o c) _ _ (leg c)) (hz c)).trans v)
  obtain ⟨i,hi⟩ : ∃ i, 0 < q i := by
    by_contra! h
    have u := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith [hq.2]
  exact (not_lt.mpr t) (sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hs j).le (hq.1 j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hs i) hi⟩)


def Saves (G : Graph V) (w : V → ℝ) (r x : S → V → ℝ) (K : ℕ) (η : ℝ) :=
  ∃ l : Fin (K+1) → ℝ, (∀ i, 0 ≤ l i) ∧ Covers G w r x (level (mesh K) l) ∧
    ∀ t, Exchange.dot w (level (mesh K) l ∘ r t) ≤ Exchange.B (matrix G) (x t) w-2/25-η/12

theorem exclude (ep : 0 < η) (g : Pool G w r x K (η/24)) : ¬ Saves G w r x K η := by
  rintro ⟨l,hl,c,u⟩
  exact weak g hl c (fun s => by linarith [u s])

def radius (G : Graph V) (s : V → ℝ) (l : ℝ) (i : V) := |Exchange.deg (matrix G) s i-l|
def linearGap (G : Graph V) (w s : V → ℝ) (l : ℝ) :=
  2*Q G s-l/2+Exchange.dot w (Exchange.p (matrix G) s l)

theorem cost (hw : Prob w) (G : Graph V) (s : V → ℝ) (l : ℝ) :
    Exchange.dot w (radius G s l) = Exchange.B (matrix G) s w-4*Q G s+2*linearGap G w s l := by
  rw [Exchange.symm (ms G) s w]
  have e : Exchange.dot w (radius G s l) =
      Exchange.B (matrix G) w s-l*(∑ i,w i)+2*Exchange.dot w (Exchange.p (matrix G) s l) := by
    simp only [Exchange.B,Exchange.dot,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold radius Exchange.p
    rcases le_total l (Exchange.deg (matrix G) s i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
  rw [e,hw.2,linearGap]
  ring

theorem chargeBound {l : ℝ} (h : Exchange.Legal (matrix G) s (w-s) a b) :
    Exchange.B (matrix G) b s-Exchange.B (matrix G) a s ≤ Exchange.dot (a+b) (radius G s l) := by
  have u : Exchange.B (matrix G) b s-Exchange.B (matrix G) a s-l*(∑ i,b i)+l*(∑ i,a i) ≤
      Exchange.dot (a+b) (radius G s l) := by
    simp only [Exchange.B,Exchange.dot,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.add_apply,radius]
    have e := abs_le.mp (le_refl |Exchange.deg (matrix G) s i-l|)
    linarith only [mul_le_mul_of_nonneg_left e.1 (h.left i).1,mul_le_mul_of_nonneg_left e.2 (h.right i).1]
  rw [h.eq,sub_add_cancel] at u
  exact u

end Joint
