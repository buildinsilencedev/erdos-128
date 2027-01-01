import Tilt
import Moment
import Corners
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

open Exchange
def sel (w : V → ℝ) (hw : Law w) (f : V → ℝ) (i : V) :=
  clip (f i+(bias hw f).choose)
theorem valid {w : V → ℝ} (hw : Law w) (f : V → ℝ) : half w (sel w hw f) :=
  (bias hw f).choose_spec

def Next (A : V → V → ℝ) (R : ℕ) (f : V → ℝ) (i : V) := f+jump A R i

def Z (A : V → V → ℝ) (w : V → ℝ) (hw : Law w) (R : ℕ) :=
  moment w (Next A R) (fun f => score A w (sel w hw f)) 0 R

theorem bound (A : V → V → ℝ) (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (w : V → ℝ) (hw : Law w)
    (s : V → ℝ) (hs : half w s) (best : ∀ t,half w t → Q A (w*s) ≤ Q A (w*t))
    (R : ℕ) (r : 2 ≤ R) :
    (max 0 (score A w s-1/(R : ℝ)))^(R^3)/2^(R^2-1) ≤ Z A w hw R ∧
    Z A w hw R ≤ score A w s^(R^3) := by
  let t := sel w hw
  let q := fun f => tilt w s (t f)
  let P := fun f => 4*(R : ℝ)*val w s f (t f)
  have p : (0:ℝ)<R := by exact_mod_cast (by omega : 0<R)
  have a (f) := normalized w s (t f) hw hs (valid hw f)
  refine sandwich w _ _ P 0 q R r _ hw (fun f => (a f).1) (fun f => (a f).2)
    (fun f => ⟨scorePos A bin w _ hw (valid hw f),?_⟩) ?_ ?_ ?_
  · unfold score
    linarith only [best _ (valid hw f)]
  · intro f
    apply mul_nonneg (by positivity)
    have u := optimal w s f (t f) s hw (valid hw f) hs (bias hw f).choose (fun _ => rfl)
    simpa [val,term] using u
  · unfold P
    linarith only [mul_le_mul_of_nonneg_left (start w s (t 0) hw hs (valid hw 0)) p.le]
  intro f
  have u (i) := pivot A bin w s f (t f) (t (Next A R f i)) hw (valid hw f) (valid hw _)
    (bias hw f).choose (fun _ => rfl) R p i
  have e := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (u i) ((a f).1.1 i)
  have h := (a f).1.2
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,h] at e
  have y := linear A sym w s (t f)
  simp only [mul_sub,sum_sub_distrib] at y
  have fac (i) (v : ℝ) : tilt w s (t f) i*(4*v)=4*(tilt w s (t f) i*v) := by ring
  simp only [fac,←mul_sum,Next] at e
  unfold P q Next
  unfold t at e y ⊢
  linarith only [e,y]

theorem toMass {w t : V → ℝ} (hw : Law w) (ht : half w t) : Half w (w*t) :=
  ⟨fun i => ⟨mul_nonneg (hw.1 i) (ht.1 i).1,mul_le_of_le_one_right (hw.1 i) (ht.1 i).2⟩,ht.2⟩

theorem toSelector {w y : V → ℝ} (hy : Half w y) : ∃ s,half w s ∧ w*s=y := by
  let s := fun i => y i/w i
  have a (i) : 0 ≤ w i := (hy.1 i).1.trans (hy.1 i).2
  have e (i) : w i*s i=y i := by
    rcases (a i).eq_or_lt with u|u
    · rw [←u,zero_mul]
      exact le_antisymm (hy.1 i).1 ((hy.1 i).2.trans u.ge)
    exact mul_div_cancel₀ _ u.ne'
  refine ⟨s,⟨fun i => ⟨div_nonneg (hy.1 i).1 (a i),?_⟩,by simp only [e]; exact hy.2⟩,funext e⟩
  rcases (a i).eq_or_lt with u|u
  · simp [s,←u]
  exact (div_le_iff₀ u).mpr (by simpa using (hy.1 i).2)

theorem unconditional (A : V → V → ℝ) (sym : ∀ i j,A i j=A j i)
    (bin : ∀ i j,A i j=0 ∨ A i j=1) (diag : ∀ i,A i i=0)
    (w : V → ℝ) (hw : Law w) :
    ∃ β : ℝ, (∃ y,Half w y ∧ Q A y=β) ∧ (∀ y,Half w y → β ≤ Q A y) ∧
    ∀ R : ℕ,2 ≤ R →
      (max 0 (1-8*β-1/(R : ℝ)))^(R^3)/2^(R^2-1) ≤ Z A w hw R ∧
      Z A w hw R ≤ (1-8*β)^(R^3) := by
  obtain ⟨y,hy,_,u⟩ := attained sym diag
    (fun i j => by rcases bin i j with e|e <;> simp [e]) hw.1 hw.2
  obtain ⟨s,hs,rfl⟩ := toSelector hy
  exact ⟨_,⟨_,hy,rfl⟩,u,bound A sym bin w hw s hs (fun t ht => u _ (toMass hw ht))⟩

end MomentX
