import Attach
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

theorem identities (hw : PackingGap.Prob w) (hs : Exchange.Half w s)
    {l : ℝ} (hl : Low w (D G s) l) (lo : ∀ v, Exchange.Half w v → β ≤ Q G v) :
    0 ≤ gap G w s l ∧ (gap G w s l)^2 ≤ 2*(Q G s-β) ∧
      av w (fun i => |l-D G s i|) = E G s w-4*Q G s+2*gap G w s l := by
  have sn : 0 ≤ s := fun i => (hs.1 i).1
  have g0 : 0 ≤ gap G w s l := by
    have a := sum_le_sum (s:=univ) (fun i _ =>
      show s i*(l-D G s i) ≤ w i*price G s l i from
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hs.1 i).1).trans
          (mul_le_mul_of_nonneg_right (hs.1 i).2 (le_max_right _ _)))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs.2] at a
    unfold gap Q E av
    linarith
  obtain ⟨v,hv,h⟩ := linear hw hl
  have nn : 0 ≤ E G v s := sum_nonneg fun i _ => mul_nonneg (hv.1 i).1 (D0 G sn i)
  have g1 : gap G w s l ≤ 1 := by unfold gap; linarith [eighth G hs]
  refine ⟨g0,?_,?_⟩
  · nlinarith [descent hw hs hl lo g0 g1,lo _ hs]
  have a (i : V) : |l-D G s i| = D G s i-l+2*price G s l i := by
    unfold price
    rcases le_total (D G s i) l with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr e),max_eq_right (sub_nonpos.mpr e)]; ring
  simp only [a,avAdd,avSub,avMul,ac hw,gap]
  rw [Esymm G s w]
  change E G w s - l + 2*av w (price G s l) = _
  ring

theorem expectedGap {p : J → ℝ} {x : J → V → ℝ} {l : J → ℝ}
    (h : Good G w β t p x l) (hw : PackingGap.Prob w)
    (lo : ∀ v, Exchange.Half w v → β ≤ Q G v) (ht : 0 < t) (ts : t ≤ 1/4) :
    (av p (fun j => gap G w (x j) (l j)))^2 ≤ 20*t^2 := by
  let g j := gap G w (x j) (l j)
  let b := av p g
  have a := avg_le h.1 (fun j => show 2*b*g j-b^2 ≤ 2*(Q G (x j)-β) by
    have u : (g j)^2 ≤ 2*(Q G (x j)-β) :=
      (identities hw (h.2.1 j).1 (h.2.1 j).2 lo).2.1
    nlinarith [sq_nonneg (g j-b)])
  rw [avSub,avMul,ac h.1,avMul] at a
  change b^2 ≤ _
  change 2*b*b-b^2 ≤ _ at a
  linarith [(means h hw lo ht ts).1]

theorem signed (hs : Exchange.Half w s) (l : ℝ)
    (lo : ∀ v, Exchange.Half w v → β ≤ Q G v)
    {a b : V → ℝ} (ha : Exchange.Box s a) (hb : Exchange.Box (w-s) b)
    (eq : M a = M b) :
    E G a b-Q G a-Q G b ≤ (∑ i, (a i+b i)*|l-D G s i|) +
      min (Q G s-β) (M a^2) := by
  have an : 0 ≤ a := fun i => (ha i).1
  have bn : 0 ≤ b := fun i => (hb i).1
  have alt : Exchange.Half w (s+(b-a)) := by
    constructor
    · intro i
      have z := (hb i).2
      simp only [Pi.sub_apply] at z
      simp only [Pi.add_apply,Pi.sub_apply]
      constructor <;> linarith [(ha i).1,(ha i).2,(hb i).1]
    change M _ = _
    rw [Madd,Msub,eq,show M s = 1/2 from hs.2]; ring
  have q := lo _ alt
  rw [Qadd,Esymm G s _,Esub,Qsub,Esymm G b a] at q
  have r := sum_le_sum (s:=univ) (fun i _ =>
    show b i*D G s i-b i*l+(a i*l-a i*D G s i) ≤ (a i+b i)*|l-D G s i| by
      linarith only [mul_le_mul_of_nonneg_left (le_abs_self (l-D G s i)) (ha i).1,
        mul_le_mul_of_nonneg_left (neg_le_abs (l-D G s i)) (hb i).1])
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul] at r
  change E G b s - M b*l + (M a*l-E G a s) ≤ _ at r
  rw [eq] at r
  have e := Ebound an (fun i _ => Dle G bn i)
  rw [←eq] at e
  have n := sum_nonneg (s:=univ) (fun i _ => mul_nonneg
    (add_nonneg (ha i).1 (hb i).1) (abs_nonneg (l-D G s i)))
  rw [← sub_le_iff_le_add']
  exact le_min (by linarith) (by linarith [negQ G an,negQ G bn])

theorem supplement (hs : Exchange.Half w s) (l : ℝ)
    (lo : ∀ v, Exchange.Half w v → β ≤ Q G v)
    {a b : V → ℝ} (ha : Exchange.Box s a) (hb : Exchange.Box (w-s) b)
    (eq : M a = M b) {d : ℝ} (hd : 0 ≤ d) (loss : Q G s-β ≤ d^2) :
    E G a b-Q G a-Q G b ≤ ∑ i, (a i+b i)*(|l-D G s i|+d/2) := by
  apply (signed hs l lo ha hb eq).trans
  simp only [mul_add,sum_add_distrib,← sum_mul]
  apply add_le_add_right
  change _ ≤ (M a+M b)*(d/2)
  rw [←eq]
  rcases le_total (M a) d with h|h
  · exact (min_le_right _ _).trans (by nlinarith [M0 (show 0 ≤ a from fun i => (ha i).1)])
  exact (min_le_left _ _).trans (by nlinarith)

end Pressure
