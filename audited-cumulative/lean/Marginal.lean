import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

variable (G : Graph V) (w : V → ℝ) (p : S → ℝ) (x : S → V → ℝ) (l : S → ℝ) (η b : ℝ)
def corr (i j : V) := av p (fun s => x s i*x s j)
def row (i : V) := ∑ j, cut (G.adj i) w j * max (corr p x i j-η) 0
def short (i : V) := ∑ j, cut (G.adj i) w j * max (η-corr p x i j) 0
def degree (s : S) (i : V) := D G (fun j => w j*x s j) i
def hinge (i : V) := av p (fun s => max (l s-degree G w x s i) 0)
def slack (i : V) := hinge G w p x l i-av p l/2+2*b+η*D G w i
def gap (i : V) := hinge G w p x l i-av p (fun s => x s i*(l s-degree G w x s i))
def mark (i : V) := av p (fun s => l s*(x s i-1/2))

theorem signedRow (i : V) :
    row G w p x η i-short G w p x η i =
    av p (fun s => x s i*degree G w x s i)-η*D G w i := by
  unfold row short degree D M
  simp only [mul_sum,swap,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have eq (s) : x s i * cut (G.adj i) (fun j => w j*x s j) j =
      cut (G.adj i) w j*(x s i*x s j) := by
    by_cases h : G.adj i j <;> simp [cut,h,mul_left_comm]
  simp only [eq,avMul]
  rcases le_total η (corr p x i j) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; unfold corr; ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; unfold corr; ring

theorem identity (i : V) : row G w p x η i =
    2*b+mark p x l i-slack G w p x l η b i+gap G w p x l i+short G w p x η i := by
  have e (s) : l s*(x s i-1/2) = x s i*l s-l s/2 := by ring
  unfold mark slack gap
  simp only [e,mul_sub,avSub,avDiv]
  linarith only [signedRow G w p x η i]

theorem correlated (hw : Prob w) (hp : Prob p) (box : ∀ s i, 0 ≤ x s i ∧ x s i ≤ 1)
    (low : ∀ i, -16*t ≤ slack G w p x l η b i)
    (u : av w (slack G w p x l η b) ≤ 8*t)
    (v : av w (gap G w p x l) ≤ 8*t)
    (n : av w (short G w p x η) ≤ 38*t) :
    av w (fun i => |row G w p x η i-2*b-mark p x l i|) ≤ 86*t := by
  have h (i) : |row G w p x η i-2*b-mark p x l i| ≤
      slack G w p x l η b i+32*t+gap G w p x l i+short G w p x η i := by
    have gn : 0 ≤ gap G w p x l i := by
      apply sub_nonneg.mpr
      apply avg_le hp
      intro s
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (box s i).1).trans
        (mul_le_of_le_one_left (le_max_right _ _) (box s i).2)
    have sn : 0 ≤ short G w p x η i := sum_nonneg fun j _ =>
      mul_nonneg (cut0 _ (show 0 ≤ w from hw.1) j) (le_max_right _ _)
    have tp : 0 ≤ t := by
      have nn : 0 ≤ av w (short G w p x η) := sum_nonneg fun j _ => mul_nonneg (hw.1 _)
        (sum_nonneg fun k _ => mul_nonneg (cut0 _ (show 0 ≤ w from hw.1) k) (le_max_right _ _))
      linarith
    rw [identity G w p x l η b i]
    apply abs_le.mpr
    constructor <;> linarith [low i]
  have z := avg_le hw h
  rw [avAdd,avAdd,avAdd,ac hw] at z
  linarith

end Joint
