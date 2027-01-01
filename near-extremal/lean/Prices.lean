import Alternative
noncomputable section
namespace Hist
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V] {G : Graph V} {w s a b : V → ℝ} {L : (V → ℝ) → ℝ}

def rad (G : Graph V) (L : (V → ℝ) → ℝ) (s : V → ℝ) (i : V) := |Exchange.deg (matrix G) s i - L s|

theorem ordered (hw : Prob w) (hl : Upper G w L) (hs : Corner G w s) :
    Exchange.OrderedAt (matrix G) s (w-s) (L s) := by
  obtain ⟨lo,hi⟩ := upper_valid hw.2 hl hs
  exact ⟨fun i h => by simpa [D,M,cut,Exchange.deg,matrix,ite_mul] using lo i h,
    fun i h => by simpa [D,M,cut,Exchange.deg,matrix,ite_mul] using hi i (sub_pos.mp h)⟩

theorem bounds (hl : Upper G w L) (hs : Corner G w s) (i : V) :
    0 ≤ rad G L s i ∧ rad G L s i ≤ 1/2 := by
  have d (j : V) : Exchange.deg (matrix G) s j ∈ Set.Icc (0:ℝ) (1/2) := by
    constructor
    · exact sum_nonneg fun k _ => mul_nonneg (mn _ _ _) (hs.1.1 k).1
    · rw [← hs.1.2]
      apply sum_le_sum
      intro k _
      simp only [matrix,ite_mul,one_mul,zero_mul]
      split
      · exact le_rfl
      · exact (hs.1.1 k).1
  obtain ⟨j,_,hj⟩ := (hl _ hs).1
  have e : Exchange.deg (matrix G) s j = L s := by
    simpa [D,M,cut,Exchange.deg,matrix,ite_mul] using hj
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [(d i).1,(d j).2],by linarith [(d j).1,(d i).2]⟩⟩

theorem charge (o : Exchange.OrderedAt (matrix G) s (w-s) (L s))
    (ha : Exchange.Box s a) (hb : Exchange.Box (w-s) b) :
    Exchange.dot (a+b) (rad G L s) =
      Exchange.dot a (Exchange.p (matrix G) s (L s)) +
      Exchange.dot b (Exchange.r (matrix G) s (L s)) := by
  unfold Exchange.dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,add_mul,rad,Exchange.p,Exchange.r]
  congr 1
  · by_cases h : 0 < a i
    · have l := o.1 i (h.trans_le (ha i).2)
      rw [abs_of_nonpos (sub_nonpos.mpr l),neg_sub,max_eq_left (sub_nonneg.mpr l)]
    simp [le_antisymm (not_lt.mp h) (ha i).1]
  · by_cases h : 0 < b i
    · have l := o.2 i (h.trans_le (hb i).2)
      rw [abs_of_nonneg (sub_nonneg.mpr l),max_eq_left (sub_nonneg.mpr l)]
    simp [le_antisymm (not_lt.mp h) (hb i).1]

theorem supply (hw : Prob w) (hl : Upper G w L) (hs : Corner G w s) :
    Exchange.dot w (rad G L s) = Exchange.B (matrix G) s w - 4*Q G s := by
  have o := ordered hw hl hs
  have h := charge o (a:=s) (b:=w-s) (fun i => ⟨(hs.1.1 i).1,le_rfl⟩)
    (fun i => ⟨sub_nonneg.mpr (hs.1.1 i).2,le_rfl⟩)
  rwa [add_sub_cancel,Exchange.total (ms G) hw.2 hs.1 o,eqCost] at h

theorem payment (hw : Prob w) (hl : Upper G w L) (hs : Corner G w s)
    (e : Exchange.Legal (matrix G) s (w-s) a b) :
    Exchange.dot (a+b) (rad G L s) - Exchange.B (matrix G) a b = Q G (s-a+b) - Q G s ∧
    Exchange.B (matrix G) a b ≤ Exchange.dot (a+b) (rad G L s) := by
  have o := ordered hw hl hs
  have h := Exchange.identity (ms G) o e
  rw [eqCost,eqCost,← charge o e.left e.right] at h
  exact ⟨h.symm,sub_nonneg.mp (h ▸ sub_nonneg.mpr (hs.2.2 _ (Exchange.feasible hs.1 e)))⟩

end Hist
