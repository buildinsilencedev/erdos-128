import Means
import Routing
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}
variable {p : J → ℝ} {x : J → V → ℝ} {l : J → ℝ}

theorem cutBound (h : Good G w β t p x l) (hw : PackingGap.Prob w)
    (lo : ∀ v, Exchange.Half w v → β ≤ Q G v) (ht : 0 < t) (ts : t ≤ 1/4)
    (i : V) (Z X : V → Prop) (ind : ∀ j k, Z j → Z k → ¬ G.adj j k)
    (dis : ∀ j, Z j → ¬ G.adj i j) (z : J → V → ℝ)
    (box : ∀ a j, 0 ≤ z a j ∧ z a j ≤ x a j)
    (pay : ∀ a, M (z a) ≤ price G (x a) (l a) i) :
    av p (fun a => M (cut Z (z a))) ≤ av p (fun a => M (cut X (cut (G.adj i) (x a)))) +
      err G β t p x l i + E G (cut Z w) (cut (fun j => G.adj i j ∧ ¬ X j) w)/t^3 := by
  let R (j : V) := G.adj i j ∧ ¬ X j
  let P (j : V) := R j ∨ Z j
  have union (v : V → ℝ) : cut P v = cut R v + cut Z v := by
    funext j
    by_cases e : Z j
    · simp [cut,P,R,e,dis j e]
    simp [cut,P,e]
  have split (v : V → ℝ) : cut R v + cut X (cut (G.adj i) v) = cut (G.adj i) v := by
    funext j; by_cases e : X j <;> simp [cut,R,e]
  have wn : 0 ≤ w := fun j => hw.1 j
  have zero : Q G (cut Z w) = 0 := by
    apply Qind (cut0 _ wn)
    intro j k a b
    exact ind j k (by by_contra e; simp [cut,e] at a) (by by_contra e; simp [cut,e] at b)
  have empty := Qind (cut0 R wn) ((Nind G w i).sub (monoCut wn (fun j (a : R j) => a.1)))
  have testP := setTest h P
  rw [union w,Qadd,empty,zero,Esymm G (cut R w) _] at testP
  have point (a : J) : max (l a-M (cut P (x a))) 0 ≤ price G (x a) (l a) i -
      M (cut Z (z a)) + M (cut X (cut (G.adj i) (x a))) := by
    have sn : 0 ≤ x a := fun j => ((h.2.1 a).1.1 j).1
    have u := M0 (cut0 X (cut0 (G.adj i) sn))
    have v := (Mmono (cutle Z (show 0 ≤ z a from fun j => (box a j).1))).trans (pay a)
    have f : cut Z (z a) ≤ cut Z (x a) := by
      intro j; by_cases e : Z j <;> simp [cut,e,(box a j).2]
    have b := congrArg M (split (x a))
    rw [Madd] at b
    rw [union,Madd]
    apply max_le
    · have r : l a-M (cut (G.adj i) (x a)) ≤ price G (x a) (l a) i := le_max_left _ _
      linarith only [r,b,Mmono f]
    linarith
  have e := avg_le h.1 point
  rw [avAdd,avSub] at e
  have d : 0 ≤ av p (fun a => Q G (x a)-β) :=
    sum_nonneg fun a _ => mul_nonneg (h.1.1 a) (sub_nonneg.mpr (lo _ (h.2.1 a).1))
  rw [zero_add,add_zero] at testP
  unfold err
  change _ ≤ _ + _ + E G (cut Z w) (cut R w)/t^3
  linarith only [testP,e,mul_nonneg (div_nonneg (show 0 ≤ 1-t by linarith) ht.le) d]

theorem pressure (dom : Slots.Domain G (w,β)) (ht : 0 < t) (ts : t ≤ 1/4)
    (near : Slots.B-β ≤ t^2) :
    ∃ (S : Type) (_ : Fintype S) (p : S → ℝ) (x : S → V → ℝ) (l : S → ℝ),
      Good G w β t p x l ∧ av p (fun a => Q G (x a)-β) ≤ 10*t^2 ∧
      av w (err G β t p x l) < 10*t ∧ ∀ i, 0 ≤ err G β t p x l i := by
  have hw : PackingGap.Prob w := ⟨fun i => dom.1 i,dom.2.1⟩
  obtain ⟨s,hs,_,_⟩ := Exchange.attained (Checkpoint.ms G) (Checkpoint.md G)
    (Checkpoint.mn G) hw.1 hw.2
  obtain ⟨S,inst,p,x,l,a,b,c⟩ := law G hw ht ts near ((dom.2.2.2 _ hs).trans (eighth G hs))
  have h : Good G w β t p x l := ⟨a,b,c⟩
  exact ⟨S,inst,p,x,l,h,means h hw dom.2.2.2 ht ts⟩

end Pressure
