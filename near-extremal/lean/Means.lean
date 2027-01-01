import Loss
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}
variable {p : J → ℝ} {x : J → V → ℝ} {l : J → ℝ}

def Good (G : Graph V) (w : V → ℝ) (β t : ℝ) (p : J → ℝ) (x : J → V → ℝ) (l : J → ℝ) :=
  PackingGap.Prob p ∧ (∀ a, Exchange.Half w (x a) ∧ Low w (D G (x a)) (l a)) ∧
  ∀ f : V → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
    av p (fun a => test G β t (x a) (l a) f) ≤ 5*t+Q G (w*f)/t^3

def err (G : Graph V) (β t : ℝ) (p : J → ℝ) (x : J → V → ℝ) (l : J → ℝ) (i : V) :=
  av p (fun a => price G (x a) (l a) i) - av p l/2 + 2*β+5*t

theorem avAdd (p a b : J → ℝ) : av p (fun j => a j+b j) = av p a+av p b := by
  simp [av,mul_add,sum_add_distrib]
theorem avSub (p a b : J → ℝ) : av p (fun j => a j-b j) = av p a-av p b := by
  simp [av,mul_sub,sum_sub_distrib]
theorem avMul (p : J → ℝ) (c : ℝ) (a : J → ℝ) : av p (fun j => c*a j) = c*av p a := by
  simp only [av,mul_sum]; exact sum_congr rfl fun j _ => mul_left_comm _ _ _
theorem avDiv (p : J → ℝ) (a : J → ℝ) (c : ℝ) : av p (fun j => a j/c) = av p a/c := by
  simp [av,mul_div_assoc',← sum_div]

theorem setTest (h : Good G w β t p x l) (P : V → Prop) :
    av p l/2-2*β-av p (fun a => max (l a-M (cut P (x a))) 0) +
      (1-t)/t*av p (fun a => Q G (x a)-β) ≤ 5*t+Q G (cut P w)/t^3 := by
  let f (i : V) : ℝ := if P i then 1 else 0
  have b := h.2.2 f (fun i => by unfold f; split <;> norm_num)
  have e (v : V → ℝ) : v*f = cut P v := by funext i; simp [f,cut,mul_ite]
  have m (a : J) : ∑ i, x a i*f i = M (cut P (x a)) := congrArg M (e _)
  simp only [test,e,m,avAdd,avSub,avDiv,avMul,ac h.1] at b ⊢
  exact b

theorem nbr (h : Good G w β t p x l) (hw : PackingGap.Prob w) (i : V) :
    (1-t)/t*av p (fun a => Q G (x a)-β) ≤ err G β t p x l i := by
  have b := setTest h (G.adj i)
  rw [Qind (cut0 _ (show 0 ≤ w from fun j => hw.1 j)) (Nind G w i),zero_div] at b
  unfold err price D
  linarith

theorem means (h : Good G w β t p x l) (hw : PackingGap.Prob w)
    (lo : ∀ v, Exchange.Half w v → β ≤ Q G v) (ht : 0 < t) (ts : t ≤ 1/4) :
    av p (fun a => Q G (x a)-β) ≤ 10*t^2 ∧ av w (err G β t p x l) < 10*t ∧
    ∀ i, 0 ≤ err G β t p x l i := by
  let d := av p (fun a => Q G (x a)-β)
  let g := av p (fun a => gap G w (x a) (l a))
  have dn : 0 ≤ d := sum_nonneg fun a _ => mul_nonneg (h.1.1 a) (sub_nonneg.mpr (lo _ (h.2.1 a).1))
  have eq : av w (err G β t p x l) = g-2*d+5*t := by
    change av w (fun i => av p (fun a => price G (x a) (l a) i) - av p l/2 + 2*β+5*t) = _
    rw [avAdd,avAdd,avSub,ac hw,ac hw,ac hw,← flip p w (fun a => price G (x a) (l a))]
    simp only [g,d,gap,avAdd,avSub,avMul,avDiv,ac h.1]
    ring
  have m := avg_le hw (nbr h hw)
  rw [ac hw,eq] at m
  have r := avg_le h.1 (fun a => descent hw (h.2.1 a).1 (h.2.1 a).2 lo
    (by positivity : 0 ≤ 4*t) (by linarith))
  rw [avMul,avAdd,ac h.1] at r
  change 4*t*g ≤ d+_ at r
  have a := mul_le_mul_of_nonneg_left m ht.le
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'] at a
  change (1-t)*d ≤ _ at a
  have bound : d ≤ 8*t^2 := by nlinarith [mul_nonneg ht.le dn]
  refine ⟨by change d ≤ _; nlinarith,?_,fun i => le_trans ?_ (nbr h hw i)⟩
  · rw [eq]
    have : g ≤ 3*t := (mul_le_mul_iff_right₀ ht).mp (by linarith)
    linarith
  exact mul_nonneg (div_nonneg (by linarith) ht.le) dn

end Pressure
