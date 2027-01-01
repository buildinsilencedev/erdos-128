import Marked
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

open Hist
variable {K : ℕ} {x : S → V → ℝ} {l : S → ℝ} {u : ℝ}

theorem pay {m : ℝ} (hs : Exchange.Half w s) (leg : Exchange.Legal (matrix G) s (w-s) a b)
    (low : ∀ y, Exchange.Half w y → Q G s ≤ Q G y+u^2) (un : 0 ≤ u) :
    Exchange.B (matrix G) a b ≤ Exchange.dot (a+b) (radius G s m)+M a*u := by
  have an : 0 ≤ a := fun i => (leg.left i).1
  have bn : 0 ≤ b := fun i => (leg.right i).1
  rcases le_total u (M a) with h|h
  · have e := Exchange.raw (ms G) leg.ia leg.ib s
    rw [eqCost,eqCost] at e
    linarith only [chargeBound (l:=m) leg,e,low _ (Exchange.feasible hs leg),
      mul_le_mul_of_nonneg_right h un]
  have r : 0 ≤ Exchange.dot (a+b) (radius G s m) :=
    sum_nonneg fun i _ => mul_nonneg (add_nonneg (an i) (bn i)) (abs_nonneg _)
  have z : Exchange.B (matrix G) a b = E G a b := by
    simp [Exchange.B,Exchange.dot,Exchange.deg,matrix,E,D,M,cut,ite_mul]
  rw [z]
  have q : M a = M b := leg.eq
  linarith only [r,(massBound G an bn).2,mul_le_mul_of_nonneg_left (q ▸ h : M b ≤ u) (M0 an)]

omit [Fintype S] in
theorem schedule (hw : Prob w) (hk : 0 < K) (un : 0 ≤ u)
    (hs : ∀ s, Exchange.Half w (x s)) (hl : ∀ s, 0 ≤ l s ∧ l s ≤ 1/2)
    (low : ∀ s y, Exchange.Half w y → Q G (x s) ≤ Q G y+u^2)
    (room : ∀ s, 2/25+η/12+mesh K+u/2+2*linearGap G w (x s) (l s) ≤ 4*Q G (x s)) :
    Saves G w (fun s => radius G (x s) (l s)) x K η := by
  have hd : 0 ≤ mesh K := by unfold mesh; positivity
  let d := fun j : Fin (K+1) => mesh K + if j=0 then u/2 else 0
  have err (s : S) (i : V) : let r := radius G (x s) (l s) i; r+u/2 ≤ level (mesh K) d r ∧ level (mesh K) d r ≤ r+mesh K+u/2 := by
    let r := radius G (x s) (l s) i
    have rn : 0 ≤ r := abs_nonneg _
    have deg : 0 ≤ Exchange.deg (matrix G) (x s) i ∧ Exchange.deg (matrix G) (x s) i ≤ 1/2 := by
      simp only [show Exchange.deg (matrix G) (x s) i = D G (x s) i by
        simp [Exchange.deg,matrix,D,M,cut,ite_mul]]
      have xn : 0 ≤ x s := fun i => ((hs s).1 i).1
      exact ⟨D0 _ xn _,(Dle _ xn _).trans (hs s).2.le⟩
    have rh : r ≤ 1/2 := abs_le.mpr ⟨by linarith [(hl s).2],by linarith [(hl s).1]⟩
    have v := staircase (K+1) _ _ hd rn
    have eq : (K:ℝ)*mesh K = 1/2 := by unfold mesh; field_simp
    rw [Nat.cast_succ,add_mul,one_mul,eq,min_eq_right (by linarith)] at v
    have e : level (mesh K) d r = level (mesh K) (fun _ : Fin (K+1) => mesh K) r+u/2 := by
      unfold level
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp [d,rn]
      ring
    exact ⟨(add_le_add v.1 le_rfl).trans e.ge,e.le.trans (add_le_add v.2 le_rfl)⟩
  refine ⟨d,fun i => add_nonneg hd (by split <;> positivity),?_,?_⟩
  · intro s a b leg
    apply (pay (m:=l s) (hs s) leg (low s) un).trans
    have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (err s i).1
      (add_nonneg (leg.left i).1 (leg.right i).1))
    simp only [mul_add,sum_add_distrib,←sum_mul,leg.eq] at z
    simp only [Exchange.dot,Function.comp_apply,Pi.add_apply,M,leg.eq]
    linarith only [z]
  intro s
  have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (err s i).2 (hw.1 i))
  simp only [mul_add,sum_add_distrib,←sum_mul,hw.2,one_mul] at z
  apply z.trans
  change Exchange.dot w (radius G (x s) (l s))+mesh K+u/2 ≤ _
  rw [cost hw]
  linarith [room s]

theorem cornerMark (hw : Prob w) {L : (V → ℝ) → ℝ} (hl : Upper G w L) (hs : Corner G w s) :
    (0 ≤ L s ∧ L s ≤ 1/2) ∧ linearGap G w s (L s) = 0 := by
  have sn : 0 ≤ s := fun i => (hs.1.1 i).1
  obtain ⟨i,_,e⟩ := (hl s hs).1
  refine ⟨⟨e ▸ D0 G sn i,by rw [←e]; exact (Dle G sn i).trans hs.1.2.le⟩,?_⟩
  have h := cost hw G s (L s)
  change Exchange.dot w (rad G L s) = _ at h
  rw [supply hw hl hs] at h
  linarith

theorem noPool (hw : Prob w) (hk : 0 < K) (hd : mesh K ≤ t) (ep : 0 < η)
    (tp : 0 < t) (ts : t ≤ u) (sq : u^2 = t) (small : u ≤ η/200)
    (hs : ∀ s, Exchange.Half w (x s)) (hl : ∀ s, 0 ≤ l s ∧ l s ≤ 1/2)
    (low : ∀ y, Exchange.Half w y → β ≤ Q G y)
    (high : ∀ s, Q G (x s) ≤ β+3*t)
    (vol : 1/50+η/30 ≤ β)
    (gapBound : ∀ s, linearGap G w (x s) (l s) ≤ 2*u) :
    ¬ Pool G w (fun s => radius G (x s) (l s)) x K (η/24) := by
  intro h
  apply exclude ep h
  apply schedule (u:=2*u) hw hk (by linarith) hs hl
  · intro s y hy
    rw [mul_pow,sq]
    linarith [high s,low y hy]
  intro s
  linarith [gapBound s,low _ (hs s)]

end Joint
