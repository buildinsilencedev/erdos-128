import Family
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

variable {C : Type} [Fintype C] {z : C → ℝ} {A B O : C → V → ℝ} {R : S → V → Prop}

theorem unionList (hw : Prob w) (hp : Prob p) (upper : φ ≤ 1)
    (inc : ∀ i, φ ≤ av p (fun s => if R s i then 1 else 0)) (k : ℕ) :
    ∃ r : Fin k → S, (∀ j, 0 < p (r j)) ∧
      M (cut (fun i => ¬ ∃ j, R (r j) i) w) ≤ (1-φ)^k := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,?_⟩
    simpa [M,cut] using hw.2.le
  | succ k ih =>
    obtain ⟨r,g,h⟩ := ih
    let a := cut (fun i => ¬ ∃ j, R (r j) i) w
    have an : 0 ≤ a := cut0 _ (show 0 ≤ w from hw.1)
    obtain ⟨s,hs,v⟩ := pick hp (fun s => M (cut (R s) a))
    have gain : φ*M a ≤ M (cut (R s) a) := by
      apply le_trans _ v
      unfold M
      rw [swap,mul_sum]
      apply sum_le_sum
      intro i _
      have e (j) : cut (R j) a i = a i*(if R j i then 1 else 0) := by simp [cut,mul_ite]
      simp only [e,avMul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (inc i) (an i)
    refine ⟨Fin.cons s r,fun j => Fin.cases hs (fun j => by simpa using g j) j,?_⟩
    have e : cut (fun i => ¬ ∃ j, R ((Fin.cons s r : Fin (k+1) → S) j) i) w = a - cut (R s) a := by
      ext i
      by_cases u : R s i <;> simp [Fin.exists_fin_succ,cut,a,u]
    rw [e,Msub,pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr upper))
    change _ ≤ M a * _
    linarith

theorem retain (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) (eq : M a = M b)
    (aw : a ≤ w) (bw : b ≤ w) (P : V → Prop) :
    ∃ u v, Sub a b u v P ∧ E G a b ≤ E G u v+2*M a*M (cut (fun i => ¬P i) w) := by
  let d := min (M (cut P a)) (M (cut P b))
  have dn : 0 ≤ d := le_min (M0 (cut0 P an)) (M0 (cut0 P bn))
  obtain ⟨u,un,ua,um⟩ := thin (cut0 P an) dn (min_le_left _ _)
  obtain ⟨v,vn,vb,vm⟩ := thin (cut0 P bn) dn (min_le_right _ _)
  refine ⟨u,v,⟨un,ua,vn,vb,um.trans vm.symm⟩,?_⟩
  have rem (x : V → ℝ) (l : x ≤ w) : M x-M (cut P x) ≤ M (cut (fun i => ¬P i) w) := by
    rw [←Msub]
    apply Mmono
    intro i
    by_cases e : P i <;> simp [cut,e,l i]
  have loss : M a-d ≤ M (cut (fun i => ¬P i) w) := by
    unfold d
    rcases le_total (M (cut P a)) (M (cut P b)) with h|h
    · rw [min_eq_left h]; exact rem a aw
    rw [min_eq_right h,eq]; exact rem b bw
  have x := ua.trans (cutle P an)
  have y := vb.trans (cutle P bn)
  have m := (massBound G (sub_nonneg.mpr x) bn).2
  have n := (massBound G (sub_nonneg.mpr y) un).2
  rw [Esub,Msub,um,←eq] at m
  rw [Esub,Msub,vm,←eq,Esymm G b u,Esymm G v u] at n
  have h := Mmono x
  linarith only [m,n,mul_le_mul_of_nonneg_left loss (M0 an),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (um ▸ h : d ≤ M a))]

theorem approx (P : V → Prop) (hz : 0 ≤ z) (f : Family G w O A B)
    (budget : 2*∑ c, z c*M (A c) ≤ 1) (wn : 0 ≤ w) :
    ∃ U V', Family G w O U V' ∧ (∀ c, Sub (A c) (B c) (U c) (V' c) P) ∧
      total G z A B ≤ total G z U V'+M (cut (fun i => ¬P i) w) := by
  choose U V' ok using fun c => retain G (show 0 ≤ A c from fun i => ((f c).2.left i).1)
    (show 0 ≤ B c from fun i => ((f c).2.right i).1) (f c).2.eq
    (show A c ≤ w from fun i => ((f c).2.left i).2.trans ((f c).1.1 i).2)
    (show B c ≤ w from fun i => ((f c).2.right i).2.trans (sub_le_self _ ((f c).1.1 i).1)) P
  refine ⟨U,V',fun c => ⟨(f c).1,legal (f c).2 (ok c).1⟩,fun c => (ok c).1,?_⟩
  let d := M (cut (fun i => ¬P i) w)
  have h (c) : z c*E G (A c) (B c) ≤ z c*E G (U c) (V' c)+2*(z c*M (A c))*d := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (ok c).2 (hz c)]
  have e := sum_le_sum (s:=univ) (fun c _ => h c)
  rw [sum_add_distrib,←sum_mul,←mul_sum] at e
  exact e.trans (add_le_add le_rfl (mul_le_of_le_one_left (M0 (cut0 _ wn)) budget))

end Joint
