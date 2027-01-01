import Profile
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

def blow (G : Graph V) (m : ℕ) : Graph (V × Fin m) where
  adj i j := G.adj i.1 j.1
  symm := fun h => G.symm h
  free := fun h a b => G.free h a b
variable {m : ℕ}
def agg (u : V × Fin m → ℝ) (i : V) := ∑ j, u (i,j)
theorem field (G : Graph V) (u : V × Fin m → ℝ) (i : V × Fin m) :
    D (blow G m) u i = D G (agg u) i.1 := by
  unfold D M
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases h : G.adj i.1 j
  · have e (k : Fin m) : (blow G m).adj i (j,k) := h
    simp [cut,e,h,agg]
  have e (k : Fin m) : ¬ (blow G m).adj i (j,k) := h
  simp [cut,e,h]
theorem cost (G : Graph V) (u : V × Fin m → ℝ) :
    Q (blow G m) u = Q G (agg u) := by
  simp only [Q,E,field,Fintype.sum_prod_type,agg,sum_mul]
theorem law (G : Graph V) (hw : PackingGap.Prob w)
    (ht : 0 < t) (ts : t ≤ 1/4) (gap : Slots.B-β ≤ t^2) (be : β ≤ 1/8) :
    ∃ (S : Type) (_ : Fintype S) (p : S → ℝ) (x : S → V → ℝ) (l : S → ℝ),
      PackingGap.Prob p ∧ (∀ a, Exchange.Half w (x a) ∧ Low w (D G (x a)) (l a)) ∧
      ∀ f : V → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
        av p (fun a => test G β t (x a) (l a) f) ≤ 5*t+Q G (w*f)/t^3 := by
  let m := ⌈9/t^2⌉₊
  let k := ⌈1/t^2⌉₊
  have tp := sq_pos_of_pos ht
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity : 0 < 9/t^2) (Nat.le_ceil _)
  have hk : 1 ≤ (k:ℝ)*t^2 := (div_le_iff₀ tp).mp (Nat.le_ceil _)
  have ku : (k:ℝ)*t^2 ≤ 1+t^2 := by
    have a : (k:ℝ) < 1/t^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ tp).mp (show (k:ℝ)-1 < 1/t^2 by linarith)]
  let W (i : V × Fin m) := w i.1 / m
  have aw (i : V) : agg W i = w i := by simp [agg,W]; field_simp
  have hp : PackingGap.Prob W := ⟨fun i => div_nonneg (hw.1 _) mp.le,by
    rw [Fintype.sum_prod_type]
    change ∑ i, agg W i = 1
    simp only [aw,hw.2]⟩
  obtain ⟨S,_,p,y,l,pr,hy,ha⟩ := indicator (blow G m) hp ht ts gap be k hk ku
  have size (j : S) : ∑ i, (y j i)^2 ≤ t^2/9 := by
    have a (i : V × Fin m) : y j i ≤ t^2/9 := by
      apply ((hy j).1.1 i).2.trans
      have e := (single_le_sum (f:=w) (fun i _ => hw.1 i) (mem_univ i.1)).trans hw.2.le
      unfold W
      rw [div_le_iff₀ mp]
      linarith [(div_le_iff₀ tp).mp (show 9/t^2 ≤ (m:ℝ) from Nat.le_ceil _)]
    apply le_trans (sum_le_sum (s:=univ) fun i _ =>
      show (y j i)^2 ≤ y j i*(t^2/9) by rw [sq]; exact mul_le_mul_of_nonneg_left (a i) ((hy j).1.1 i).1)
    rw [← sum_mul,(hy j).1.2]
    linarith
  refine ⟨S,inferInstance,p,fun j => agg (y j),l,pr,?_,?_⟩
  · intro j
    obtain ⟨⟨box,mass⟩,low⟩ := hy j
    have eq (a : ℝ) : M (cut (fun i => D (blow G m) (y j) i ≤ a) W) =
        M (cut (fun i => D G (agg (y j)) i ≤ a) w) := by
      unfold M
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      by_cases h : D G (agg (y j)) i ≤ a
      · simp only [cut,field,h,ite_true]; exact aw i
      simp [cut,field,h]
    simp only [Low,eq] at low
    rw [Fintype.sum_prod_type] at mass
    exact ⟨⟨fun i => ⟨sum_nonneg fun k _ => (box _).1,
      (sum_le_sum (s:=univ) (fun k _ => (box (i,k)).2)).trans_eq (aw i)⟩,mass⟩,low⟩
  · intro f hf
    have h := extend ht p y l pr size ha (fun i => f i.1) (fun i => hf _)
    have eq : agg (W*(fun i => f i.1)) = w*f := by
      funext i
      simp only [agg,Pi.mul_apply,← sum_mul]
      rw [← aw i]; rfl
    simpa only [test,cost,eq,Fintype.sum_prod_type,← sum_mul,agg] using h

end Pressure
