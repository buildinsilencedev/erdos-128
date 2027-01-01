import Close
noncomputable section
namespace BlockGate
open Finset Classical AstraA PackingGap Checkpoint
variable {V : Type} [Fintype V]

theorem rounded (G : Graph V) (B : ℝ)
    (ex : Has G (fun _ => 1/(Fintype.card V : ℝ)) (1/2) B) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      Q G (fun i => if i ∈ S then 1 else 0) ≤ (Fintype.card V : ℝ)^2*B := by
  let n : ℝ := Fintype.card V
  by_cases empty : Fintype.card V = 0
  · exact ⟨∅,by simp [empty],by simp [Q,E,empty]⟩
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.pos_of_ne_zero empty
  let u : V → ℝ := fun _ => 1/n
  obtain ⟨x,x0,xu,xm,xq⟩ := ex
  obtain ⟨s,hs,hf,q⟩ := Exchange.cheaper (ms G) (md G) (mn G)
    (w:=u) (s:=x) ⟨fun i => ⟨x0 i,xu i⟩,xm⟩
  rw [eqCost,eqCost] at q
  let S := univ.filter fun i => s i = u i
  let b : V → ℝ := fun i => if i ∈ S then 1 else 0
  let y := n • s
  have yy (i : V) : y i = n*s i := rfl
  have le : b ≤ y := by
    intro i
    rw [yy]
    by_cases a : i ∈ S
    · rw [(mem_filter.mp a).2]
      simp only [b,a,ite_true,u]
      exact le_of_eq (by field_simp)
    · simp only [b,a,ite_false]
      exact mul_nonneg hn.le (hs.1 i).1
  have hb : 0 ≤ b := by intro i; dsimp [b]; split <;> norm_num
  have bm : M b = S.card := by simp [b,M]
  have ym : M y = n/2 := by
    rw [Mscale,show M s = 1/2 from hs.2]
    ring
  have low : M (y-b) < 1 := by
    have su : M (y-b) = ∑ i ∈ Exchange.free u s, (y-b) i := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro i _ hi
      by_cases e : s i = u i
      · have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _,e⟩
        simp only [Pi.sub_apply,yy,e,b,mem,ite_true,u]
        field_simp
        ring
      · have a : i ∉ S := fun a => e (mem_filter.mp a).2
        have z : s i = 0 := le_antisymm (le_of_not_gt (fun lt =>
          hi (mem_filter.mpr ⟨mem_univ i,lt,lt_of_le_of_ne (hs.1 i).2 e⟩))) (hs.1 i).1
        simp [yy,b,a,z]
    rw [su]
    by_cases ne : (Exchange.free u s).Nonempty
    · obtain ⟨i,r⟩ := card_eq_one.mp (le_antisymm hf (card_pos.mpr ne))
      have hi := (mem_filter.mp (show i ∈ Exchange.free u s by rw [r]; simp)).2.2
      have lt : n*s i < 1 := by
        have t := (lt_div_iff₀ hn).mp (show s i < 1/n from hi)
        rwa [mul_comm]
      rw [r,sum_singleton,Pi.sub_apply,yy]
      linarith [show 0 ≤ b i from hb i]
    · simp [not_nonempty_iff_eq_empty.mp ne]
  rw [Msub,ym,bm] at low
  have top := Mmono le
  rw [bm,ym] at top
  have l : Fintype.card V < 2*S.card+2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) < 2*(S.card:ℝ)+2 by linarith)
  have h : 2*S.card ≤ Fintype.card V := by
    exact_mod_cast (show 2*(S.card:ℝ) ≤ (Fintype.card V : ℝ) by linarith)
  refine ⟨S,by omega,?_⟩
  have qle : Q G b ≤ Q G y := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum fun i _ => mul_le_mul (le i) (Dmono G le i) (D0 G hb i) (hb.trans le i)
  apply qle.trans
  rw [Qscale]
  exact mul_le_mul_of_nonneg_left (q.trans xq) (sq_nonneg n)

theorem integerGap (G : Graph V) (fail : ¬∃ S : Finset V, S.card = Fintype.card V / 2 ∧
    edges G S ≤ Fintype.card V ^ 2 / 50) (B : ℝ)
    (ex : Has G (fun _ => 1/(Fintype.card V : ℝ)) (1/2) B) :
    (Fintype.card V : ℝ)^2+1 ≤ 50*((Fintype.card V : ℝ)^2*B) := by
  obtain ⟨S,h,c⟩ := rounded G B ex
  rw [edge_identity] at c
  have z : ¬edges G S * 50 ≤ Fintype.card V ^ 2 :=
    fun t => fail ⟨S,h,(Nat.le_div_iff_mul_le (by decide : (0:ℕ)<50)).mpr t⟩
  have t : (Fintype.card V : ℝ)^2+1 ≤ (edges G S : ℝ)*50 := by
    exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge z))
  linarith

theorem amplify (n k d : ℝ) (kp : 0 < k) (big : 25*n < 4*k) (small : d ≤ k*n/2) :
    (k*n)^2/50+d/4 < k^2*((n^2+1)/50) := by
  linarith only [small,mul_lt_mul_of_pos_left big kp]

theorem sizeLower (n m e : ℝ) (np : 0 < n) (deg : 2*e ≤ n*m)
    (cost : n^2/50 < e/4) : 4*n/25 < m := by
  apply (mul_lt_mul_iff_right₀ np).mp
  linarith

end BlockGate
