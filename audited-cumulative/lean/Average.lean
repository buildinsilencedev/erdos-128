import Greedy
noncomputable section
namespace PivotIX
open Finset Classical
variable {V I : Type} [Fintype V] [Fintype I]

def avg (g : V → I) (s : V → ℝ) (i : I) :=
  (∑ v with g v=i,s v)/((univ.filter fun v => g v=i).card : ℝ)
def proj (g : V → I) (s : V → ℝ) (v : V) := avg g s (g v)
def err (s y : V → ℝ) := ∑ v,(s v-y v)^2

theorem orth (g : V → I) (s : V → ℝ) (f : I → ℝ) :
    (∑ v,(s v-proj g s v)*f (g v))=0 := by
  rw [←sum_fiberwise univ g]
  apply sum_eq_zero
  intro i _
  let A := univ.filter fun v => g v=i
  have e : ∑ v ∈ A,(s v-proj g s v)*f (g v)=∑ v ∈ A,(s v-avg g s i)*f i :=
    sum_congr rfl fun v h => by simp [proj,(mem_filter.mp h).2]
  rw [e,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
  by_cases a : A.Nonempty
  · have p : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr a).ne'
    unfold avg
    rw [mul_div_cancel₀ _ p,sub_self,zero_mul]
  simp [not_nonempty_iff_eq_empty.mp a]

theorem quota (g : V → I) (s : V → ℝ) : ∑ v,proj g s v=∑ v,s v := by
  have h := orth g s (fun _ => 1)
  simp only [mul_one,sum_sub_distrib] at h
  linarith

theorem best (g : V → I) (s : V → ℝ) (f : I → ℝ) :
    err s (proj g s) ≤ err s (fun v => f (g v)) := by
  have a := orth g s (fun i => avg g s i-f i)
  have b (v : V) : (s v-proj g s v)^2+2*((s v-proj g s v)*(avg g s (g v)-f (g v))) ≤
      (s v-f (g v))^2 := by
    unfold proj
    nlinarith [sq_nonneg (avg g s (g v)-f (g v))]
  have t := sum_le_sum (s:=univ) fun i _ => b i
  rw [sum_add_distrib,←mul_sum,a] at t
  simpa [err] using t

omit [Fintype I] in
theorem boxAvg (g : V → I) (s : V → ℝ) (box : ∀ i,0 ≤ s i ∧ s i ≤ 1) (i : I) :
    0 ≤ avg g s i ∧ avg g s i ≤ 1 := by
  unfold avg
  let A := univ.filter fun v => g v=i
  refine ⟨div_nonneg (sum_nonneg fun v _ => (box v).1) (by positivity),?_⟩
  by_cases a : A.Nonempty
  · have p : (0 : ℝ)<A.card := by exact_mod_cast card_pos.mpr a
    apply (div_le_iff₀ p).mpr
    simpa [A] using sum_le_sum (s:=A) fun v _ => (box v).2
  have h : (univ.filter fun v => g v=i)=∅ := not_nonempty_iff_eq_empty.mp a
  simp [h]

def bits (N : I → V → Prop) (S : Finset I) (v : V) := S.filter fun i => N i v
def energy (N : I → V → Prop) (s : V → ℝ) (S : Finset I) := err s (proj (bits N S) s)
def corr (s y : V → ℝ) (F : V → Prop) := ∑ v, (s v-y v)*(if F v then 1 else 0)

theorem gain (N : I → V → Prop) (S : Finset I) (s : V → ℝ) (i : I) (u : ℝ) :
    energy N s (insert i S) ≤ energy N s S -
      2*u*corr s (proj (bits N S) s) (N i)+(Fintype.card V : ℝ)*(u^2/4) := by
  let y := proj (bits N S) s
  let z := fun v => y v+u*((if N i v then (1:ℝ) else 0)-1/2)
  let f := fun T : Finset I => avg (bits N S) s (T ∩ S)+u*((if i ∈ T then (1:ℝ) else 0)-1/2)
  have eq : (fun v => f (bits N (insert i S) v))=z := by
    funext v
    have e : bits N (insert i S) v ∩ S = bits N S v := by
      ext j
      simp [bits]
      tauto
    simp [f,e,z,y,proj,show i ∈ bits N (insert i S) v ↔ N i v by simp [bits]]
  have b := best (bits N (insert i S)) s f
  rw [eq] at b
  apply b.trans
  have id (v) : (s v-z v)^2=(s v-y v)^2-2*u*((s v-y v)*(if N i v then 1 else 0))+
      u*(s v-y v)+u^2/4 := by unfold z; split <;> ring
  unfold err
  simp only [id,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  unfold y
  rw [quota]
  simp [energy,err,corr]

theorem refineBound (N : I → V → Prop) (S : Finset I) (s : V → ℝ)
    (b : ∀ i,0 ≤ s i ∧ s i ≤ 1) (k : ℕ) (a : ℝ) (p : 0 < a)
    (sq : (k+1 : ℝ)*a^2=1) :
    ∃ T, S ⊆ T ∧ T.card ≤ S.card+k ∧
      ∀ i, |corr s (proj (bits N T) s) (N i)| ≤ Fintype.card V*a/4 := by
  apply greedy (energy N s) _ ((Fintype.card V : ℝ)*a^2/4)
  · intro T
    exact sum_nonneg fun v _ => sq_nonneg _
  · intro T h
    push Not at h
    obtain ⟨i,u⟩ := h
    refine ⟨i,?_⟩
    rcases lt_abs.mp u with z|z
    · linarith only [gain N T s i a,mul_lt_mul_of_pos_left z p]
    · linarith only [gain N T s i (-a),mul_lt_mul_of_pos_left z p]
  have t := best (bits N S) s (fun _ => 1/2)
  have e := sum_le_sum (s:=univ) (fun v _ => show (s v-1/2)^2 ≤ 1/4 by
    nlinarith [(b v).1,(b v).2])
  rw [sum_const,nsmul_eq_mul,card_univ] at e
  unfold energy
  apply t.trans
  unfold err
  linarith only [e,congrArg (fun z => (Fintype.card V : ℝ)*z) sq]

omit [Fintype I] [Fintype V] in
theorem independentBits (N : I → V → Prop) (S : Finset I) (v w : V)
    (same : bits N S v=bits N S w) (nonzero : (bits N S v).Nonempty) :
    ∃ i, N i v ∧ N i w := by
  obtain ⟨i,h⟩ := nonzero
  exact ⟨i,(mem_filter.mp h).2,(mem_filter.mp (same ▸ h : i ∈ bits N S w)).2⟩

end PivotIX
