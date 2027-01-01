import Projection
import Rows
import Scaling
import Gate
noncomputable section
namespace BlockGate
open Finset Classical Exchange Checkpoint PackingGap
variable {V I : Type} [Fintype V] [Fintype I]

def pull (G : AstraA.Graph V) (f : I → V) : AstraA.Graph I where
  adj i j := G.adj (f i) (f j)
  symm := G.symm
  free := G.free

theorem replicateFailure (G : AstraA.Graph V) (w : V → ℝ) (k d : ℕ)
    (dp : 0 < d) (a : V → ℕ) (eq : ∀ i, (a i : ℝ)=(d : ℝ)*w i)
    (total : ∑ i,w i=2*(k : ℝ))
    (bad : ∀ s, Box w s → (∑ i,s i)=(k : ℝ) → (2*(k : ℝ))^2/50 < Q (matrix G) s) :
    ∃ (T : Type) (_ : Fintype T) (H : AstraA.Graph T), Fintype.card T=2*(d*k) ∧
      ∀ S : Finset T, S.card=Fintype.card T/2 → Fintype.card T^2/50 < edges H S := by
  let T := Σ i, Fin (a i)
  let f : T → V := fun t => t.1
  let H := pull G f
  have sz : Fintype.card T=2*(d*k) := by
    have c : (∑ i,(a i : ℝ))=2*((d : ℝ)*k) := by
      simp only [eq,←mul_sum,total]; ring
    have u : ∑ i,a i=2*(d*k) := by exact_mod_cast c
    simpa [T,Fintype.card_sigma] using u
  refine ⟨T,inferInstance,H,sz,?_⟩
  intro S h
  have p : (0 : ℝ)<d := by exact_mod_cast dp
  have cap : countVia f (fun _ => 1)=fun i => (d : ℝ)*w i := by
    funext v
    rw [←eq]
    unfold countVia
    rw [Fintype.sum_sigma]
    simp [f]
  let y := countVia f (mark S)
  have b : Box (fun i => (d : ℝ)*w i) y := by
    rw [←cap]
    exact pushBox f _ _ (fun i => by unfold mark; split <;> simp)
  have sm : S.card=d*k := by rw [sz] at h; omega
  have t : (∑ i,y i)=(d : ℝ)*k := by
    unfold y
    rw [pushMass,massMark,sm,Nat.cast_mul]
  have z := bad (fun i => y i/d) (fun i => ⟨div_nonneg (b i).1 p.le,
    (div_le_iff₀ p).mpr (by rw [mul_comm]; exact (b i).2)⟩)
    (by rw [←sum_div,t,mul_div_cancel_left₀ _ p.ne'])
  have e : (edges H S : ℝ)=(d : ℝ)^2*Q (matrix G) (fun i => y i/d) := by
    rw [←dilation]
    have u : (fun i => (d : ℝ)*(y i/d))=y := funext fun i => mul_div_cancel₀ _ p.ne'
    rw [u]
    unfold y
    rw [pushEnergy]
    exact (eqCost H (mark S) |>.trans (edge_identity H S)).symm
  have q : (Fintype.card T : ℝ)^2 < (edges H S : ℝ)*50 := by
    rw [sz,e]
    push_cast
    linarith only [mul_lt_mul_of_pos_left z (pow_pos p 2)]
  have q' : Fintype.card T^2 < edges H S*50 := by exact_mod_cast q
  exact lt_of_not_ge fun le => (not_le.mpr q') ((Nat.le_div_iff_mul_le (by decide : 0<50)).mp le)

def joined (G : AstraA.Graph V) (R : I → Finset V) (ok : ∀ i,stable G (R i)) :
    AstraA.Graph (V ⊕ I) where
  adj := Sum.elim (fun v => Sum.elim (G.adj v) (fun i => v ∈ R i))
    (fun i => Sum.elim (fun v => v ∈ R i) (fun _ => False))
  symm := by
    rintro (i|i) (j|j) h
    · exact G.symm h
    all_goals exact h
  free := by
    rintro (i|i) (j|j) (k|k) h t e
    · exact G.free h t e
    · exact ok k i t j e h
    · exact ok j i h k e t
    · exact e
    · exact ok i j h k t e
    · exact t
    · exact h
    · exact h

theorem rationalBlock (G : AstraA.Graph V) (R : I → Finset V) (ok : ∀ i,stable G (R i))
    (k m d : ℕ) (dp : 0 < d) (size : Fintype.card V+m=2*k)
    (x : I → ℝ) (mass : ∑ i,x i=(m : ℝ)) (a : I → ℕ) (eq : ∀ i, (a i : ℝ)=(d : ℝ)*x i)
    (bad : ∀ s z, Box (fun _ => 1) s → feasible x z ((k : ℝ)-∑ i,s i) →
      (2*(k : ℝ))^2/50 < cost (matrix G) (loadRow R z) s) :
    ∃ (T : Type) (_ : Fintype T) (H : AstraA.Graph T), Fintype.card T=2*(d*k) ∧
      ∀ S : Finset T, S.card=Fintype.card T/2 → Fintype.card T^2/50 < edges H S := by
  refine replicateFailure (joined G R ok) (Sum.elim (fun _ => 1) x) k d dp
    (Sum.elim (fun _ => d) a) ?_ ?_ ?_
  · rintro (v|i)
    · simp
    exact eq i
  · simp [Fintype.sum_sum_type,mass]
    exact_mod_cast size
  intro y b u
  rw [Fintype.sum_sum_type] at u
  have e : matrix (joined G R ok)=extend (matrix G) R := by
    funext i j
    cases i <;> cases j <;> simp [matrix,joined,extend,mark] <;> split_ifs <;> simp_all only [ite_true,ite_false]
  have f : y=Sum.elim (fun v => y (.inl v)) (fun i => y (.inr i)) := by
    funext i; cases i <;> rfl
  rw [e,f,extendCost]
  exact bad _ _ (fun v => b (.inl v)) ⟨fun i => b (.inr i),by linarith⟩

end BlockGate
