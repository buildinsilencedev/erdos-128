import Separation
import Blowup
noncomputable section
namespace MomentX
open Finset Classical
variable {V : Type} [Fintype V]

open Checkpoint PackingGap BlockGate Exchange

def uniform (V : Type) [Fintype V] : V → ℝ := fun _ => 1/(Fintype.card V : ℝ)

theorem probability (p : 0 < Fintype.card V) : Law (uniform V) := by
  have h : (0:ℝ)<Fintype.card V := by exact_mod_cast p
  refine ⟨fun _ => by unfold uniform; positivity,?_⟩
  simp [uniform,nsmul_eq_mul,h.ne']

def Sharp := ∀ (V : Type) [Fintype V] (G : AstraA.Graph V)
    (p : 0 < Fintype.card V), Even (Fintype.card V) →
      test (matrix G) (uniform V) (probability p)

def IntegerClaim := ∀ (V : Type) [Fintype V] (G : AstraA.Graph V),
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ edges G S ≤ Fintype.card V^2/50

omit [Fintype V] in
theorem binary (G : AstraA.Graph V) (i j : V) : matrix G i j=0 ∨ matrix G i j=1 := by
  unfold matrix
  split <;> simp

theorem necessary (h : IntegerClaim) : Sharp := by
  intro U inst G p even
  apply (criterion _ (ms G) (binary G) (md G) _ _).mpr
  obtain ⟨S,c,e⟩ := h U G
  let n : ℝ := Fintype.card U
  have np : 0 < n := by unfold n; exact_mod_cast p
  let u := mark S
  refine ⟨fun i => (1/n)*u i,⟨fun i => ?_,?_⟩,?_⟩
  · change 0 ≤ _ ∧ _ ≤ 1/n
    by_cases a : i ∈ S <;> simp [u,mark,a,np.le]
  · unfold u
    rw [←mul_sum,massMark]
    have z : 2*S.card=Fintype.card U := by
      obtain ⟨k,hk⟩ := even
      omega
    have a : 2*(S.card : ℝ)=n := by unfold n; exact_mod_cast z
    field_simp
    linarith
  rw [dilation,eqCost]
  have ec : AstraA.Q G u=(edges G S : ℝ) := edge_identity G S
  rw [ec]
  have a : (edges G S : ℝ)*50 ≤ n^2 := by
    unfold n
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : (0:ℕ)<50)).mp e
  field_simp
  linarith

theorem sufficient (h : Sharp) : IntegerClaim := by
  intro U inst G
  by_cases z : Fintype.card U=0
  · exact ⟨∅,by simp [z],by simp [edges]⟩
  let f : U × Bool → U := Prod.fst
  let H := pull G f
  have p : 0 < Fintype.card (U × Bool) := by simp [Nat.pos_of_ne_zero z]
  have ev : Even (Fintype.card (U × Bool)) := by simp
  obtain ⟨s,b,e⟩ := (criterion _ (ms H) (binary H) (md H) _ _).mp (h _ H p ev)
  have cap : countVia f (uniform (U × Bool))=uniform U := by
    funext i
    unfold countVia
    rw [Fintype.sum_prod_type]
    simp only [f,uniform,Fintype.sum_bool,sum_add_distrib]
    simp
    ring
  have a := pushBox f _ _ b.1
  rw [cap] at a
  have c : Q (matrix G) (countVia f s) ≤ 1/50 := by
    rw [pushEnergy]
    exact e
  rw [eqCost] at c
  have ex : AstraA.Has G (uniform U) (1/2) (1/50) :=
    ⟨countVia f s,fun i => (a i).1,fun i => (a i).2,(pushMass f s).trans b.2,c⟩
  obtain ⟨S,t,u⟩ := rounded G (1/50) ex
  rw [edge_identity] at u
  refine ⟨S,t,(Nat.le_div_iff_mul_le (by decide : (0:ℕ)<50)).mpr ?_⟩
  exact_mod_cast (show (edges G S : ℝ)*50 ≤ (Fintype.card U : ℝ)^2 by linarith)

theorem equivalence : Sharp ↔ IntegerClaim := ⟨sufficient,necessary⟩

end MomentX
