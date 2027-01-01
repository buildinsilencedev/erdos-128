import FiniteLP
import Corners
import B.Rectangle
import A.Reserve
noncomputable section
namespace Checkpoint
open AstraA Finset Classical
variable {V : Type*} [Fintype V] {G : Graph V} {w : V → ℝ} {α : ℝ}
def matrix (G : Graph V) (i j : V) : ℝ := if G.adj i j then 1 else 0
omit [Fintype V] in
theorem ms (G : Graph V) (i j : V) : matrix G i j = matrix G j i := by
  simp [matrix,show G.adj i j ↔ G.adj j i from ⟨G.symm,G.symm⟩]
omit [Fintype V] in
theorem md (G : Graph V) (i : V) : matrix G i i = 0 :=
  ite_eq_right (fun e => G.free e e e)
omit [Fintype V] in
theorem mn (G : Graph V) (i j : V) : 0 ≤ matrix G i j := by
  unfold matrix
  split <;> norm_num

theorem eqCost (G : Graph V) (s : V → ℝ) : Exchange.Q (matrix G) s = Q G s := by
  simp [Exchange.Q,Exchange.B,Exchange.dot,Exchange.deg,matrix,Q,E,D,M,cut,ite_mul]

def Saturated (G : Graph V) := ∀ i j, i ≠ j → ¬ G.adj i j → ∃ k, G.adj i k ∧ G.adj j k
def Proper (G : Graph V) :=
  ∀ u, 0 ≤ u → (∃ i, u i = 0) → Has G u (M u/2) (M u^2/50)
theorem subweights (p : Proper G) (w : V → ℝ) : Hered G w := by
  rintro x hx _ ⟨i,hi,_⟩
  exact p x hx ⟨i,hi⟩

def Profiles (G : Graph V) (w : V → ℝ) :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ f : V → ℝ,
    (∀ i, |f i - w i/2| ≤ θ*w i/8) → ∑ i, f i = 1/2 →
    ∃ P : V → V → ℝ, (∀ i j, (1-θ)*Astra.edge G w i j/8 ≤ P i j ∧ P i j ≤ 50*Astra.edge G w i j) ∧
      (∀ i, ∑ j, P i j = f i) ∧ (∀ j, ∑ i, P i j = w j - f j)
def Expands (G : Graph V) (w : V → ℝ) (α : ℝ) :=
  ∀ x, 0 ≤ x → x ≤ w → Ind G x → 0 < M x → (∀ i, 0 < x i → x i = w i) →
    3/(5*α)*M x < M (cut (Near G x) w)
def Gate (G : Graph V) (w : V → ℝ) :=
  ∃ s, Exchange.Half w s ∧ (Exchange.free w s).card ≤ 1 ∧
    (∀ u, Exchange.Half w u → Q G s ≤ Q G u) ∧
    ∃ z : Exchange.Vec (Exchange.Column (matrix G) s (w-s)),
      Exchange.Pack (matrix G) s (w-s) z Exchange.ca Exchange.cb ∧
      Exchange.B (matrix G) s w - 2/25 ≤ Exchange.gain (matrix G) z Exchange.ca Exchange.cb

theorem sound (hm : M w = 1) (g : Gate G w) : Has G w (1/2) (1/50) := by
  obtain ⟨s,hs,_,opt,z,p,h⟩ := g
  have q := Exchange.gate_min (ms G) (md G) (mn G) hm hs
    (fun u hu => by rw [eqCost,eqCost]; exact opt u hu) p h
  rw [eqCost] at q
  exact ⟨s,fun i => (hs.1 i).1,fun i => (hs.1 i).2,hs.2,q⟩

/-- Open statement. No strict failure appears in the antecedent. -/
def ConjecturedStep (G : Graph V) :=
  Saturated G → Proper G → ∀ (w : V → ℝ), (∀ i, 0 < w i) → M w = 1 →
  ∀ α, MaxI G w α → 4/25 < α → α < 2/5 → Profiles G w → Expands G w α → Gate G w

theorem obstruction (hw : ∀ i, 0 < w i) (hm : M w = 1) (hh : Hered G w)
    (hf : Fail G w) (ha : MaxI G w α) :
    4/25 < α ∧ α < 2/5 ∧ Profiles G w ∧ Expands G w α ∧ ¬ Gate G w := by
  have hw0 : 0 ≤ w := fun i => (hw i).le
  have b := bounds ha hm hw0 hf
  exact ⟨b.1,b.2,fun _ lo hi => Astra.boundedTransport hw hm hh hf lo hi,
    fun _ => expansion ha hm hw0 hf hh,fun g => hf (sound hm g)⟩

theorem conditional (step : ConjecturedStep G) (sat : Saturated G) (proper : Proper G)
    (hw : ∀ i, 0 < w i) (hm : M w = 1) : Has G w (1/2) (1/50) := by
  by_contra hf
  obtain ⟨a,ha⟩ := existsMaxI G (w:=w) (fun i => (hw i).le)
  obtain ⟨l,u,p,e,g⟩ := obstruction hw hm (subweights proper w) hf ha
  exact g (step sat proper w hw hm a ha l u p e)

end Checkpoint
