import Host
import Rounding
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def sym (k : V × V → ℝ) (i : V × V) := (k i+k i.swap)/2

omit [Fintype S] in
theorem symmetric (G : Graph V) (w : V → ℝ) (R : S → V → Prop)
    (k : V × V → ℝ) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (η : ℝ) :
    (∀ i, 0 ≤ sym k i ∧ sym k i ≤ 1) ∧ (∀ i, sym k i = sym k i.swap) ∧
    score (edge G w) (both R) η (sym k) = score (edge G w) (both R) η k := by
  refine ⟨fun i => by unfold sym; constructor <;> linarith [(hk i).1,(hk i).2,(hk i.swap).1,(hk i.swap).2],
    fun i => by simp [sym,add_comm],?_⟩
  ext s
  let f := fun i => edge G w i*k i*(both R s i-η)
  have e : (∑ i, f (Prod.swap i)) = ∑ i, f i := Equiv.sum_comp (Equiv.prodComm V V) f
  have z (i : V × V) : edge G w i*sym k i*(both R s i-η) = (f i+f i.swap)/2 := by
    have h : edge G w i.swap = edge G w i := by
      simp only [edge,Prod.fst_swap,Prod.snd_swap,show G.adj i.2 i.1 ↔ G.adj i.1 i.2 from
        ⟨fun h => G.symm h,fun h => G.symm h⟩,mul_comm (w i.2)]
    have u : both R s i.swap = both R s i := by simp [both,and_comm]
    simp only [f,h,u,sym]
    ring
  unfold score
  simp only [z,←sum_div,sum_add_distrib,e]
  change ((∑ i, f i)+(∑ i, f i))/2 = ∑ i, f i
  ring

theorem binaryResponse (he : Even (Fintype.card V)) (hn : 0 < (Fintype.card V:ℝ))
    (hw : w = fun _ => 1/(Fintype.card V:ℝ))
    (A : V → V → ℝ) (asy : ∀ i j, A i j = A j i) (ad : ∀ i, A i i = 0)
    (an : ∀ i j, 0 ≤ A i j) (hs : Exchange.Half w s) :
    ∃ R : V → Prop, Exchange.Half w (cut R w) ∧ Exchange.Q A (cut R w) ≤ Exchange.Q A s := by
  subst w
  obtain ⟨y,hy,fr,c⟩ := Exchange.cheaper asy ad an hs
  obtain ⟨R,e⟩ := integral he hn hy fr
  exact ⟨R,e ▸ hy,e ▸ c⟩

end Joint
