import Support
noncomputable section
namespace Slots
open Finset AstraA Classical
theorem sequence (ne : Values.Nonempty) (hb : 1/50 < B) : PackingGap.Sequence B := by
  intro η hp
  let δ := min (min (η/2) (1/8)) ((B-1/50)/3)
  have pd : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have ed : δ ≤ min (η/2) (1/8) := min_le_left _ _
  have d1 := ed.trans (min_le_left _ _)
  have d2 := ed.trans (min_le_right _ _)
  have d3 : δ ≤ (B-1/50)/3 := min_le_right _ _
  have d4 : δ^3 ≤ δ := by
    have t : δ^2 ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right t pd.le]
  obtain ⟨U,f,G,w,β,h,a,sat,_,opt,mass,g⟩ := near ne pd
  have gap : 1/50+δ < β := by linarith
  have b := base h opt pd gap sat
  obtain ⟨L,hl⟩ := PackingGap.upper_exists (induced G w) (w:=res w w)
    ⟨fun i => (b.2.1 i).le,b.2.2.1⟩
  refine ⟨δ,pd,by linarith,Pos w,inferInstance,induced G w,res w w,L,b,hl,
    game_law h opt (Insertion.slot_assignment a) mass hl,?_⟩
  intro x hx
  have e := lower_res h x (fun i => (hx.1.1 i).1) (fun i => (hx.1.1 i).2) hx.1.2
  linarith

theorem reduction : PackingGap.Reduction := by
  intro V inst G w hw hf
  obtain ⟨b,h,a⟩ := attained G (w:=w) (fun i => hw.1 i) hw.2
  have hb : 1/50 < b := lt_of_not_ge (fun e => hf (a.weaken e))
  have m : b ∈ Values := ⟨V,inst,G,w,h⟩
  have t : 1/50 < B := hb.trans_le (le_csSup bounded m)
  exact ⟨B,t,sequence ⟨b,m⟩ t⟩

theorem conditional {V : Type} [Fintype V] {f : ℝ → ℝ}
    (hv : PackingGap.Vanishes f) (hr : PackingGap.R f) (G : Graph V) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      PackingGap.edges G S ≤ Fintype.card V ^ 2 / 50 :=
  PackingGap.finite_conjecture reduction hv hr G

end Slots
