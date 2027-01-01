import Cuts
noncomputable section
namespace Pressure
open Finset AstraA Classical
variable {V J : Type} [Fintype V] [Fintype J] {G : Graph V} {w u s : V → ℝ} {t β : ℝ}

theorem sequence (ne : Slots.Values.Nonempty) (hb : 1/50 < Slots.B) (ht : 0 < t)
    (ts : t ≤ 1/4) :
    ∃ (U : Type) (_ : Fintype U) (H : Graph U) (v : U → ℝ) (L : (U → ℝ) → ℝ) (b : ℝ),
      PackingGap.Base H v ∧ PackingGap.Upper H v L ∧ PackingGap.d H v L ≤ t ∧
      Slots.Domain H (v,b) ∧ (∃ s, PackingGap.Corner H v s ∧ Q H s = b) ∧
      Slots.B-b ≤ t^2 ∧
      ∃ (S : Type) (_ : Fintype S) (p : S → ℝ) (x : S → U → ℝ) (l : S → ℝ),
        Good H v b t p x l ∧ av p (fun a => Q H (x a)-b) ≤ 10*t^2 ∧
        av v (err H b t p x l) < 10*t ∧ ∀ i, 0 ≤ err H b t p x l i := by
  obtain ⟨δ,pos,small,U,inst,H,v,L,base,upper,ins,low⟩ :=
    Slots.sequence ne hb (t/2) (by positivity)
  have hv : PackingGap.Prob v := ⟨fun i => (base.2.1 i).le,base.2.2.1⟩
  obtain ⟨s,hs,fr,opt⟩ := Exchange.attained (Checkpoint.ms H) (Checkpoint.md H)
    (Checkpoint.mn H) hv.1 hv.2
  simp only [Checkpoint.eqCost] at opt
  have corner : PackingGap.Corner H v s := ⟨hs,fr,opt⟩
  have dom : Slots.Domain H (v,Q H s) :=
    ⟨fun i => hv.1 i,hv.2,negQ H (show 0 ≤ s from fun i => (hs.1 i).1),opt⟩
  have a : δ^2 ≤ δ := by nlinarith
  have z : Slots.B-Q H s ≤ t^2 := by
    nlinarith [low s corner,mul_le_mul_of_nonneg_right a pos.le]
  exact ⟨U,inst,H,v,L,Q H s,base,upper,by linarith [(PackingGap.game_estimate hv pos ins).2],
    dom,⟨s,corner,rfl⟩,z,pressure dom ht ts z⟩

end Pressure
