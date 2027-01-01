import Restrict
noncomputable section
namespace Joint
open Finset Classical AstraA Pressure PackingGap Checkpoint
variable {V I S J : Type} [Fintype V] [Fintype I] [Fintype S] [Fintype J]
variable {G : Graph V} {w s a b : V → ℝ} {p : S → ℝ} {η t θ φ β : ℝ}

def Y (G : Graph V) (a b : V → ℝ) (R : V → Prop) := E G (cut R a) (cut R b)

theorem side (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) (eq : M a = M b)
    (R T : V → Prop) (h : M (cut R a) ≤ M (cut R b)) :
    ∃ u v, Sub a b u v (fun i => R i ∨ T i) ∧
      Y G a b R * M (cut T a) ≤ E G u v * M a := by
  let U i := R i ∨ T i
  have inc : cut R a ≤ cut U a := monoCut an fun _ e => Or.inl e
  obtain ⟨u,v,un,ua,vn,vb,uv,nn,e⟩ := orient G (cut0 R an) (cut0 R bn)
    inc (monoCut bn (q:=U) fun _ z => Or.inl z) h
  refine ⟨u,v,⟨un,ua,vn,vb,uv⟩,?_⟩
  have bq := (Mmono (cutle R bn)).trans eq.ge
  have tq := Mmono (cutle T an)
  have yn := (massBound G (cut0 R an) (cut0 R bn)).1
  by_cases z : M (cut R b) = 0
  · have zero := (massBound G (cut0 R an) (cut0 R bn)).2
    rw [z,mul_zero] at zero
    rw [Y,le_antisymm zero yn,zero_mul]
    exact mul_nonneg nn (M0 an)
  apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (M0 (cut0 R bn)) (Ne.symm z))).mp
  have le : M (cut T a)*M (cut R b) ≤ min (M (cut U a)) (M (cut R b))*M a := by
    rcases le_total (M (cut U a)) (M (cut R b)) with l|l
    · rw [min_eq_left l]
      exact mul_le_mul (Mmono (monoCut an fun _ e => Or.inr e)) bq
        (M0 (cut0 R bn)) (M0 (cut0 U an))
    rw [min_eq_right l,mul_comm (M (cut R b))]
    exact mul_le_mul_of_nonneg_right tq (M0 (cut0 R bn))
  unfold Y
  linarith only [mul_le_mul_of_nonneg_left le yn,mul_le_mul_of_nonneg_right e (M0 an)]

theorem tags (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) (eq : M a = M b)
    (R : V → Prop) :
    ∃ d, (d=a ∨ d=b) ∧ Y G a b R ≤ M (cut R d)*M a ∧
      ∀ T : V → Prop, ∃ u v, Sub a b u v (fun i => R i ∨ T i) ∧
        Y G a b R * M (cut T d) ≤ E G u v * M a := by
  rcases le_total (M (cut R a)) (M (cut R b)) with h|h
  · refine ⟨a,Or.inl rfl,?_,fun T => side G an bn eq R T h⟩
    exact (massBound G (cut0 R an) (cut0 R bn)).2.trans
      (mul_le_mul_of_nonneg_left ((Mmono (cutle R bn)).trans eq.ge) (M0 (cut0 R an)))
  have e : Y G a b R = Y G b a R := Esymm G _ _
  rw [e]
  refine ⟨b,Or.inr rfl,(massBound G (cut0 R bn) (cut0 R an)).2.trans
    (mul_le_mul_of_nonneg_left (Mmono (cutle R an)) (M0 (cut0 R bn))),fun T => ?_⟩
  obtain ⟨v,u,⟨vn,vl,un,ul,m⟩,g⟩ := side G bn an eq.symm R T h
  exact ⟨u,v,⟨un,ul,vn,vl,m.symm⟩,by rw [Esymm G u v,eq]; exact g⟩

theorem solo (G : Graph V) (an : 0 ≤ a) (bn : 0 ≤ b) (eq : M a = M b)
    (R : V → Prop) :
    ∃ u v, Sub a b u v R ∧ ∀ c : ℝ, 2*c*Y G a b R-c^2*M a^2 ≤ E G u v := by
  obtain ⟨d,_,le,h⟩ := tags G an bn eq R
  obtain ⟨u,v,ok,g⟩ := h R
  simp only [or_self] at ok
  refine ⟨u,v,ok,fun c => ?_⟩
  have yn : 0 ≤ Y G a b R := (massBound G (cut0 R an) (cut0 R bn)).1
  by_cases z : M a = 0
  · rw [z,mul_zero] at le
    rw [le_antisymm le yn,z]
    simpa using (massBound G ok.1 ok.2.2.1).1
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero z)).mp
  linarith only [mul_le_mul_of_nonneg_left le yn,mul_le_mul_of_nonneg_right g (M0 an),
    sq_nonneg (Y G a b R-c*M a^2)]

end Joint
