import Quadratic
noncomputable section
namespace CenterXI
open Finset Classical
variable {V : Type} [Fintype V]

def δ : ℝ := 1/5000
def c : ℝ := 99/625
def b : ℝ := 199/1250
def norm (W h : V → ℝ) := ∑ i,h i^2/W i

theorem inverse (W D : V → ℝ) (pos : ∀ i,0<W i) (m : ∑ i,W i=1)
    (d : ∀ i,0 ≤ D i ∧ D i*W i ≤ 1) :
    ∃ u : ℝ,∃ π : V → ℝ, δ ≤ u ∧ u ≤ 1+δ ∧ (∀ i,0<π i) ∧
      (∑ i,π i)=1 ∧ (∀ i,(D i+δ/W i)*π i=u) ∧ ∀ i,δ*π i ≤ u*W i := by
  let a := fun i => D i+δ/W i
  have p (i) : 0 < a i := add_pos_of_nonneg_of_pos (d i).1 (div_pos (by norm_num [δ]) (pos i))
  let s := ∑ i,1/a i
  have e (i) : a i*W i=D i*W i+δ := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ (pos i).ne']
  have dn : 0<δ := by norm_num [δ]
  have t : δ*s ≤ 1 := by
    unfold s
    rw [mul_sum]
    apply le_trans _ m.le 
    apply sum_le_sum
    intro i _
    rw [mul_one_div,div_le_iff₀ (p i),mul_comm,e]
    exact le_add_of_nonneg_left (mul_nonneg (d i).1 (pos i).le)
  have y : 1 ≤ (1+δ)*s := by
    calc
      1 = ∑ i,W i := m.symm
      _ ≤ _ := by
        unfold s
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_one_div,le_div_iff₀ (p i),mul_comm,e]
        exact add_le_add_left (d i).2 _
  have sp : 0<s := by nlinarith
  let u := 1/s
  let π := fun i => u*(1/a i)
  have eq (i) : a i*π i=u := by
    have := p i
    unfold π
    field_simp
  have up : 0<u := by unfold u; positivity
  refine ⟨u,π,(le_div_iff₀ sp).mpr t,(div_le_iff₀ sp).mpr y,fun i =>
    mul_pos up (one_div_pos.mpr (p i)),?_,eq,?_⟩
  · simp only [π,←mul_sum]
    change 1/s*s=1
    field_simp
  intro i
  rw [←eq i,mul_right_comm,e,add_mul]
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (d i).1 (pos i).le)
    (mul_pos up (one_div_pos.mpr (p i))).le)

theorem inverseExpansion {A : V → V → ℝ} {W x : V → ℝ} {l : ℝ}
    (sym : ∀ i j,A i j=A j i) (p : ∀ i,0<W i) (m : ∑ i,W i=1)
    (v : legal W x) (q : price A W x l) (π : V → ℝ) (pm : ∑ i,π i=1)
    (u : ℝ) (eq : ∀ i,(gap A W x l i+δ/W i)*π i=u) :
    B A π π-u=B A x x+H A (gap A W x l) (π-x)+δ*(norm W π-2) := by
  have e (i) : gap A W x l i*π i*(2*W i-π i)=
      u*(2*W i-π i)+δ*(π i^2/W i-2*π i) := by
    have h := eq i
    have := p i
    rw [←h]
    field_simp
    ring
  have a := expand sym p v q π pm
  simp only [e,sum_add_distrib,←mul_sum,sum_sub_distrib,m,pm] at a
  unfold norm
  linarith

theorem scales (A : V → V → ℝ) (D W v : V → ℝ) (t : ℝ) :
    H A D (fun i => t*v i)=t^2*H A D v ∧ norm W (fun i => t*v i)=t^2*norm W v := by
  have e (i) : T A (fun j => t*v j) i=t*T A v i := by
    unfold T
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold H B norm
  simp only [e,mul_add,mul_sum]
  constructor
  · congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring

end CenterXI
