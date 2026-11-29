import SpectralCore
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel

open scoped InnerProductSpace

namespace Erdos128Audit

/-- The Hilbert-space part of spectral rounding. The two orthogonal unit
vectors are the constant function and a bottom eigenvector. The two numerical
inputs from the kernel are the signless energy of the sign and its squared
projection loss. -/
theorem sameSide_of_selfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (e f s : H) (γ t q : ℝ)
    (hsa : ∀ u v, ⟪u, P v⟫_ℝ = ⟪P u, v⟫_ℝ)
    (he : ⟪e, e⟫_ℝ = 1) (hf : ⟪f, f⟫_ℝ = 1) (hs : ⟪s, s⟫_ℝ = 1)
    (hef : ⟪e, f⟫_ℝ = 0) (hPe : P e = e)
    (hPf : P f = (γ*t-1) • f)
    (hgap : ∀ u, ⟪e, u⟫_ℝ = 0 → ⟪u, P u⟫_ℝ ≤ (1-γ)*⟪u, u⟫_ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/4)
    (hw : 1 - (⟪f, s⟫_ℝ)^2 ≤ t)
    (hq : 2*q = 1+⟪s, P s⟫_ℝ) (hq₁ : q ≤ 1) (hm : |⟪e, s⟫_ℝ| ≤ q) :
    q ≤ t := by
  let a := ⟪f, s⟫_ℝ
  let m := ⟪e, s⟫_ℝ
  let r := s - a • f - m • e
  have hfe : ⟪f, e⟫_ℝ = 0 := (real_inner_comm e f).trans hef
  have her : ⟪e, r⟫_ℝ = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, hef, he, mul_zero, sub_zero, mul_one]
    exact sub_self m
  have hfr : ⟪f, r⟫_ℝ = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, hfe, hf, mul_zero, sub_zero, mul_one]
    exact sub_self a
  have hre : ⟪r, e⟫_ℝ = 0 := (real_inner_comm e r).trans her
  have hrf : ⟪r, f⟫_ℝ = 0 := (real_inner_comm f r).trans hfr
  have hsplit : r + a • f + m • e = s := by dsimp [r]; abel
  have hrr : ⟪r, r⟫_ℝ = 1-a^2-m^2 := by
    have h := calc
      ⟪r + a • f + m • e, r + a • f + m • e⟫_ℝ = ⟪s, s⟫_ℝ := by rw [hsplit]
      _ = 1 := hs
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he, hf, hef, hfe, her, hfr, hre, hrf, mul_zero, mul_one, zero_add, add_zero] at h
    nlinarith only [h]
  have hfPr : ⟪f, P r⟫_ℝ = 0 := by
    rw [hsa, hPf, real_inner_smul_left, hfr, mul_zero]
  have hePr : ⟪e, P r⟫_ℝ = 0 := by
    rw [hsa, hPe, her]
  have hss : ⟪s, P s⟫_ℝ = ⟪r, P r⟫_ℝ + (γ*t-1)*a^2 + m^2 := by
    nth_rw 1 2 [← hsplit]
    simp only [map_add, map_smul, hPe, hPf, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, he, hf, hef, hfe, hre, hrf, hfPr, hePr,
      mul_zero, mul_one, zero_add, add_zero]
    ring
  have hbound := hgap r her
  rw [hrr] at hbound
  have hform : 2*q ≤ γ*t*(1-(1-a^2)) + 2*m^2 + (2-γ)*((1-a^2)-m^2) := by
    rw [hq, hss]
    nlinarith only [hbound]
  exact same_side_le hγ₀ hγ₁ ht₀ ht₁ hq₁ hm (sign_overlap_bound hγ₁ ht₀ ht₁ hw hform)

/-- A unit vector with Dirichlet energy at most γt has squared projection
loss at most t along the stationary constant vector. -/
theorem projectionLoss_of_dirichlet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (e a : H) (γ t : ℝ)
    (hsa : ∀ u v, ⟪u, P v⟫_ℝ = ⟪P u, v⟫_ℝ)
    (he : ⟪e, e⟫_ℝ = 1) (ha : ⟪a, a⟫_ℝ = 1) (hPe : P e = e)
    (hgap : ∀ u, ⟪e, u⟫_ℝ = 0 → ⟪u, P u⟫_ℝ ≤ (1-γ)*⟪u, u⟫_ℝ)
    (hγ : 0 < γ) (hDir : 1 - ⟪a, P a⟫_ℝ ≤ γ*t) :
    1 - (⟪e, a⟫_ℝ)^2 ≤ t := by
  let m := ⟪e, a⟫_ℝ
  let r := a-m • e
  have her : ⟪e,r⟫_ℝ = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, he, mul_one]
    exact sub_self m
  have hre : ⟪r,e⟫_ℝ = 0 := (real_inner_comm e r).trans her
  have hsplit : r+m • e = a := sub_add_cancel _ _
  have hrr : ⟪r,r⟫_ℝ = 1-m^2 := by
    have h : ⟪r+m • e,r+m • e⟫_ℝ = 1 := by rw [hsplit,ha]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he, her, hre, mul_zero, mul_one, zero_add, add_zero] at h
    nlinarith only [h]
  have hePr : ⟪e,P r⟫_ℝ = 0 := by rw [hsa, hPe, her]
  have henergy : ⟪a,P a⟫_ℝ = ⟪r,P r⟫_ℝ + m^2 := by
    nth_rw 1 2 [← hsplit]
    simp only [map_add, map_smul, hPe, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, he, hre, hePr, mul_zero, mul_one,
      zero_add, add_zero]
    ring
  have hRay := hgap r her
  rw [hrr] at hRay
  rw [henergy] at hDir
  have hmul : γ * (1-m^2) ≤ γ*t := by nlinarith only [hRay,hDir]
  exact le_of_mul_le_mul_left hmul hγ

end Erdos128Audit
