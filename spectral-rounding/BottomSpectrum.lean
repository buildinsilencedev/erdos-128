import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped InnerProductSpace Pointwise

noncomputable section

namespace Erdos128Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def bottom (P : H →L[ℝ] H) : ℝ := sInf (spectrum ℝ P)

/-- A real self-adjoint contraction fixing a nonzero vector has a least
spectral value, with the corresponding lower Rayleigh bound. -/
theorem bottom_spectral (P : H →L[ℝ] H) (hP : IsSelfAdjoint P)
    (hc : ∀ f, ‖P f‖ ≤ ‖f‖) {e : H} (he : e ≠ 0) (hPe : P e = e) :
    IsLeast (spectrum ℝ P) (bottom P) ∧ -1 ≤ bottom P ∧
      ∀ f, bottom P * ‖f‖^2 ≤ ⟪f, P f⟫_ℝ := by
  have : Nontrivial H := ⟨⟨e,0,he⟩⟩
  let S : H →L[ℝ] H := 1-P
  have hS : IsSelfAdjoint S := by
    change star (1-P : H →L[ℝ] H) = 1-P
    rw [star_sub, star_one, hP.star_eq]
  have hpos : S.IsPositive := (ContinuousLinearMap.isPositive_iff' S).2 ⟨hS,fun f => by
    have h := (real_inner_le_norm (P f) f).trans (mul_le_mul_of_nonneg_right (hc f) (norm_nonneg f))
    change 0 ≤ ⟪(1-P : H →L[ℝ] H) f, f⟫_ℝ
    change 0 ≤ ⟪f - P f, f⟫_ℝ
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith only [h]⟩
  have hZero : (0:ℝ) ∈ spectrum ℝ S := by
    have hEig : Module.End.HasEigenvector (S : H →ₗ[ℝ] H) 0 e := by
      apply Module.End.hasEigenvector_iff.mpr
      refine ⟨?_,he⟩
      rw [Module.End.mem_eigenspace_iff]
      change e-P e = (0:ℝ) • e
      simp [hPe]
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector hEig).mem_spectrum
  obtain ⟨s,hs,hsr⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty ⟨0,hZero⟩
  rw [ContinuousLinearMap.spectralRadius_eq_nnnorm S hS] at hsr
  have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos) hs
  have hsNorm : s = ‖S‖ := by
    have h : ‖s‖ = ‖S‖ := congrArg (fun x : ENNReal => x.toReal) hsr
    simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using h
  have hshift : ({(1:ℝ)} : Set ℝ) - spectrum ℝ P = spectrum ℝ S := by
    simpa [S] using spectrum.singleton_sub_eq P (1:ℝ)
  have hbotMem : 1-‖S‖ ∈ spectrum ℝ P := by
    rw [← hshift] at hs
    obtain ⟨a,ha,b,hb,hab⟩ := Set.mem_sub.mp hs
    have h1 : a = 1 := ha
    have hb' : b = 1-‖S‖ := by linarith only [hab,h1,hsNorm]
    exact hb' ▸ hb
  have hleast : IsLeast (spectrum ℝ P) (1-‖S‖) := ⟨hbotMem,fun a ha => by
    have haS : 1-a ∈ spectrum ℝ S := by
      rw [← hshift]
      exact Set.mem_sub.mpr ⟨1,rfl,a,ha,rfl⟩
    have hb := (le_abs_self (1-a)).trans (by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem haS)
    linarith only [hb]⟩
  have hbot : bottom P = 1-‖S‖ := hleast.csInf_eq
  rw [hbot]
  refine ⟨hleast,?_,?_⟩
  · have hnorm : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one (fun f => by simpa using hc f)
    have hh : |1-‖S‖| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hbotMem).trans hnorm
    exact (abs_le.mp hh).1
  · intro f
    have h := (real_inner_le_norm f (S f)).trans
      (mul_le_mul_of_nonneg_left (S.le_opNorm f) (norm_nonneg f))
    change ⟪f, f-P f⟫_ℝ ≤ _ at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
    nlinarith only [h]

/-- A strictly negative bottom spectral point of a compact contraction has
a real unit eigenvector. The Fredholm alternative is used at that nonzero point. -/
theorem bottom_attained (P : H →L[ℝ] H) (hP : IsSelfAdjoint P)
    (hc : ∀ f, ‖P f‖ ≤ ‖f‖) {e : H} (he : e ≠ 0) (hPe : P e = e)
    (hcompact : IsCompactOperator P) (hb : bottom P < 0) :
    ∃ f : H, ‖f‖ = 1 ∧ P f = bottom P • f := by
  have hspec := (bottom_spectral P hP hc he hPe).1.1
  obtain ⟨f,hf⟩ := ((hcompact.hasEigenvalue_iff_mem_spectrum hb.ne).mpr hspec).exists_hasEigenvector
  have hf0 : f ≠ 0 := hf.2
  refine ⟨‖f‖⁻¹ • f, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf0)]
  · have hEf : P f = bottom P • f := hf.apply_eq_smul
    rw [map_smul, hEf, smul_comm]

def centeredTop (P : H →L[ℝ] H) (e : H) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ⟪e,f⟫_ℝ = 0 ∧ ‖f‖ = 1 ∧ r = ⟪f,P f⟫_ℝ}

/-- A positive-side gap clips the supremum of the centered Rayleigh values at zero. -/
def clippedGap (P : H →L[ℝ] H) (e : H) : ℝ := 1 - max 0 (centeredTop P e)

omit [CompleteSpace H] in
theorem clippedGap_le_one (P : H →L[ℝ] H) (e : H) : clippedGap P e ≤ 1 := by
  unfold clippedGap
  linarith [le_max_left 0 (centeredTop P e)]

omit [CompleteSpace H] in
theorem centered_bound (P : H →L[ℝ] H) (hc : ∀ f, ‖P f‖ ≤ ‖f‖)
    (e v : H) (hv : ⟪e,v⟫_ℝ = 0) :
    ⟪v,P v⟫_ℝ ≤ (1-clippedGap P e)*⟪v,v⟫_ℝ := by
  by_cases hzero : v = 0
  · simp [hzero]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hzero
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have he : ⟪e,u⟫_ℝ = 0 := by simp [u, real_inner_smul_right, hv]
  have hbdd : BddAbove {r : ℝ | ∃ f : H, ⟪e,f⟫_ℝ = 0 ∧ ‖f‖ = 1 ∧ r = ⟪f,P f⟫_ℝ} := by
    refine ⟨1,?_⟩
    rintro r ⟨f,_,hf,rfl⟩
    have hh := (real_inner_le_norm f (P f)).trans (mul_le_mul_of_nonneg_left (hc f) (norm_nonneg f))
    simpa [hf] using hh
  have htop : ⟪u,P u⟫_ℝ ≤ max 0 (centeredTop P e) :=
    (le_csSup hbdd ⟨u,he,hu,rfl⟩).trans (le_max_right _ _)
  have heq : v = ‖v‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  have form : ⟪v,P v⟫_ℝ = ‖v‖^2 * ⟪u,P u⟫_ℝ := by
    nth_rw 1 2 [heq]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [form, real_inner_self_eq_norm_sq]
  have hgap : 1-clippedGap P e = max 0 (centeredTop P e) := by simp [clippedGap]
  rw [hgap, mul_comm (max 0 (centeredTop P e))]
  exact mul_le_mul_of_nonneg_left htop (sq_nonneg _)

end Erdos128Spectral
