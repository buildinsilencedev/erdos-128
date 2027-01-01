import Mathlib.Algebra.BigOperators.Field
import Contacts
import CurvedLaw
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

theorem variance {p : S → ℝ} (hp : Law p) (x : S → ℝ) {σ r : ℝ}
    (sp : 0 ≤ σ) (rp : 0 < r) (ru : r ≤ 1)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (avg : mean p (fun i => 1-(x i)^2)=1-r^2) :
    σ/4*(mean p (fun i => (1-(x i)^2)^2)-(1-r^2)^2) ≤ mean p (fun i => g σ (x i))-g σ r := by
  let v (i) := 1-(x i)^2
  let m := 1-r^2
  let a := slopeG σ r-σ*m/2
  let b := g σ r-slopeG σ r*m+σ/4*m^2
  have e (i) : b+a*v i+σ/4*(v i)^2 ≤ g σ (x i) := by
    unfold a b m v
    linarith only [curvature sp rp ru (box i).1 (box i).2]
  have t := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (e i) (hp.1 i))
  have h : b+a*mean p v+σ/4*mean p (fun i => (v i)^2) ≤ mean p (fun i => g σ (x i)) := by
    rw [←scaled,←scaled,←constMean hp b]
    simpa only [mean,mul_add,sum_add_distrib] using t
  unfold v at h
  rw [avg] at h
  unfold a b m at h
  linarith

theorem targetLaw [Nonempty S] {D : Type} (pay : D → S → ℝ)
    (admissible : ∀ d, ∃ s, pay d s ≤ 0)
    (concave : ∀ (u : Finset D) (z : u → ℝ), Law z →
      ∃ d, ∀ s, (∑ i, z i*pay i.val s) ≤ pay d s) :
    ∃ p, Law p ∧ ∀ d, mean p (pay d) ≤ 0 := by
  apply separate
  intro u z n
  let m := ∑ i,z i
  rcases (show 0 ≤ m from sum_nonneg fun i _ => n i).eq_or_lt with h|h
  · have zero (i) : z i = 0 := le_antisymm
      ((single_le_sum (f:=z) (fun j _ => n j) (mem_univ i)).trans h.ge) (n i)
    exact ⟨Classical.arbitrary S,by simp [zero]⟩
  have l : Law (fun i => z i/m) := ⟨fun i => div_nonneg (n i) h.le,by
    rw [←sum_div]; exact div_self h.ne'⟩
  obtain ⟨d,f⟩ := concave u _ l
  obtain ⟨s,k⟩ := admissible d
  have b := (f s).trans k
  simp only [div_mul_eq_mul_div,←sum_div] at b
  exact ⟨s,by simpa using (div_le_iff₀ h).mp b⟩

theorem poolBound [Nonempty S] {D : Type} (pay : D → S → ℝ)
    (admissible : ∀ d, ∃ s, pay d s ≤ 0)
    (concave : ∀ (u : Finset D) (z : u → ℝ), Law z →
      ∃ d, ∀ s, (∑ i, z i*pay i.val s) ≤ pay d s)
    (σ θ q qJ v : ℝ) (tp : 0 ≤ θ) (jensen : σ/4*v ≤ q-qJ)
    (gap del miss : (S → ℝ) → ℝ) (best : (S → ℝ) → D)
    (res : ∀ p, Law p → gap p+θ*(q-qJ)+θ*σ/4*miss p-del p ≤ mean p (pay (best p))) :
    ∃ p, Law p ∧ gap p+θ*σ/4*(v+miss p) ≤ del p := by
  obtain ⟨p,h,l⟩ := targetLaw pay admissible concave
  exact ⟨p,h,pooling tp jensen le_rfl ((res p h).trans (l _))⟩

theorem varianceEnd {p : S → ℝ} (hp : Law p) (x : S → ℝ) (σ : ℝ)
    (avg : mean p (fun i => 1-(x i)^2)=1-(0:ℝ)^2) :
    σ/4*(mean p (fun i => (1-(x i)^2)^2)-(1-(0:ℝ)^2)^2) ≤ mean p (fun i => g σ (x i))-g σ 0 := by
  rw [diff,constMean hp] at avg
  have z : mean p (fun i => (x i)^2)=0 := by linarith
  have q (f : ℝ → ℝ) : mean p (fun i => f (x i))=f 0 := by
    apply Eq.trans _ (constMean hp (f 0))
    apply sum_congr rfl
    intro i _
    have u := (single_le_sum (s:=univ) (f:=fun j => p j*(x j)^2)
      (fun j _ => mul_nonneg (hp.1 j) (sq_nonneg _)) (mem_univ i)).trans z.le
    have k := le_antisymm u (mul_nonneg (hp.1 i) (sq_nonneg _))
    rcases mul_eq_zero.mp k with h|h
    · simp [h]
    simp [show x i=0 by nlinarith]
  rw [q (fun a => (1-a^2)^2),q (g σ)]
  simp

theorem residual {σ θ : ℝ} (sp : 0 ≤ σ) (tp : 0 ≤ θ)
    (w c r s : I → ℝ) (n : ∀ i, 0 ≤ w i)
    (rb : ∀ i, 0 < r i ∧ r i ≤ 1) (sb : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (opt : ∀ i, c i=θ*slopeG σ (r i) ∨ r i=1 ∧ c i ≤ θ) :
    θ*σ/4*(∑ i,w i*((1-(s i)^2)-(1-(r i)^2))^2) ≤
      ∑ i,w i*(((1-(r i)^2)*c i-θ*g σ (r i))-((1-(s i)^2)*c i-θ*g σ (s i))) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (n i)
  linarith only [response sp tp (rb i).1 (rb i).2 (sb i).1 (sb i).2 (opt i)]

end ExactLaw
