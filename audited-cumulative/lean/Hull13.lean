import Universal13
noncomputable section
namespace AuditXIII
open Finset Classical CenterXI
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

def box (W x : V → ℝ) := ∀ i,0≤x i ∧ x i≤W i
def supports (A : V → V → ℝ) (W : V → ℝ) (q : ℝ) :=
  ∃ l : ℝ,∀ y,box W y → q≤Q A y+l*(1/2-mass y)

theorem separate (n : ∀ i,0≤W i) (m : mass W=1) (A : V → V → ℝ) (q : ℝ)
    (half : ∀ y,ok W y → q≤Q A y)
    (pair : ∀ H L,box W H → box W L → 1/2<mass H → mass L<1/2 →
      q≤((1/2-mass L)*Q A H+(mass H-1/2)*Q A L)/(mass H-mass L)) :
    supports A W q := by
  let D := {t : ℝ | ∃ L,box W L ∧ mass L<1/2 ∧ t=(q-Q A L)/(1/2-mass L)}
  have ne : D.Nonempty := ⟨_,0,fun i => ⟨le_rfl,n i⟩,by norm_num [mass],rfl⟩
  have bound (H) (h : box W H) (p : 1/2<mass H) : (Q A H-q)/(mass H-1/2) ∈ upperBounds D := by
    rintro _ ⟨L,g,u,rfl⟩
    have e := (le_div_iff₀ (sub_pos.mpr (u.trans p))).mp (pair H L h g p u)
    exact (div_le_div_iff₀ (sub_pos.mpr u) (sub_pos.mpr p)).mpr (by linarith only [e])
  have b : BddAbove D := ⟨_,bound W (fun i => ⟨n i,le_rfl⟩) (by linarith)⟩
  refine ⟨sSup D,fun y h => ?_⟩
  rcases lt_trichotomy (mass y) (1/2) with e|e|e
  · have l := le_csSup b (show (q-Q A y)/(1/2-mass y)∈D from ⟨y,h,e,rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp l]
  · rw [e,sub_self,mul_zero,add_zero];exact half y ⟨h,e⟩
  linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp (csSup_le ne (bound y h e))]

theorem hull83 (s : ∀ i j,A i j=A j i) (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (n : ∀ i,0≤W i) (m : mass W=1) (z : V → ℝ) (v : ok W z)
    (best : ∀ y,ok W y → Q A z≤Q A y) :
    ∃ L,IsGreatest {q | supports A W q} L ∧ 0≤Q A z-L ∧ Q A z-L≤1/132 := by
  have upper (q) (h : supports A W q) : q≤Q A z := by
    obtain ⟨l,g⟩ := h
    simpa [v.2] using g z v.1
  have lower : supports A W (Q A z-1/132) := by
    refine separate n m A _ (fun y h => by linarith [best y h]) ?_
    intro H L h g p u
    obtain ⟨y,t,w⟩ := individual81 s bi tf m H L h g p u
    linarith [best y t]
  let S := {q | supports A W q}
  have ne : S.Nonempty := ⟨_,lower⟩
  have b : BddAbove S := ⟨Q A z,fun _ h => upper _ h⟩
  have k := csSup_le ne (show ∀ q∈S,q≤Q A z from upper)
  refine ⟨sSup S,⟨?_,fun q h => le_csSup b h⟩,sub_nonneg.mpr k,
    by linarith [le_csSup b (show Q A z-1/132∈S from lower)]⟩
  refine separate n m A _ (fun y h => k.trans (best y h)) ?_
  intro H L h g p u
  refine csSup_le ne ?_
  rintro q ⟨l,f⟩
  apply (le_div_iff₀ (sub_pos.mpr (u.trans p))).mpr
  linarith only [mul_le_mul_of_nonneg_left (f H h) (sub_pos.mpr u).le,
    mul_le_mul_of_nonneg_left (f L g) (sub_pos.mpr p).le]

theorem law83 {I : Type} [Fintype I] (q : ℝ) (h : supports A W q)
    (a : I → ℝ) (y : I → V → ℝ) (p : ∀ i,0≤a i) (b : ∀ i,box W (y i))
    (m : ∑ i,a i=1) (quota : ∑ i,a i*mass (y i)=1/2) :
    q≤∑ i,a i*Q A (y i) := by
  obtain ⟨l,f⟩ := h
  have g (i) : a i*q≤a i*Q A (y i)+a i*(l/2)-l*(a i*mass (y i)) := by
    linarith only [mul_le_mul_of_nonneg_left (f _ (b i)) (p i)]
  have e := sum_le_sum (s:=univ) fun i _ => g i
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,m,quota] at e
  linarith

end AuditXIII
