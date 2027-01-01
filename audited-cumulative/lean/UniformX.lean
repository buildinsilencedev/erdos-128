import MixX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1500000
variable {A : V → V → ℝ} {W x J : V → ℝ}

theorem full67 (tw : twins A W J) (s : ∀ i j,A i j=A j i)
    (bi : ∀ i j,A i j=0 ∨ A i j=1)
    (tf : ∀ i j k,A i j=1 → A i k=1 → A j k=1 → False)
    (p : ∀ i,0<W i) (m : ∑ i,W i=1) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (sign : ∀ i,J i=1 ∨ J i= -1)
    (cost : 4/25 ≤ B A x x) :
    (∃ h,box W h ∧ slope W J h=0 ∧ ∀ r,value A W x J r h≤ -(1/(2*10^15))) ∧
    ∃ l u v,box W u ∧ box W v ∧ 0≤slope W J u ∧ slope W J v≤0 ∧
      value A W x J l u≤ -(1/10^15) ∧ value A W x J l v≤ -(1/10^15) := by
  obtain ⟨a,b⟩ := ends tw s bi tf p m v sat sign cost
  obtain ⟨l,r,_,_,_,gap,⟨u,bu,du,pu⟩,⟨y,by',dy,py⟩⟩ :=
    bisect _ _ (atPrice tw s bi tf p m v sat sign cost) a b 52
  have d : -1≤slope W J y := by
    have h (i) : -W i ≤ J i*y i^2/W i := by
      apply (le_div_iff₀ (p i)).mpr
      have e := pow_le_pow_left₀ (abs_nonneg _) (by'.2 i) 2
      rw [sq_abs] at e
      rcases sign i with g|g <;> rw [g] <;> nlinarith
    simpa [sum_neg_distrib,m,slope] using sum_le_sum (s:=univ) fun i _ => h i
  have g : value A W x J l y ≤ -(1/10^15) := by
    rw [shift _ _ _ _ _ l r,show l-r= -(1/2^52) by linarith]
    linarith
  have k : value A W x J l u ≤ -(1/10^15) := by linarith
  exact ⟨rootMix s l bu by' du dy k g,l,u,y,bu,by',du,dy,k,g⟩

theorem rationalPair {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b x y l c : K) (p : 0≤a) (n : b≤0) (u : x≤c) (v : y≤c) :
    ∃ t : K,0≤t ∧ t≤1 ∧ t*a+(1-t)*b=0 ∧
      ∀ r : K,t*(x+(r-l)*a)+(1-t)*(y+(r-l)*b)≤c := by
  by_cases e : a=0
  · exact ⟨1,by simp,le_rfl,by simp [e],fun r => by simpa [e] using u⟩
  have g : 0<a-b := by linarith [lt_of_le_of_ne p (Ne.symm e)]
  let t := -b/(a-b)
  have q : 0≤t := div_nonneg (neg_nonneg.mpr n) g.le
  have h : t≤1 := (div_le_iff₀ g).mpr (by linarith)
  have z : t*a+(1-t)*b=0 := by unfold t;field_simp;ring
  exact ⟨t,q,h,z,fun r => by linarith only [mul_le_mul_of_nonneg_left u q,
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h),congrArg (fun z => (r-l)*z) z]⟩

end AuditXII
