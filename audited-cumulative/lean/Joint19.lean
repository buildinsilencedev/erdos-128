import Return18
noncomputable section
namespace AuditXIX
open Finset Classical CenterXI AuditXIII AuditXVI AuditXVIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

theorem pricedDeletion (s : ∀ i j,A i j=A j i) (X b : V → ℝ) (l h : ℝ) :
    Q A (X-b)+l*(h-mass (X-b))-(Q A X+l*(h-mass X)) =
    l*mass b-B A b X+Q A b := by
  rw [diffQ s,massSub16,symmetry s X b];ring

theorem interval19 (s : ∀ i j,A i j=A j i) (X : V → ℝ) (z r : V) (a t h l p : ℝ)
    (ne : z≠r) (zz : A z z=0) (rr : A r r=0) (zr : A z r=0)
    (mz : T A X z=l) (mr : T A X r=l) (box : box18 W X)
    (az : a≤X z) (ar : a≤X r) (u : 0≤t) (v : t≤a)
    (eq : mass X=h+a) (hit : Q A X-l*a=p) :
    let Y := X-at18 z t-at18 r (a-t)
    box18 W Y ∧ mass Y=h ∧ Q A Y=p := by
  dsimp only
  have d : T A (X-at18 z t) r=l := by
    simp [T,mul_sub,sum_sub_distrib,at18,s r z,zr] at mr ⊢
    exact mr
  refine ⟨fun i => ?_,by rw [massSub16,massSub16,pointMass,pointMass,eq];ring,?_⟩
  · have b := box i
    by_cases e : z=i
    · subst i
      simp [at18,Ne.symm ne]
      constructor <;> linarith [b.2]
    by_cases f : r=i
    · subst i
      simp [at18,ne]
      constructor <;> linarith [b.2]
    simpa [at18,e,f] using b
  rw [diffQ s,diffQ s,pointQ z zz,pointQ r rr,symmetry s X _,symmetry s (X-_) _,pointB,pointB,mz,d]
  linarith

theorem compensation (s : ∀ i j,A i j=A j i) (X f : V → ℝ) (z : V) (l t h : ℝ)
    (zz : A z z=0) (price : T A X z=l) (miss : T A f z=0) :
    let Y := X+f-at18 z t
    Q A Y+l*(h-mass Y)-(Q A X+l*(h-mass X)) =
      B A f X-l*mass f+Q A f := by
  have e : T A (X+f) z=l := by
    simp only [T,Pi.add_apply,mul_add,sum_add_distrib] at price miss ⊢
    linarith
  dsimp only
  rw [massSub16,massAdd16,pointMass,diffQ s,qadd s,symmetry s (X+f) _,pointB,
    e,pointQ z zz,symmetry s X f]
  ring

theorem starRetains (l d a : ℝ) (p : 0<a) (cap : d≤l) (support : 0≤a*(d-l)) :
    d=l := by
  by_contra e
  exact support.not_gt (mul_neg_of_pos_of_neg p (sub_neg.mpr (lt_of_le_of_ne cap e)))

theorem restoreLoss (s : ∀ i j,A i j=A j i) (X b r : V → ℝ) :
    ((∑ i,r i*X i)-Q A X)-((∑ i,r i*(X-b) i)-Q A (X-b))=
      (∑ i,b i*(r i-T A X i))+Q A b := by
  rw [diffQ s,symmetry s X b]
  simp only [B,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp_rw [mul_comm (r _) (b _)]
  ring

theorem slideStrict (G x d e : ℝ) (pass : G≤0) (dec : 0<d) (xp : 0<x) (np : 0≤e) :
    G-x*d-x^2*e<0 := by
  linarith [mul_pos xp dec,mul_nonneg (sq_nonneg x) np]

theorem localTest (G x d e : ℝ) (pass : G≤0) (dec : 0<d) (xp : 0≤x) (np : 0≤e)
    (tie : G-x*d-x^2*e=0) : x=0 ∧ G=0 := by
  rcases xp.eq_or_lt with h|h
  · subst x;constructor <;> linarith
  exact False.elim ((slideStrict G x d e pass dec h np).ne tie)

theorem Q3 (ε k m spare trial : ℝ) (p : 0<ε) (kp : 0<k)
    (a : spare≤m-3*k*ε/4) (t : trial=m-k*ε/2) : spare<trial := by
  linarith [mul_pos kp p]

theorem stationarity19 (s : ∀ i j,A i j=A j i) (x y r : V → ℝ)
    (hx : ∀ i,T A x i=r i) (hy : ∀ i,T A y i=r i) :
    (∑ i,x i*r i)-Q A x=(∑ i,y i*r i)-Q A y := by
  have a := symmetry s x y
  unfold Q B
  unfold B at a
  simp only [hx,hy] at a ⊢
  rw [a]

theorem stationaryDerivative (s : ∀ i j,A i j=A j i) (x y r u : V → ℝ)
    (hx : ∀ i,T A x i=r i) (t : ℝ) :
    ((∑ i,step x y t i*step r u t i)-Q A (step x y t))-
      ((∑ i,x i*r i)-Q A x) =
      t*(∑ i,x i*u i)+t^2*((∑ i,y i*u i)-Q A y) := by
  rw [stepQ s]
  have a (i : V) : step x y t i*step r u t i=
      x i*r i+t*(y i*r i)+t*(x i*u i)+t^2*(y i*u i) := by unfold step;ring
  simp only [a,B,hx,sum_add_distrib,←mul_sum]
  ring

theorem coefficient19 (c d t : ℝ) (tp : 0<t)
    (l : t*c+t^2*d=0) (r : (-t)*c+(-t)^2*d=0) : c=0 :=
  (mul_eq_zero.mp (show t*c=0 by linarith)).resolve_left tp.ne'

theorem missingRow (c a : ℝ) (absent : 0<a) (degree : c≤-a) (ident : c=0) : False := by
  linarith

theorem uniformExit {I : Type} [Fintype I] (valid : I → Prop)
    (occurs : ℕ → I → Prop) (D Qv G : ℕ → I → ℝ) (x gap : ℕ → ℝ)
    (limit : ∀ i,(∀ n,∃ m,n≤m ∧ occurs m i) → valid i)
    (slope : ∀ i,valid i → ∃ n,∀ m,n≤m → 0<D m i)
    (pass : ∀ n i,valid i → G n i≤0) (np : ∀ n i,0≤Qv n i)
    (xp : ∀ n,0≤x n) (fail : ∀ n,0<gap n)
    (support : ∀ n,x n=0 → gap n≤0)
    (exit : ∀ n,∃ i,occurs n i ∧ G n i-x n*D n i-(x n)^2*Qv n i=0) :
    False := by
  have fin (i : I) : ∃ n,∀ m,n≤m → ¬occurs m i ∨ (valid i ∧ 0<D m i) := by
    by_cases h : ∀ n,∃ m,n≤m ∧ occurs m i
    · obtain ⟨n,e⟩ := slope i (limit i h)
      exact ⟨n,fun m u => Or.inr ⟨limit i h,e m u⟩⟩
    push Not at h
    obtain ⟨n,e⟩ := h
    exact ⟨n,fun m u => Or.inl (e m u)⟩
  choose n good using fin
  let k := ∑ i,n i
  obtain ⟨i,e,u⟩ := exit k
  have g := (good i k (single_le_sum (f:=n) (fun j _ => Nat.zero_le _) (mem_univ i))).resolve_left (not_not.mpr e)
  have z := localTest _ _ _ _ (pass k i g.1) g.2 (xp k) (np k i) u
  exact (fail k).not_ge (support k z.1)

theorem approximateExit (G d e gap M : ℝ) (g : G≤0) (p : 0<d) (n : 0≤e)
    (m : 0≤M)
    (approach : ∀ ε : ℝ,0<ε → ∃ x : ℝ,0≤x ∧
      -ε≤G-x*d-x^2*e ∧ gap≤M*x+ε) : gap≤0 := by
  by_contra! h
  let ε := gap*d/(2*(M+d))
  have ep : 0<ε := by unfold ε;positivity
  obtain ⟨x,_,a,b⟩ := approach ε ep
  have bound : x*d≤ε := by linarith [mul_nonneg (sq_nonneg x) n]
  have eq : ε*(2*(M+d))=gap*d := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left bound m,mul_le_mul_of_nonneg_right b p.le,mul_pos h p]

theorem uniformPressure (P b q : V → ℝ) (positive : ∀ i,0≤P i)
    (witness : ∃ i,0<P i) (decrease : ∀ i,0<b i) (ε : ℝ) (ep : 0<ε)
    (trial : ∀ i,ε*b i≤q i) :
    0<(∑ i,P i*q i) := by
  obtain ⟨i,h⟩ := witness
  have p (j : V) := (mul_pos ep (decrease j)).trans_le (trial j)
  exact sum_pos' (fun j _ => mul_nonneg (positive j) (p j).le) ⟨i,mem_univ _,mul_pos h (p i)⟩

theorem strictWithdrawal (s : ∀ i j,A i j=A j i) (x y : V → ℝ)
    (l : ℝ) (n : ∀ i j,0≤A i j) (yp : ∀ i,0≤y i)
    (gap : B A y x<l*mass y) :
    Q A x-l*mass x<Q A (x-y)-l*mass (x-y) := by
  rw [diffQ s,massSub16,symmetry s x y]
  linarith [qn n yp]

end AuditXIX
