import RouteX
noncomputable section
namespace AuditXII
open Finset Classical CenterXI
variable {V : Type} [Fintype V]

set_option maxHeartbeats 1200000
variable {A : V → V → ℝ} {W x J : V → ℝ}

theorem bracketLaw (u v : V → ℝ) (l : ℝ)
    (du : 0≤slope W J u) (dv : slope W J v≤0)
    (a : value A W x J l u≤ -(1/10^15)) (b : value A W x J l v≤ -(1/10^15)) :
    ∃ t : ℝ,0≤t ∧ t≤1 ∧ t*slope W J u+(1-t)*slope W J v=0 ∧
      ∀ r,t*value A W x J r u+(1-t)*value A W x J r v≤ -(1/10^15) := by
  obtain ⟨t,p,q,e,h⟩ := rationalPair _ _ _ _ l _ du dv a b
  exact ⟨t,p,q,e,fun r => by rw [shift _ _ _ _ u r l,shift _ _ _ _ v r l];exact h r⟩

def disc (A : V → V → ℝ) (W J h : V → ℝ) :=
  discrepancy A W J (fun i => J i*h i/W i)

theorem joint70 (s : ∀ i j,A i j=A j i) (p : ∀ i,0<W i) (v : legal W x)
    (sat : ∀ i,x i=W i*(1+J i)) (pm : ∀ i,J i=1 ∨ J i= -1)
    (u w : V → ℝ) (bu : box W u) (bw : box W w)
    (du : 0≤slope W J u) (dw : slope W J w≤0) (l : ℝ)
    (e : value A W x J l u≤ -(1/10^15)) (g : value A W x J l w≤ -(1/10^15)) :
    ∃ (t : ℝ) (I : Type) (_ : Fintype I) (a : I → ℝ) (y : I → V → ℝ),
      0≤t ∧ t≤1 ∧ (∀ i,0≤a i) ∧ 0<(∑ i,a i) ∧ (∑ i,a i)≤2 ∧
      (∀ i j,0≤y i j ∧ y i j≤W j) ∧ (∑ i,a i*debt (y i))=0 ∧
      ∀ r,t*value A W x J r u+(1-t)*value A W x J r w≤ -(1/10^15) ∧
        (∑ i,a i*raw A r (B A x x) (y i))=
        t*(H A (diag A W x J r) u+disc A W J u)+(1-t)*(H A (diag A W x J r) w+disc A W J w) := by
  obtain ⟨t,tp,tq,z,h⟩ := bracketLaw u w l du dw e g
  have nt : 0≤1-t := sub_nonneg.mpr tq
  have nu : u≠0 := by intro r;rw [r] at e;norm_num [value,H,B,norm] at e
  have nw : w≠0 := by intro r;rw [r] at g;norm_num [value,H,B,norm] at g
  obtain ⟨I,ii,a,y,n,m,c,b,d,r⟩ := full70 s p v sat pm bu nu
  obtain ⟨K,ik,a',y',n',m',c',b',d',r'⟩ := full70 s p v sat pm bw nw
  let weights : I ⊕ K → ℝ := Sum.elim (fun i => t*a i) (fun j => (1-t)*a' j)
  let trials : I ⊕ K → V → ℝ := Sum.elim y y'
  have totals : (∑ i,weights i)=t*(∑ i,a i)+(1-t)*(∑ j,a' j) := by
    simp only [weights,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,←mul_sum]
  have lin (F : (V → ℝ) → ℝ) : (∑ i,weights i*F (trials i))=
      t*(∑ i,a i*F (y i))+(1-t)*(∑ j,a' j*F (y' j)) := by
    simp only [weights,trials,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum]
  refine ⟨t,I ⊕ K,inferInstance,weights,trials,tp,tq,?_,?_,?_,?_,?_,fun l => ⟨h l,?_⟩⟩
  · rintro (i|j)
    · exact mul_nonneg tp (n i)
    exact mul_nonneg nt (n' j)
  · rw [totals]
    rcases tp.eq_or_lt with e|e
    · rw [←e];simpa using m'
    exact add_pos_of_pos_of_nonneg (mul_pos e m) (mul_nonneg nt m'.le)
  · rw [totals]
    linarith only [mul_le_mul_of_nonneg_left c tp,mul_le_mul_of_nonneg_left c' nt]
  · rintro (i|j)
    · exact b i
    exact b' j
  · rw [lin debt,d,d',z]
  rw [lin (raw A l (B A x x)),r,r']
  rfl

end AuditXII
