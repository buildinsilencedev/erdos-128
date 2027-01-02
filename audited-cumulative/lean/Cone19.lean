import Law18
import Return18
noncomputable section
namespace AuditXIX
open Finset Classical CenterXI AuditXIII AuditXVI AuditXVIII
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {A : V → V → ℝ} {W : V → ℝ}

open Filter Topology ExactLaw
variable {I : Type} [Fintype I]

theorem arcLimit (a b c d : ℝ)
    (weak : a≤0)
    (often : ∃ᶠ t : ℝ in 𝓝[>] 0,0<t*a+t^2*b+t^3*c+t^4*d) :
    a=0 ∧ 0≤b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := often.and_eventually (show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin)
  have l := ((tendsto_const_nhds (x:=b)).add (ht.mul_const c)).add ((ht.pow 2).mul_const d)
  have m := (tendsto_const_nhds (x:=a)).add (ht.mul l)
  have az : a=0 := by
    refine le_antisymm weak ?_
    have u := ge_of_tendsto_of_frequently (b:=0) m (h.mono fun t e => by
      apply le_of_mul_le_mul_left _ e.2
      linarith only [e.1])
    simpa using u
  refine ⟨az,?_⟩
  have u := ge_of_tendsto_of_frequently (b:=0) l (h.mono fun t e => by
    apply le_of_mul_le_mul_left _ (pow_pos e.2 2)
    have v := e.1
    rw [az] at v
    linarith only [v])
  simpa using u

theorem smallerLaw [Nonempty V] (P : I → V → ℝ) (D a : I → ℝ)
    (q : V → ℝ) (mp : 0<mass q) (rad : ∀ j,0<∑ i,q i*P j i)
    (weak : ∀ j,a j≤0)
    (optimal : ∀ b : V → ℝ,0<mass b → ∃ c d : I → ℝ,
      ∃ᶠ t : ℝ in 𝓝[>] 0,∃ j,0<t*a j+t^2*((∑ i,P j i*b i)-D j)+t^3*c j+t^4*d j) :
    let Z := {j : I // a j=0}
    ∃ (p : Z → ℝ) (k : ℝ),Law p ∧ 0<k ∧ mean p (fun j => D j.val)≤0 ∧
      ∀ i,(∑ j,p j*P j.val i)=k := by
  have hit (b : V → ℝ) (mb : 0<mass b) :
      ∃ j,a j=0 ∧ D j≤∑ i,P j i*b i := by
    obtain ⟨c,d,g⟩ := optimal b mb
    obtain ⟨j,u⟩ := frequently_exists.mp g
    obtain ⟨z,e⟩ := arcLimit _ _ _ _ (weak j) u
    exact ⟨j,z,sub_nonneg.mp e⟩
  obtain ⟨j,z,_⟩ := hit q mp
  let inst : Nonempty {i : I // a i=0} := ⟨⟨j,z⟩⟩
  refine flatLaw (fun i : {i : I // a i=0} => P i.val) (fun i => D i.val) q mp (fun i => rad i.val) ?_
  rintro ⟨b,mb,low⟩
  obtain ⟨l,h,e⟩ := hit b mb
  exact e.not_gt (low ⟨l,h⟩)

end AuditXIX
