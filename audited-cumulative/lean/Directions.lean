import Contacts
noncomputable section
namespace ExactLaw
open Finset Classical
variable {V S I J : Type} [Fintype V] [Fintype S] [Fintype I] [Fintype J]

def score (R : V → S → ℝ) (X : I → S → ℝ) (h : V → ℝ) (L : I → ℝ)
    (a : J → ℝ) (B : J → S → ℝ) (s : S) :=
  (∑ i,L i*X i s)-(∑ i,h i*R i s)-(∑ j,a j*B j s)

omit [Fintype S] in
theorem concat (R : V → S → ℝ) (X : I → S → ℝ)
    (h : J → V → ℝ) (L : J → I → ℝ) (a z : J → ℝ) (B : J → S → ℝ) (s : S) :
    (∑ j,z j*((∑ i,L j i*X i s)-(∑ i,h j i*R i s)-a j*B j s)) =
    score R X (fun i => ∑ j,z j*h j i) (fun i => ∑ j,z j*L j i)
      (fun j => z j*a j) B s := by
  simp only [score,mul_sub,mul_sum,sum_sub_distrib,sum_mul,mul_assoc]
  rw [sum_comm (f:=fun j i => z j*(L j i*X i s)),sum_comm (f:=fun j i => z j*(h j i*R i s))]

def Allowed (up down : I → Prop) (L : I → ℝ) :=
  ∀ i, (¬up i → L i ≤ 0) ∧ (¬down i → 0 ≤ L i)

omit [Fintype I] in
theorem rates (up down : I → Prop) (h : J → V → ℝ) (L : J → I → ℝ) (a z : J → ℝ)
    (ok : ∀ j, Allowed up down (L j)) (n : ∀ j, 0 ≤ a j) (p : ∀ j, 0 ≤ z j)
    (mass : ∀ j, (∑ i,h j i)+a j=0) :
    Allowed up down (fun i => ∑ j,z j*L j i) ∧ (∀ j, 0 ≤ z j*a j) ∧
      (∑ i, ∑ j,z j*h j i)+(∑ j,z j*a j)=0 := by
  refine ⟨fun i => ⟨fun e => sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (p j) ((ok j i).1 e),fun e => sum_nonneg fun j _ => mul_nonneg (p j) ((ok j i).2 e)⟩,
    fun j => mul_nonneg (p j) (n j),?_⟩
  rw [sum_comm,←sum_add_distrib]
  simp only [←mul_sum,←mul_add,mass,mul_zero,sum_const_zero]

theorem simultaneous [Nonempty S] {F : Type} (up down : I → Prop)
    (R : V → S → ℝ) (X : I → S → ℝ) (B : F → S → ℝ)
    (direction : ∀ (J : Type) [Fintype J] (h : V → ℝ) (L : I → ℝ)
      (a : J → ℝ) (f : J → F), Allowed up down L → (∀ j, 0 ≤ a j) →
      (∑ i,h i)+(∑ j,a j)=0 → ∃ s, score R X h L a (fun j => B (f j)) s ≤ 0) :
    ∃ p, Law p ∧ ∀ (h : V → ℝ) (L : I → ℝ) (a : ℝ) (f : F),
      Allowed up down L → 0 ≤ a → (∑ i,h i)+a=0 →
      mean p (fun s => (∑ i,L i*X i s)-(∑ i,h i*R i s)-a*B f s) ≤ 0 := by
  let D := {d : (V → ℝ) × (I → ℝ) × ℝ × F //
    Allowed up down d.2.1 ∧ 0 ≤ d.2.2.1 ∧ (∑ i,d.1 i)+d.2.2.1=0}
  let A := fun (d : D) s => (∑ i,d.val.2.1 i*X i s)-(∑ i,d.val.1 i*R i s)-d.val.2.2.1*B d.val.2.2.2 s
  suffices g : ∃ p, Law p ∧ ∀ d, mean p (A d) ≤ 0 by
    obtain ⟨p,n,b⟩ := g
    exact ⟨p,n,fun h L a f l e m => b ⟨(h,L,a,f),l,e,m⟩⟩
  apply separate
  intro u z nz
  let h := fun j : u => j.val.val.1
  let L := fun j : u => j.val.val.2.1
  let a := fun j : u => j.val.val.2.2.1
  let f := fun j : u => j.val.val.2.2.2
  obtain ⟨l,n,m⟩ := rates up down h L a z (fun j => j.val.property.1)
    (fun j => j.val.property.2.1) nz (fun j => j.val.property.2.2)
  obtain ⟨s,b⟩ := direction u _ _ _ f l n m
  exact ⟨s,(concat R X h L a z (fun j => B (f j)) s).le.trans b⟩

theorem stationarity [Nonempty S] {F : Type} [Nonempty F] (up down : I → Prop)
    (R : V → S → ℝ) (X : I → S → ℝ) (B : F → S → ℝ)
    (direction : ∀ (J : Type) [Fintype J] (h : V → ℝ) (L : I → ℝ)
      (a : J → ℝ) (f : J → F), Allowed up down L → (∀ j, 0 ≤ a j) →
      (∑ i,h i)+(∑ j,a j)=0 → ∃ s, score R X h L a (fun j => B (f j)) s ≤ 0) :
    ∃ p, Law p ∧ (∀ i j, mean p (R i)=mean p (R j)) ∧
      (∀ i f, mean p (R i) ≤ mean p (B f)) ∧
      (∀ e, up e → mean p (X e) ≤ 0) ∧ (∀ e, down e → 0 ≤ mean p (X e)) := by
  obtain ⟨p,h,l⟩ := simultaneous up down R X B direction
  let f := Classical.arbitrary F
  have zero : Allowed up down (fun _ => 0) := fun _ => ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have le (i j : V) : mean p (R i) ≤ mean p (R j) := by
    have m := l (fun k => (if k=j then 1 else 0)-(if k=i then 1 else 0)) _ 0 f zero le_rfl
      (by simp [sum_sub_distrib])
    simp only [zero_mul,sum_const_zero,sub_mul,ite_mul,one_mul,sum_sub_distrib,
      sum_ite_eq',mem_univ,ite_true,sub_zero,zero_sub,neg_sub] at m
    rw [diff] at m
    exact sub_nonpos.mp m
  refine ⟨p,h,fun i j => le_antisymm (le i j) (le j i),?_,?_,?_⟩
  · intro i g
    have m := l (fun k => if k=i then -1 else 0) _ 1 g zero zero_le_one (by simp)
    simp [ite_mul] at m
    rw [diff] at m
    exact sub_nonpos.mp m
  · intro i hi
    have ok : Allowed up down (fun k => if k=i then 1 else 0) := by
      intro k
      by_cases e : k=i <;> simp [e,hi]
    simpa [ite_mul] using l (fun _ => 0) _ 0 f ok le_rfl (by simp)
  intro i hi
  have ok : Allowed up down (fun k => if k=i then -1 else 0) := by
    intro k
    by_cases e : k=i <;> simp [e,hi]
  simpa [mean,ite_mul] using l (fun _ => 0) _ 0 f ok le_rfl (by simp)

end ExactLaw
