import FullCost
noncomputable section
namespace BlockGate
open Finset Classical Exchange ExactLaw
variable {I V : Type} [Fintype I] [Fintype V]

def poly (R : I → Finset V) (stable : Finset V → Prop) (k m : ℕ) (l : Finset V → ℝ)
    (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ (∑ i,x i)=(m : ℝ) ∧
  (∀ S, stable S → (S.card : ℝ) ≤ ∑ i, if Disjoint (R i) S then 0 else x i) ∧
  ∀ S, allowed k m S → PrefixOK x (price R S) (l S) (quota k S)

omit [Fintype V] in
theorem linearPoly (R : I → Finset V) (stable : Finset V → Prop) (k m : ℕ) (l : Finset V → ℝ) :
    ∃ (A : Type) (r : A → I → ℝ) (b : A → ℝ), ∀ x, region r b x ↔ poly R stable k m l x := by
  let A := I ⊕ Bool ⊕ {S // stable S} ⊕ ({S : Finset V // allowed k m S} × Bool)
  let data : A → (I → ℝ) × ℝ := Sum.elim (fun j => (fun i => if i=j then 1 else 0,0))
    (Sum.elim (fun b => if b then (fun _ => 1,m) else (fun _ => -1,-(m : ℝ)))
      (Sum.elim (fun S => (fun i => if Disjoint (R i) S.val then 0 else 1,S.val.card))
        (fun p => if p.2 then
          (fun i => if price R p.1.val i ≤ l p.1.val then 1 else 0,quota k p.1.val)
          else (fun i => if price R p.1.val i < l p.1.val then -1 else 0,-quota k p.1.val))))
  refine ⟨A,fun a => (data a).1,fun a => (data a).2,fun x => ?_⟩
  have neg (S : Finset V) :
      (∑ i, if price R S i < l S then -x i else 0) =
      -(∑ i,if price R S i < l S then x i else 0) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  constructor
  · intro h
    unfold region at h
    refine ⟨fun i => ?_,le_antisymm ?_ ?_,fun S t => ?_,fun S t => ⟨?_,?_⟩⟩
    · simpa [data,ite_mul] using h (.inl i)
    · simpa [data,sum_neg_distrib] using h (.inr (.inl false))
    · simpa [data] using h (.inr (.inl true))
    · simpa [data,ite_mul] using h (.inr (.inr (.inl ⟨S,t⟩)))
    · simpa [data,ite_mul,neg] using h (.inr (.inr (.inr (⟨S,t⟩,false))))
    · simpa [data,ite_mul] using h (.inr (.inr (.inr (⟨S,t⟩,true))))
  rintro ⟨n,mass,h,f⟩ (i|b|S|⟨S,b⟩)
  · simpa [data,ite_mul] using n i
  · cases b <;> simp [data,sum_neg_distrib,mass]
  · simpa [data,ite_mul] using h S.val S.property
  cases b
  · simpa [data,ite_mul,neg] using (f S.val S.property).1
  · simpa [data,ite_mul] using (f S.val S.property).2

abbrev Test (V : Type) (k m : ℕ) := {S : Finset V // allowed k m S}
def score (D : V → V → ℝ) (R : I → Finset V) (k m : ℕ) (l : Finset V → ℝ)
    (x : I → ℝ) (S : Test V k m) :=
  Q D (mark S.val)+dual x (price R S.val) (l S.val) (quota k S.val)

theorem gate (D : V → V → ℝ) (R : I → Finset V) (stable : Finset V → Prop)
    (k m : ℕ) [Nonempty (Test V k m)] (l : Finset V → ℝ) (B : ℝ) :
    (∃ p, Law p ∧ ∀ x, poly R stable k m l x → mean p (score D R k m l x) ≤ B) ↔
    ∀ x, poly R stable k m l x → ∃ S, score D R k m l x S ≤ B := by
  obtain ⟨A,r,b,e⟩ := linearPoly R stable k m l
  let q := fun S : Test V k m => Q D (mark S.val)+l S.val*quota k S.val
  let d := fun (S : Test V k m) i => max (l S.val-price R S.val i) 0
  have eq : score D R k m l = pay q d := by
    funext x S
    simp [score,pay,q,d,dual,←add_sub_assoc,mul_comm]
  simp only [eq,←e]
  exact minimax r b q d B

theorem strictWitness {D : V → V → ℝ} (sym : ∀ i j,D i j=D j i) (diag : ∀ i,D i i=0)
    (n : ∀ i j,0 ≤ D i j) (R : I → Finset V) (stable : Finset V → Prop)
    (k m : ℕ) [Nonempty (Test V k m)] (l : Finset V → ℝ) (B L : ℝ) (pos : 0 ≤ L)
    (drop : ∀ S i, i ∉ S → allowed k m S → allowed k m (insert i S) → l S-l (insert i S) ≤ L)
    (fail : ¬∃ p, Law p ∧ ∀ x, poly R stable k m l x → mean p (score D R k m l x) ≤ B+L/4) :
    ∃ x, poly R stable k m l x ∧ ∀ s z, Box (fun _ => 1) s →
      feasible x z ((k : ℝ)-∑ i,s i) → B < cost D (loadRow R z) s := by
  rw [gate] at fail
  push Not at fail
  obtain ⟨x,h,f⟩ := fail
  exact ⟨x,h,unrestricted sym diag n R k m x h.2.1 l B L pos drop (fun S a => f ⟨S,a⟩)⟩

theorem endWitness (D : V → V → ℝ) (R : I → Finset V) (stable : Finset V → Prop)
    (k m : ℕ) [Nonempty (Test V k m)] (l : Finset V → ℝ) (B : ℝ)
    (ok : ∃ p, Law p ∧ ∀ x, poly R stable k m l x → mean p (score D R k m l x) ≤ B)
    (x : I → ℝ) (h : poly R stable k m l x) :
    ∃ S : Test V k m, ∃ z, feasible x z (quota k S.val) ∧ cost D (loadRow R z) (mark S.val) ≤ B := by
  obtain ⟨S,u⟩ := (gate D R stable k m l B).mp ok x h
  obtain ⟨z,f,a⟩ := fill h.1 (h.2.2.2 S.val S.property)
  exact ⟨S,z,f,by rw [vertexCost,a]; exact u⟩

end BlockGate
