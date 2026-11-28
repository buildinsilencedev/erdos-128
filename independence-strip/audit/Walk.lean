import StripFiniteStability
import Lean.Elab.Command

/-- Translate to the ratio form as an independent statement and check the two natural floors. -/
theorem independently_typed_strip.{u} :
    ∃ η : ℝ, 0 < η ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      0 < Fintype.card V → G.CliqueFree 3 →
      2 / 5 - η ≤ (G.indepNum : ℝ) / (Fintype.card V : ℝ) →
      ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
        (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 / 50 := by
  obtain ⟨η,hη,h⟩ := Erdos128StripCompactness.existential_independence_strip_all.{u}
  refine ⟨η,hη,?_⟩
  intro V _ G hn ht hnear
  exact h V G hn ht ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hnear)

#print axioms Erdos128StripCompactness.existential_independence_strip_all
#print axioms independently_typed_strip

open Lean Elab Command

private structure Traversal where
  seen : Std.HashSet Name := {}
  axioms : NameSet := {}
  missing : NameSet := {}
  unsafeConsts : NameSet := {}
  usedTheorems : Nat := 0
  usedDefinitions : Nat := 0

private partial def walk (env : Kernel.Environment) (n : Name) : StateM Traversal Unit := do
  if (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.find? n | modify fun s => {s with missing := s.missing.insert n}
  if ci.isUnsafe then modify fun s => {s with unsafeConsts := s.unsafeConsts.insert n}
  let visit (e : Expr) := e.getUsedConstants.forM (walk env)
  visit ci.type
  match ci with
  | .axiomInfo _ => modify fun s => {s with axioms := s.axioms.insert n}
  | .defnInfo d =>
    modify fun s => {s with usedDefinitions := s.usedDefinitions + 1}
    visit d.value
  | .thmInfo t =>
    modify fun s => {s with usedTheorems := s.usedTheorems + 1}
    visit t.value
  | .opaqueInfo v => visit v.value
  | .inductInfo i => i.ctors.forM (walk env)
  | _ => pure ()

run_cmd do
  let env := (← getEnv).checked.get
  let s := (walk env ``Erdos128StripCompactness.existential_independence_strip_all).run {} |>.2
  let axs := s.axioms.toArray.qsort Name.lt
  logInfo m!"uncached kernel-expression traversal: {s.seen.size} constants, {s.usedTheorems} theorem bodies, {s.usedDefinitions} definition bodies, axioms={axs}, missing={s.missing.toArray}, unsafe={s.unsafeConsts.toArray}"
  unless axs == #[``Classical.choice, ``propext, ``Quot.sound].qsort Name.lt && s.missing.isEmpty && s.unsafeConsts.isEmpty do
    throwError "axiom or safety mismatch"
