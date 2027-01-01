import Bridge

namespace Insertion
open Finset AstraA
variable {V : Type*} [Fintype V]

def Optimal (G : Graph V) (w : V → ℝ) (N : Finset V) (β δ : ℝ) :=
  ∀ u : V → ℝ, 0 ≤ u → M u = 1 → (∀ i, i ∉ N → w i = 0 → u i = 0) →
    Has G u (1/2) (β + δ*(∑ i ∈ N, (u i-w i)))

end Insertion
