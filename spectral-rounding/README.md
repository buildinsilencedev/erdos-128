# Erdős #128: Spectral sparse-half bound

The proof uses Lean 4.35.0-rc2 (compiler commit `11acb17ec6b07a8f9e9173e6845197929540936b`), Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and the repository’s independence-strip modules.

## Theorem and finite transfer

Let `μ` be a probability measure, and let `W` be a symmetric measurable kernel in `[0,1]` with a positive degree floor. Its ordered edge density is `ρ = ∫ W d(μ ⊗ μ)`. The stationary measure is `dπ = (d/ρ) dμ`. The operator `M` acts on real `L²(π)` via the normalized kernel `ρW(x,y)/(d(x)d(y))`. The clipped positive-side gap `γ` is one minus the maximum of zero and the supremum of the Rayleigh quotients on unit vectors orthogonal to the constant function. Set `λ_min = inf spectrum(M)`, `t = (1+λ_min)/γ`, and `v = sup_A |π(A)-μ(A)|` over measurable events.

`PositiveGraphon.spectral_half` proves, given `γ > 0` and `t ≤ 1/4`,

```text
β_μ ≤ ρ t / (2 (1 + max(0, t - 2v))²).
```

Here `β_μ` is the infimum of unordered kernel energy over measurable profiles in `[0,1]` of original mass one half. `PositiveGraphon.spectral_half_witness` constructs a feasible profile at that bound. `spectral_half_ae` applies when the range, symmetry, and floor hold almost everywhere, using a positive representative with the same density, stationary measure, and normalized kernel almost everywhere.

`finite_spectral_floorHalf` applies to a simple graph on `Fin n` with no isolated vertices, using the spectral data of its canonical equal-cell graphon. It gives a set of exactly `floor(n/2)` vertices whose unordered induced edge count is at most `(2 floor(n/2))²` times the displayed bound. The scale is `n²` for even order and `(n-1)²` for odd order. `finite_spectral_sparseFloorHalf` gives the exact budget `floor(n²/50)` when the real upper bound on the edge count is strictly below the first forbidden integer.

## Proof and the denominator correction

`L2Walk` and `NormalizedGraphon` construct the actual stationary, self-adjoint contraction. `HilbertKernel` and `KernelCompact` identify it with the norm limit of finite-rank rectangle-kernel operators. `BottomSpectrum` shifts the operator by the identity to find the least spectral value. The rounding hypothesis makes that spectral value negative, so compact Fredholm theory supplies its unit eigenvector. `WalkForms` and `SignRounding` derive the Dirichlet and projection estimates from the normalized walk.

The previous scalar lemma used the denominator `2(1+d²)`, where `d = max(0,t-2v)`. The requested denominator is `2(1+d)²`. The stronger `rescaled_half_bound_squared` compares the two rescalings when the original sign imbalance `b` is below `d`. The difference factors as `(d-b)((1+d)²-2t(2+d+b))`. Its second factor is nonnegative because `2t ≤ 1/2` and `b ≤ d`.

## Reproduce

With the repository's pinned Lean 4.35.0-rc2 on PATH, run:

```sh
bash verify.sh "$(mktemp -d)"
```

The script builds the pinned independence-strip dependency in a temporary directory, recompiles the spectral sources, compares the deterministic rational control outputs, and checks the transitive axiom allowlist. To reuse a verified compatible independence-strip build, set `ERDOS128_RELEASE_BUILD` to that build's root. Both reconstructed 16-class controls are supplemental checks, not premises of the Lean theorem.

The [expanded theorem signatures and axiom audit](BUILD-AND-AXIOMS.txt) cover 29 declarations. The result does not assert the spectral hypotheses for all triangle-free graphs and does not settle Erdős #128. The [repository provenance](../README.md#provenance) describes the research and formalization roles.
