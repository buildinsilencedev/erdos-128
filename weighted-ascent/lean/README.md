# Weighted ascent for Erdős #128

This standalone Lean project formalizes weighted ascent for every finite simple graph. Its only upstream Lean source file is the unchanged rounding module `clebsch/MassTransfer.lean`. The proof and rational control come from the [weighted-ascent note at commit f620003](https://github.com/buildinsilencedev/erdos-128-sparse-halves/tree/f6200033abf7061aace3637b3dd86bdb5eed0672/weighted-ascent).

## Statements

The exact Lean signatures and their transitive axiom lists are in `BUILD-AND-AXIOMS.txt`.

- `energy_eq_unordered` identifies the energy with a sum over `G.edgeFinset`.
- `ascent_of_certificate` gives strict ascent from a probability dual certificate `z` whose payoff is at most `4 * beta G w` on every feasible half.
- `primal_dual` identifies the primal value `T G w` as the least attained probability-dual value. Its proof separates the feasible degree vectors from the open upper orthant at the primal value, then normalizes the separating functional.
- `ascent_of_optimal_dual` gives strict ascent for a probability dual with payoff maximum equal to the primal value.
- `ascent_of_primal_bound` combines attainment with strict ascent for every probability minimizer of the dual objective.
- `covering_half_of_local_max` yields a single feasible half with every degree strictly above `4 * beta G w` at any positive interior local maximum on the probability simplex. This includes the interior maximum on a minimal above-budget support.

An optimal endpoint of an affine corner pattern has a strictly positive transfer-price gain. A feasible endpoint above beta stays above it by continuity. An infeasible endpoint has a neighborhood of infeasibility. There are finitely many patterns, so one neighborhood works for all of them, including when the distinguished coordinate limits to zero or to its capacity.

## Reproduce

From this directory, with Elan, Git, Bash, and Python 3 available:

```sh
bash verify.sh
```

`lean-toolchain` selects Lean 4.35.0-rc2. `lakefile.toml` and `lake-manifest.json` pin Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55` and fix its transitive package revisions. The script builds the standalone project, checks the six exact theorem signatures and their transitive axioms, and replays the released C5 plus two-edge-tail script twice. The two input files copied from the public commit are verified by SHA-256.

The mathematical scope is the weighted-ascent lemma, its exact duality statement, and its local-max consequence for a fixed graph.
