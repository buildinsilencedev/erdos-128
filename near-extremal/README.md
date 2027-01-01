# Near-extremal reduction, pooled price schedule, and conflict-tolerant insertion

Three further **Lean-verified structural results** for Erdős #128. The full conjecture remains open.

1. [Near-extremal reduction](lean/Reduction.lean): finite saturated penalized extremizers, expansion and transport, common independent insertion law, and the vanishing-modulus conditional implication to the full finite conjecture, including exact floors. [Exact obstruction](lean/Alternative.lean).
2. [Scalar price-schedule reduction](lean/Close.lean): pooled [threshold soundness](lean/Grid.lean), one common nonnegative monotone schedule and [exact strict dual](lean/MixLP.lean). Uniform exclusion of all cheap covering schedules remains unproved.
3. [Conflict-tolerant insertion law and capacitated cut](lean/Cuts.lean): one finite law on exact (not necessarily optimal) halves works against all fractional profiles, with bound `5t+Q(Wf)/t³` and mean excess `≤10t²`. The cut inequalities are verified; network flow extraction and the generation of sufficient same-origin exchange gain are not formalized here.

The cumulative independent audit used Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. **456 audited public declarations across 50 proof files**, including definitions, compared with 181 in the preceding published checkpoint. Only propext, Classical.choice and Quot.sound occur. All archived exact replays passed. See [final build log](checkpoint/logs/final-build.log), [axiom audit](checkpoint/logs/final-axioms.log), [detailed pressure audit](checkpoint/README.md), [paper note](checkpoint/Erdos128-Pressure.md), [pressure replay](checkpoint/logs/pressure.log) and [public packaging provenance](PACKAGING.md).

The direct Lean source tree is under [lean/](lean/). The nested checkpoint archive contains the earlier stages and exact certificate scripts. To reproduce full verification with the pinned toolchain, Bash, Python 3, unzip, GNU tools and dependencies installed:

```sh
bash verify.sh
```

The original audit used a separately pinned Mathlib source tree via ASTRA_SOURCES. See the checkpoint README for setup and scope. The direct source modules can also be browsed here; the archive-based reproduction is the original tested path. Neither the 456 declarations nor the number of exact controls claims 456 independent research theorems. No priority or full-conjecture proof is claimed.

For an offline check of the exact arithmetic replays, manifests and archived axiom audit (not a fresh Lean kernel build), run `bash replay-only.sh`.
