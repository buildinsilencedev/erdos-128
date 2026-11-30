# Reader’s guide: the independence strip for Erdős #128

**Main result.** There is a single constant η > 0 such that every nonempty triangle-free simple graph G on n vertices with α(G)/n ≥ 2/5 − η has a set of exactly ⌊n/2⌋ vertices inducing at most ⌊n²/50⌋ unordered edges. Here α(G) is the size of the largest independent set. The theorem does not give a numerical value of η.

[Section 5 of Razborov’s paper](https://arxiv.org/html/2104.09406v2#S5) asks if the 2/5 cutoff can be lowered by any fixed positive amount. This theorem gives an affirmative answer. It does not resolve the unrestricted sparse-half conjecture or claim priority.

## How the proof works

1. **Assume no positive strip works.** For widths tending to zero, choose finite counterexamples. The known result at 2/5 puts their independence ratios strictly below 2/5, so those ratios approach 2/5 from below. Because the deficit is at least 1/(5n), the orders tend to infinity. See [StripSequence](independence-strip/StripSequence.lean) and [StripRounding](independence-strip/StripRounding.lean).
2. **Take a limit.** Replace each adjacency matrix by a step kernel on a probability space. Cut compactness gives a subsequence, aligned with a triangle-free limit. Independence upper semicontinuity makes the limit's independence at least 2/5; continuity of the fractional half cost makes its cost at least 1/50. The boundary estimates force equality in both. See [StripLimit](independence-strip/StripLimit.lean) and [StripBoundary](independence-strip/StripBoundary.lean).
3. **Identify the boundary.** The equality and rigidity arguments show that a limit with these two boundary values is a balanced five-cycle or Petersen blow-up, including the original edge intensities. See [StripRigidity](independence-strip/StripRigidity.lean).
4. **Return to finite graphs.** Alignment with either template makes sufficiently late graphs close to it in edit distance. The two stability arguments find a sparse half measured on the original edges. Exact rounding gives the stated cardinality and edge bound for both parities. This contradicts the choice of the sequence. See [the finite theorem](independence-strip/StripFiniteStability.lean) and [the independent source review](independence-strip/INDEPENDENT-AUDIT.md).

## Verify or read further

- [Lean project and replay instructions](independence-strip/README.md). The final declaration is `Erdos128StripCompactness.existential_independence_strip_all`. See the [recorded build and axiom audit](independence-strip/BUILD-AND-AXIOMS.txt).
- [The 18.8% density theorem](AllUniverses.lean) is a separate end-to-end Lean result. It proves the exact sparse-half bound for ordered density 2e(G)/n² ≤ 47/250, with no independence hypothesis.
- [The three-color deletion counterexample](https://github.com/buildinsilencedev/triangle-free-three-color) is a separate problem, not a counterexample to Erdős #128.
- [Repository index](README.md) describes the other verified results and credits Louis Rodriguez / Build in Silence for workflow design and direction, GPT-6.2 Astra at Max for mathematical development and research strategy, and Codex for formalization and exact replay.

This guide summarizes existing proof artifacts. It does not add a Lean theorem or claim human peer review.
