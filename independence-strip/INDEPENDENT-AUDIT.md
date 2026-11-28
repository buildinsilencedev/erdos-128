# Independent source review of the finite independence strip

**Reviewer.** One independent GPT-6.2 Astra subagent configured at explicit Max reasoning.

**Verdict.** The formal statement and proof chain pass the independent source review. The theorem establishes an existential, fixed positive real width. This is an AI review of the indicated files and Lean output. The proof covers one range of the sparse-half conjecture.

## Statement and edge convention

Targets.lean, lines 8–24, places the real existential before all vertex types and graphs. The graph hypotheses are positive order, absence of a three-clique, and `(2/5 − η)n ≤ α(G)`. Division by positive order gives the ratio formulation. The target asks for a vertex set of natural cardinality `n / 2` with induced `edgeSet.ncard ≤ n^2 / 50`, also in the naturals. Mathlib represents simple-graph edges by `Sym2 V`. StripFiniteStability.lean, lines 96–130, instantiates the Type-0 witness, carries a maximum independent set to `Fin n` and transports the half back by an isomorphism of induced graphs. `Nat.card_congr ef.mapEdgeSet` preserves the unordered count.

SimpleGraphSparseBridge.lean, lines 14–63, stores precisely the increasing orientations, proves their induced count bijective to the filtered unordered edge finset and clears the denominator. RepresentativeEdit.lean, lines 196–239, proves the ordered hard-edit count is twice the unordered count, using the vanishing diagonal. SparseHalfTransfer.lean, lines 316–363, rounds with unit capacities and `m = n / 2`. MassTransfer.lean, lines 267–299, scales to mass m using `2m ≤ n` before integral saturation, so both parities and the original normalization are covered.

## From limit to the original finite graph

StripSequence constructs failures at widths `1/(j+1)`. The finite two-fifths result in StripBoundary gives a strict integer independence deficit on a failure. StripRounding, lines 107–127, deduces `j+1 ≤ 5n` and hence divergence of the orders. The compactness and overlay results in Graphon/Compactness and Graphon/Overlay yield actual measure-preserving equivalences on the interval with the limit fixed. The upper semicontinuity, half-energy continuity and finite estimates give independence `2/5` and unordered half-energy `1/50`. Kernel and finite ordered energies are divided by two in StepKernel.lean, lines 24–33.

StripRigidity.lean, lines 327–373, places the original kernel below its binary support and completed template, proves equality almost everywhere with finite incidence tests, and transfers the template structure to the original limit. StripFiniteStability.lean, lines 76–91, uses one positive tolerance below the two local radii. It takes `j = max N M` and uses `T = G (k j)`, the same comparison `e, he`, and the same original limit in each branch. The conclusion contradicts the stored failure of T.

StripHardLabels.lean, lines 37–122 and 126–261, gives the ordered L¹ bound of twice the number of template classes times the cut discrepancy. On a template column, the difference has a fixed sign on each of two measurable rectangles. The finite/template overlaps, multiplied by n, have row sums one and exact balanced column totals. Summing all products of overlap cells gives `n²` times the ordered L¹ error. Pairs from the same vertex cell are included with zero finite adjacency. FractionalTemplateAlignment picks minimum-loss rows and RepresentativeEdit's doubling identity converts the hard error to unordered edits.

For the cycle, cut radius `1/10^7` gives ordered L¹ error at most `10^-6`. With `b = ⌊n/5⌋ ≥ 100` and `n ≤ 6b`, the finite budget `8n²D ≤ b²/2500` holds. The archived cycle theorem rebalances the classes, retypes exceptional vertices and pays the added-edge cost with missing cycle edges before rounding. For Petersen, the two-subset labels are identified with the ten core labels by finite kernel decisions. At cut radius `δ/60`, each initial class has at least `9n/100` vertices and the unordered discrepancy is at most `δn²`. PetersenHost constructs a nonroot labeling, core capacities and small covering set and added degrees. PetersenTransfer uses the actual capacities in its twenty ordered witness profiles. Their mean cost is at most `n²/50`. Every missing host edge has mean weight at least `1/80`, which pays for added edges by the matching estimate in SparseHalfTransfer. Both repairs count the original graph's edges.

## Sources and provenance

I separately computed the import closure and compared each entry with PROOF-SOURCES.tsv. The final declaration uses 41 top-level project source modules, 33 Clebsch modules and 19 Graphon modules. A comment- and string-aware source scan found no theorem placeholders, new axioms, native decisions, unchecked declaration or kernel-bypass constructs in these sources. The finite enumerations use ordinary kernel `decide`. All ten external package checkouts matched the pinned revisions and had clean tracked files and no nonignored untracked Lean files.

I regenerated R2Hereditary.lean from the recorded source at commit `756a9d39895133cf0342809e9804355a66a91378`. The input SHA-256 was `776e68e99d5915d527f10b90283accbb20074384f1a9b53701e3bf6c76a57598` and the generated module SHA-256 was `7d8a4a4df57cbfe9152aa4f0e0cede4f8a41fcdf7816908875d0573f4de006ae`. All six Graphon patches applied to the pinned Git objects at `9f7be59fa754d260a544b4cfd83d6a5b94f7552e` and reproduced the frozen source bytes. The other thirteen Graphon files are byte-identical to that Apache-2.0 source. Both deterministic control scripts reproduced the recorded outputs, including cycle witnesses at orders 500 and 501. The reviewed toolchain was Lean 4.35.0-rc2, commit `11acb17ec6b07a8f9e9173e6845197929540936b`.

## Independent Lean result

A separate invocation of Lean 4.35.0-rc2 accepted the independently written ratio formulation with the two natural floors. Both `#print axioms` reports, for that formulation and for `Erdos128StripCompactness.existential_independence_strip_all`, returned exactly `propext`, `Classical.choice` and `Quot.sound`. An additional traversal read the kernel constants' types and theorem/definition bodies directly, bypassing Lean's exported axiom summaries. It reached 54,452 constants, including 41,603 theorem bodies and 10,553 definition bodies. It found the same three axioms, zero missing constants and zero unsafe constants.

The command was `lean -j 1 Walk.lean`, with the search path set to the pinned dependency objects and frozen project objects. This independent check complements the release builder's separate source-only project replay.

The archived traversal can be replayed after a build with `lake env lean -j 1 audit/Walk.lean`. The walker is a diagnostic outside the proof import graph.
