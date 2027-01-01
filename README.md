# Erdős #128 | Lean-verified research

**Project tally: sixteen published Lean 4 research result groups in Erdős #128, plus one separate three-color deletion result.** This tally refers to distinct project-level results, not the 1,156 audited declarations or a claim of priority. The separate [three-color deletion repository](https://github.com/buildinsilencedev/triangle-free-three-color) hosts the written proof and deterministic replay; its Lean formalization is not posted there.

[Start with the independence-strip reader’s guide](READERS-GUIDE.md).

This repository collects sixteen Lean 4 research result groups related to the [Erdős sparse-half conjecture (#128)](https://www.erdosproblems.com/128). Two prove the exact bound in specified regimes; the other fourteen are structural, conditional, variational, spectral, or equivalence results. **The full conjecture remains open.**

The conjecture asks whether every finite triangle-free simple graph on `n` vertices has a set of exactly `⌊n/2⌋` vertices inducing at most `⌊n²/50⌋` unordered edges.

| Result | What Lean verifies | Source and audit |
| --- | --- | --- |
| **1. Low-density theorem** | The exact sparse-half bound holds for every nonempty finite triangle-free graph with ordered density `2e(G)/n² ≤ 47/250 = 0.188`. | [Theorem](AllUniverses.lean) · [Build and axiom audit](BUILD-AND-AXIOMS.txt) |
| **2. Positive-width independence strip** | There exists one fixed `η > 0` such that the exact bound holds whenever `α(G)/n ≥ 2/5 − η`. The proof does not give a numerical width. | [Project](independence-strip/README.md) · [Theorem](independence-strip/StripFiniteStability.lean) · [Build and axiom audit](independence-strip/BUILD-AND-AXIOMS.txt) |
| **3. Weighted-ascent lemma** | Under the stated primal bound, a small reweighting along any optimal dual direction strictly raises the minimum fractional-half cost. Lean also proves minimax with dual attainment and a single covering half at a positive interior local maximum. This is a structural result, not another density range. | [Written proof](weighted-ascent/README.md) · [Lean project](weighted-ascent/lean/README.md) · [Build and axiom audit](weighted-ascent/lean/BUILD-AND-AXIOMS.txt) |
| **4. Graphon first-variation theorem** | Computes the right derivative of the true minimum fractional-half cost when new vertex types are inserted along independent neighborhoods. The inner price maximum and outer minimum are attained, including with tied or changing cheapest halves. | [Lean project](graphon-variation/README.md) · [Theorem](graphon-variation/Derivative.lean) · [Axiom audit](graphon-variation/axioms.txt) |
| **5. Spectral sparse-half bound** | A bound from the actual stationary graphon walk when the positive-side gap is positive and the spectral ratio is at most 1/4. Lean checks the graphon witness and the exact finite floor-half transfer under its stated hypotheses. | [Lean project](spectral-rounding/README.md) · [Graphon theorem](spectral-rounding/SpectralRounding.lean) · [Finite theorem](spectral-rounding/FiniteSpectral.lean) · [Axiom audit](spectral-rounding/BUILD-AND-AXIOMS.txt) |
| **6. Quantitative independent-set expansion** | A hypothetical strict weighted counterexample with proper-support heredity has `4/25 < α < 2/5` and every nonempty independent set has neighborhood mass strictly greater than `3w(I)/(5α)`; a symmetric edge-supported fractional transport reserve is also proved. | [Checkpoint](expansion-transport/README.md) · [Expansion](expansion-transport/A/Expansion.lean) · [Reserve](expansion-transport/A/Reserve.lean) |
| **7. Bounded movable-marginal transport** | Under the same counterexample hypotheses, every profile within the stated moving-marginal radius admits real flow on actual graph edges with simultaneous lower and upper bounds. The rectangle cuts, quota bounds, exact independent-exchange identity, finite-column reduction and packing certificate soundness also compile. Existence of a sufficient packing universally is **open**. | [Rectangle theorem](expansion-transport/B/Rectangle.lean) · [Flow](expansion-transport/B/Flow.lean) · [Conditional bridge](expansion-transport/Bridge.lean) · [Axiom audit](expansion-transport/logs/axioms.log) |
| **8. Global near-extremal reduction** | A strict failure yields finite saturated near-extremizers with quantitative expansion, bounded transport, and a common independent insertion law. A uniform vanishing-error packing bound would imply the full finite conjecture with exact floors. The required universal bound remains open. | [Reduction](near-extremal/lean/Reduction.lean) · [Exact obstruction](near-extremal/lean/Alternative.lean) |
| **9. Pooled scalar price-schedule theorem** | Legal exchanges tagged by their own minimizing corners may pool resources by price threshold. Lean checks the uniform soundness bound, exact common monotone dual, and conditional implication to the conjecture. Universal schedule exclusion is open. | [Soundness](near-extremal/lean/Grid.lean) · [Dual](near-extremal/lean/MixLP.lean) · [Conditional theorem](near-extremal/lean/Close.lean) |
| **10. Conflict-tolerant insertion law** | One finite law on exact, possibly near-minimizing halves satisfies simultaneous fractional-profile insertion pressure with explicit conflict error and bounded mean excess, as well as capacitated cut inequalities. Flow extraction and generation of target-scale legal exchange gain are not formalized. | [Common law and capacitated cut](near-extremal/lean/Cuts.lean) · [Audit report](near-extremal/checkpoint/README.md) |
| **11. Joint-occupancy and marked exchange laws** | Conditional simultaneous joint coverage, pruning and marginal restrictions, and the exact marked schedule contradiction; universal production of sufficient legal gain remains open. | [Marked](audited-cumulative/lean/Marked.lean) · [Uniform closure](audited-cumulative/lean/Uniform.lean) |
| **12. Exact randomized scalar criterion** | An equivalent finite probability test for the sparse-half statement, with both floors and parity cases; the sharp universal success bound is still open. | [Separation](audited-cumulative/lean/Separation.lean) · [Integer transfer](audited-cumulative/lean/IntegerTest.lean) |
| **13. Legal signed displacement and transport repair** | Real exact-quota joint displacement and signed interaction identities, complete-plan comparisons and the split/twin construction; universal strict descent remains open. | [Uniform displacement](audited-cumulative/lean/UniformX.lean) · [Complete plan](audited-cumulative/lean/CompleteX.lean) |
| **14. Individual quota repair and sharp equality structure** | Universal individual repair and price-hull bounds, plus the positive-gap sharp equality constraints (81)–(85); the full exclusion argument is not a Lean theorem. | [Sharp bound](audited-cumulative/lean/Sharp13.lean) · [Hull](audited-cumulative/lean/Hull13.lean) · [Shape](audited-cumulative/lean/Shape13.lean) |
| **15. Deletion/refill pressure and oriented flow** | Universal pressure at genuine minima, arbitrary endpoint charges, orientation-dependent capacitated demand flow, absolute variation and original-edge two-block interaction inequalities. | [Pressure](audited-cumulative/lean/Pressure15.lean) · [Dual](audited-cumulative/lean/Dual15.lean) · [Flow](audited-cumulative/lean/Flow15.lean) |
| **16. Conditional equality-face and reserve mechanisms** | Exact free-quota movement identities, component-local signed corrections and reserve lemmas, under explicitly stated face or graph hypotheses. The regular equality-boundary existence theorem and universal escaping half are not Lean-proved. | [Wall](audited-cumulative/lean/Wall16.lean) · [Contact](audited-cumulative/lean/Contact16.lean) · [Reserve](audited-cumulative/lean/Reserve16.lean) |

**Latest cumulative checkpoint (January 1, 2027):** [source, audit and reproduction instructions](audited-cumulative/README.md). Codex XVI completed the pinned build and checked **1,156 named declarations across 185 proof-source files**, adding 700 declarations to the previous public checkpoint. The published source and archived transitive axiom reports were verified against the frozen checkpoint. The full conjecture remains open; the private, paper-level arguments are not published as Lean results.

**Earlier cumulative checkpoint (December 31, 2026):** [source, audit and replay](near-extremal/README.md). The project compiles 50 proof modules with 456 audited public declarations (including definitions), 275 more than the preceding 181-declaration checkpoint. Only the standard axioms occur; the archived exact replays passed. These results are structural/conditional; no proof of the unrestricted sparse-half conjecture is claimed. The later joint-occupancy results appear in the January 1 checkpoint.

**Earlier December 31, 2026 expansion/transport checkpoint:** the new standalone project has 14 proof modules and 181 audited public declarations (179 use only the three standard axioms, two use none). Exact rational primal/dual checks passed 109 control minima plus 947 sweep/stress minima; counts may overlap. These are structural implications, not an unrestricted sparse-half proof.

The first two results use exact floors for both vertex-set size and edge count and cover even and odd orders. The audited Lean statements use only `propext`, `Classical.choice`, and `Quot.sound`.

## Paper proofs with exact rational replay

The [two singly deleted ordinary index-two Vega templates](vega-index-two/README.md) satisfy the exact sparse-half bound under the stated template degree inequalities. This paper proof and deterministic rational replay are separate from the sixteen published Lean-verified result groups above. To reproduce the certificate, run `(cd vega-index-two && python3 -B verify.py)`.

The [intact ordinary Vega family](vega-intact-ordinary/README.md) satisfies the same exact sparse-half bound for every index i ≥ 2 if each weighted degree is at least one-third of the total mass. This is an independent paper proof with exact replay, not a Lean formalization or a priority claim. Run `(cd vega-intact-ordinary && python3 -B verify.py)`.

## Reproduce

Install [Elan](https://github.com/leanprover/elan) or put the pinned Lean 4.35.0-rc2 toolchain on your PATH. Each project has a pinned Lake manifest. The scripts use Bash, Git, Python 3, and GNU coreutils; the density and independence-strip scripts also use curl.

Run each command from a checkout of this repository:

~~~sh
bash verify.sh                                # 1. Low-density theorem
(cd independence-strip && bash verify.sh)    # 2. Independence strip
(cd weighted-ascent/lean && bash verify.sh)   # 3. Weighted ascent
(cd graphon-variation && bash verify.sh "$(mktemp -d)") # 4. Graphon first variation
(cd spectral-rounding && bash verify.sh)     # 5. Spectral sparse-half bound
(cd expansion-transport && bash verify.sh) # 6–7. Expansion and transport; exchange certificate
(cd near-extremal && bash verify.sh)       # 8–10. Full cumulative Lean checkpoint
(cd near-extremal && bash replay-only.sh)  # Historical exact arithmetic and archived audit
(cd audited-cumulative && bash verify-audit.sh) # 11–16 and cumulative archived audit
(cd audited-cumulative && bash verify-build.sh) # Rebuild latest pinned Lean source
~~~

For the original density checkpoint, see the [release notes at the original commit](https://github.com/buildinsilencedev/erdos-128/blob/43c2a83dd769287e88c9b2cdc0efdb26d2ad9e32/README.md) and its [dependency notices](NOTICES.md). The density theorem uses the compiled pinned R2 hereditary proof, not an assumed hereditary bound.

## Related conjecture: three-color deletion

A [separate repository](https://github.com/buildinsilencedev/triangle-free-three-color) documents a Higman–Sims counterexample to Conjecture 2.1 of Balogh, Clemen and Lidický as stated in [arXiv v1](https://arxiv.org/html/2203.15764#S2.SS1). This is a written proof with exact replay, not a Lean result or a solution to Erdős #128. No priority claim is made.

## Provenance

Louis Rodriguez / Build in Silence designed and directed the multi-agent research workflow. GPT-6.2 Astra at Max reasoning developed mathematical arguments and guided research strategy for the earlier checkpoints. GPT-6.3 Astra Pro developed the expansion, transport, near-extremal, price-schedule, conflict-tolerant, joint-law, scalar-criterion, signed quota, pressure and equality-face arguments, independently formalized and audited by Codex (GPT-6.3 Astra Medium). Codex formalized the proofs in Lean and ran the deterministic replays. The pinned Lean builds and transitive axiom audits are the formal verification. This repository does not claim human peer review, priority, or a solution to the full conjecture.
