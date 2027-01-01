# Erdős #128 · Quantitative expansion and bounded transport

**Status.** The structural implications and the soundness of the proposed certificates passed Lean. The existence of a packing meeting (9) remains open. This checkpoint contains no proof or counterexample to the sparse-half conjecture. This is a standalone added checkpoint; the earlier releases are unchanged.

## Reproduce

Use Lean 4.35.0-rc2 with Lake, Python 3.12 (available as both python and python3), Git, curl and standard GNU tools. Run `bash verify.sh` from the unpacked directory. It checks the archive manifest when present, copies source and tests to a fresh directory, builds all 14 proof modules, then runs Audit.lean and the exact arithmetic entry point. It leaves its fresh directory for inspection. With a normal elan installation it uses lake-manifest.json to obtain dependencies. The tested cloud run used ASTRA_SOURCES pointing to the unpacked Mathlib root with dependencies in its .lake/packages, plus the pinned Lean bin on PATH. In that mode provenance.py checks Git tree IDs against each pinned GitHub commit before Lake uses local path overrides. It excludes .lake, .git, the local override file and a generated ProofWidgets lockfile hash. Neither mode edits a release. The ordinary Git download branch was not exercised here.

For the saved arithmetic certificates alone run `sh C/replay.sh`. The original entry point is `python -I -B erdos128_replay.py`. No solver is needed to verify the archived certificates. Generator dependencies and non-exhaustive screens are documented in C/REPORT.md.

The integrated logs include the Lean version and source checks in logs/entry.log, the full build, all public statements and definitions with transitive axiom reports in logs/axioms.log, and exact test output in logs/controls.log. Audit covers 181 public declarations, including 179 with only propext, Classical.choice and Quot.sound and two with no axioms. Proof dependencies of private helpers are included transitively. The proof modules use no assumed external theorem, placeholder, or native decision procedure. The hypotheses in each implication still matter.

## Source and scope

The original paper note and replay script are included as historical research inputs. The Lean status of their mathematical statements is documented below; their original contents are unchanged. The open exchange-packing existence gate is not asserted as a theorem.

* erdos128_transport.md, 24519 bytes
* erdos128_replay.py, 8826 bytes
* Prior [public checkout](https://github.com/buildinsilencedev/erdos-128/tree/40f7890daecdef8455e68ffeea1294b1b0d689e6), inspected as an archive. Its root SHA256SUMS passed. The weighted-ascent project supplied the toolchain and Lake dependency manifest. No prior research theorem is imported here. The pinned Mathlib revision is 065356127b1dc0016f66b7283ce0ce2c4055aa55.

## Provenance

Louis Rodriguez / Build in Silence directed the research workflow. GPT-6.3 Astra Pro developed the global paper arguments, and Codex (GPT-6.3 Astra Medium) independently formalized and audited them. No claim of human peer review, novelty, or priority is made.

For public release, only this README has been edited to omit private file references and clarify scope; Lean sources, dependency pins, replay files and logs are unchanged from the audited archive.

## Lean results

* A/Expansion.lean proves the quantitative weighted estimate in the needed range from first principles, following Razborov §4.5. It proves (4), the strict α interval and (3). A/Reserve.lean proves the separate symmetric floor, including the regular case. See A/Audit.md. No literature assumption remains in these theorems.
* Quota.lean proves (5) at arbitrary nonnegative mass, using just the half bound at that same weighting. The independent proof below bypasses the source's recursive split.
* B/Rectangle.lean proves (2), the strict endpoint and (1) for every admissible profile. This includes overlap, same-selection restoration, all five scalar regimes and a real transport proof. See B/README.md. The reverse equivalence is checked on paper only.
* Exchange.lean proves the exact identity, feasibility, valid price at a minimum, (8), weak duality and both sufficiency tests. It works for nonnegative symmetric zero-diagonal real matrices where required. Corners.lean proves attainment at a saturated/split half over every finite probability vector.
* Columns.lean and FiniteLP.lean prove finite reduction. Encode the two sides by (a,t−b) in a box of caps (s,t) with fixed total mass |t|. Two free coordinates admit opposite shifts to both endpoints. Boundary coordinates stay fixed, so no support is enlarged. For a selected and an available coordinate the cross term bends upward. The same-side coefficient vanishes. The weighted children preserve both resource vectors. Repeating strictly decreases the number of free coordinates along each branch. This also handles equal masses, simultaneous endpoint hits and split labels. Vertex codes record zero and free coordinates, leaving at most one entry determined by total mass. Exchange.finite_reduction preserves coefficient sum and weakly increases gain. Exchange.lift_dual allows an extra constant for the cap-four dual.
* Bridge.lean checks the cost convention across the graph and matrix models. Checkpoint.Proper quantifies over all nonnegative weightings omitting a vertex. This implies the weaker subweight hypothesis used internally. Checkpoint.obstruction proves that a strict failure with heredity would satisfy the interval, transport and expansion and violate the gate. Checkpoint.conditional is an implication with the proposed step as an explicit parameter. No existence assumption is hidden in A or B.

## A shorter verification of the large-quota lemma

Let m be total mass and a maximum independent mass. If m=0 the half already works. When a≤2m/5 it suffices to reach 3m/5 at cost m²/20. Additional mass costs at most a per unit by the degree bound. If Q(w)≤7m²/40 then the sharper first part of (4) at v=m/10 costs at most 239m²/5000. Otherwise some edge has degree sum above 7m/10. Indeed if every edge has degree sum at most b then summing over edges and completing the square about b/2 gives Q(w)≤mb/4.

Take its two disjoint independent neighborhoods X,Y and remainder R of mass r. Complete X of mass x by fraction (3m/5−x)/r of R, and similarly for Y. Both fractions lie in [0,1]. If the first completion costs more than m²/20 then E(X,R)+Q(R)>r(4x/5−2m/25), since (3m/5−x)(4x/5−2m/25)≤m²/20 by a square. Adding the parallel inequality for Y contradicts E(R,w)≤2mr/5. This covers all small a without any induction.

For 2m/5<a<m/2, choose a maximum independent weight X and a disjoint portion D of mass m−2a priced into X at most a/2. The higher-price points are independent by disjoint neighborhoods, so enough mass exists. Use X+D, weighted Mantel on D and the degree bound for further additions. The gap to the target is (m−2a)(h−m+a)/2≥0. For a≥m/2 thin or extend X, costing at most a max(0,h−a). The original recursive argument is not a Lean dependency.

## What remains

The missing universal statement is exactly `∀ G, Checkpoint.ConjecturedStep G` with arbitrary finite vertex type. On a saturated triangle-free graph with positive probability weights, all proper reweightings affordable, 4/25<α<2/5, (1) and (3), some minimizing corner must admit a legal packing reaching sᵀAw−2/25. The finite LP has an attained maximum on paper after dropping the zero column, since every remaining coefficient is bounded by a positive resource use. Lean uses equivalent feasibility directly. For a minimum every packing has gain at most sᵀAw−4β. The difference from this upper bound must therefore be at most 2/25−4β. The upper bound by itself cannot supply such a packing.

C/REPORT.md details a family with all base hypotheses and positive optimal margin tending to zero. Its exact dual is strictly cheaper than the natural price dual. Thus no uniform additive improvement can hold, and simply identifying the packing value with the price upper bound fails. Neither fact disproves the gate or establishes equivalence with affordability. C5 and Petersen hit equality outside the strict interval. The other three controls give strictly positive margins. All 109 control minima, 917 sweep minima and 30 stress minima were checked by exact primal and dual certificates. These counts describe tests and can overlap. The external manuscript inputs concerning arbitrary reweightings on controls were not independently formalized. The eight-vertex family uses its own pentagon proof.

The original problem's minimum-order and blowup reductions and the extra joint-stationarity refinement have no Lean claim here. On paper, saturation can be taken before applying the proper-support hypothesis by minimizing order over all failures first. At an interior maximum with β>0 the separating-vector argument for the common upper price law works because there are finitely many corner patterns, and each pattern is affine on its feasible region. A fixed limiting pattern yields the lower first-order estimate in §7 even at a split degeneracy. Positivity uses an available vertex at the upper price and an occupied neighbor. Nothing in that argument produces a packing on a corner of the law. The computational tests do not presume interior optimality or combine different laws.
