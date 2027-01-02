# Cumulative Lean audit — January 1, 2027

This checkpoint publishes the independently verified Lean source through Codex XXV: 1,650 named declarations across 233 proof-source files (excluding the generated Audit.lean). It adds 494 declarations and 48 files to the previous 1,156-declaration Codex XVI public checkpoint. It is not an unrestricted proof of Erdős #128.

The source is reconstructed from the immutable, checksum-verified audit checkpoints, preserving original Lean source bytes; the generated Audit.lean matches the audited declaration list byte for byte. The archived build and transitive axiom report come from the independent pinned Codex build. The published source was checked against that exact report; this is distinct from rebuilding Lean during the publication step.

## Selected verified results
- Conditional joint-occupancy and marked exchange construction (Marked, Prune, Marginal, Uniform); universal gain production remains open.
- Exact randomized scalar test equivalence (Separation, IntegerTest, Experiment), including both integer floors. The required universal probability inequality remains open.
- Legal signed displacement and exact interaction/quota identities (UniformX, DiscrepancyX, CompleteX).
- The individual repair bound, price-hull bound and sharp positive-gap equality structure (Sharp13, Hull13, Shape13); the general equality exclusion argument is not part of this Lean claim.
- Universal deletion/refill pressure, arbitrary endpoint charges, orientation-dependent capacity flow, directed incidence and two-block interaction (Extension15, Pressure15, Charges15, Dual15, Flow15, Moments15).
- Conditional equality-face quota identities, component quota correction, reserve bounds and algebraic boundary lemmas (Wall16, Contact16, Reserve16, Boundary16). Existence of a regular equality boundary from any strict counterexample and the full anchor stability theorem are not formally verified and are not included as proved results. No universal escaping half has been established.

- XVII–XXII: common-donor, seam, joint transition, connected-change, premium contact, hereditary and product-dual components, conditional on the actual hypotheses in the Lean source. The full graph and analytic optimizer assembly remains paper-level.
- XXIII: larger-quota extension X1–X2 proved in Lean; bounded certificate normalization and finite contradiction components; fixed-point existence and universal equivalence remain paper-level.
- XXIV: finite separation conditional on pointwise eligibility; scalar cover and quota-reserve inequalities. Graph-specific eligibility, cover assembly and final payment bound remain open or paper-level as identified in the audit.
- XXV: both quota repairs, quotient lifting, scalar expansion cases, robust matching and half-integer rigidity window. Narrow-budget implication, stationary reserve and ninefold capped radius are independently paper-reviewed; full assembly is not Lean-proved. Neither response branch is excluded universally.

[XXV archived build](audit/xxv-build.log) · [Transitive axioms](audit/xxv-axioms.log) · [New XXV declarations](audit/xxv-new-declarations.txt) · [XVII–XXV source hashes](audit/sources-17-25.tsv) · [Checkpoint provenance](audit/checkpoint-provenance.txt).

## Reproduce
Pinned Lean 4.35.0-rc2 and Mathlib revision 065356127b1dc0016f66b7283ce0ce2c4055aa55. Install Elan and Python 3, then:
```sh
bash verify-audit.sh     # checksum/source scan and archived transitive audit
bash verify-build.sh     # pinned clean Lean rebuild and fresh transitive audit
```

The audit allows only propext, Classical.choice and Quot.sound and rejects proof placeholders/bypasses. Exact computational replays were independently run during the original private audits; this public checkpoint contains the Lean source and archived kernel evidence, not the private manuscripts or complete replay packages.

The independent proofs were produced by GPT-6.3 Astra Pro and formalized and checked by Codex under Louis Rodriguez / Build in Silence's direction. No human peer-review, novelty, or full-conjecture claim is made.
