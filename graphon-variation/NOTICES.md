# Provenance and copied-source notices

Louis Rodriguez / Build in Silence designed and directed the multi-agent research and verification workflow. The mathematical development, Lean formalization and rational checks were AI-generated, with AI-assisted audit and deterministic Lean verification. This record claims no human peer review or priority.

All Lean modules in this archive are byte-for-byte copies of the audited project sources. CutContinuity.lean, EqualCellLift.lean, KernelSemantics.lean, PositiveSupport.lean, ProductLimits.lean, StepIndependence.lean, StepKernel.lean and WeakIndicators.lean are project-authored support modules copied from the Lean independence-strip development. Their checked source hashes are recorded in PROOF-SOURCES.tsv. The proof uses Mathlib's APIs. No sources from Cameron Freer's Graphon library or from the Open Math Agents R2 reductions are included or required.

The two replay files retain the audited control procedures unchanged, split from the combined replay into separate command-line entries. Their expected outputs are the matching parts of the verified combined log. The release verifier preserves the audit and adds publicly pinned checkout acquisition. The Lake manifest's project name is aligned with the variation package. All dependency revisions are preserved, including the explicit LeanArchitect revision that backs the relative path declaration.

The Lean toolchain and library packages are acquired separately under each upstream project's terms. Every fetch URL and exact commit is in dependency-pins.tsv. In particular, Mathlib is Apache-2.0 at commit 065356127b1dc0016f66b7283ce0ce2c4055aa55, and LeanArchitect is Apache-2.0 at commit d9013cc08bd2b5483e837368dfa4cc7ead92a5c2. This packet records origins and does not change any project's licensing terms.

[Lean license](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/LICENSE) · [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/LICENSE) · [LeanArchitect license](https://github.com/hanwenzhu/LeanArchitect/blob/d9013cc08bd2b5483e837368dfa4cc7ead92a5c2/LICENSE)
