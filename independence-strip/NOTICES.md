# Provenance and source notices

[`PROOF-SOURCES.tsv`](PROOF-SOURCES.tsv) records the SHA-256 of each Lean proof source and identifies origin and modifications. [`SHA256SUMS`](SHA256SUMS) checks the files in the archive, including the configuration, verification code, audit and documentation.

## Vendored and ported source

The `Graphon/` modules come from Cameron Freer's Graphon library at commit `9f7be59fa754d260a544b4cfd83d6a5b94f7552e` under Apache-2.0. The six files marked modified in the source manifest are distributed as labeled compatibility patches and reconstructed from pinned upstream bytes during verification. Original notices are retained. [Pinned source](https://github.com/cameronfreer/graphon/tree/9f7be59fa754d260a544b4cfd83d6a5b94f7552e) · [Upstream notice](licenses/Graphon-NOTICE.txt) · [Apache-2.0](licenses/Apache-2.0.txt)

The other vendored Lean files, the replay scripts and expected outputs, the audit, and the packaging code are from the private AI-assisted Erdős #128 project. The original proof source is frozen byte-for-byte. This private handoff grants no additional publication or redistribution license for project work. The proof also formalizes arguments from the cited mathematical sources below.

## R2 proof generated during verification

The Open Math Agents R2 reduction credits `@iskamag`. The archive includes the extraction script and output checksum. The script fetches the exact public source at commit `756a9d39895133cf0342809e9804355a66a91378`, checks its SHA-256 `776e68e99d5915d527f10b90283accbb20074384f1a9b53701e3bf6c76a57598`, and produces the audited `R2Hereditary.lean`. The extractor exports the local hereditary induction proof and retains the needed upstream proofs, including balanced blowup. R2 is acquired separately under upstream terms. [Pinned source and credit](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/756a9d39895133cf0342809e9804355a66a91378/reductions/Erdos128.erdos_128.R2.lean#L34-L37)

## Toolchain and separately acquired libraries

The Lean toolchain is `v4.35.0-rc2` at commit `11acb17ec6b07a8f9e9173e6845197929540936b`. Lake's manifest pins all Git packages. The verification script additionally pins LeanArchitect, whose local Lean package entry is bootstrapped from its public repository. These dependencies are acquired separately under their upstream terms. [Lean license](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/LICENSE)

- mathlib, `065356127b1dc0016f66b7283ce0ce2c4055aa55`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/LICENSE)
- plausible, `e50948299c4dc4a4c21b1c34b6a6a4fddc19f912`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/plausible/blob/e50948299c4dc4a4c21b1c34b6a6a4fddc19f912/LICENSE)
- LeanSearchClient, `95e037bfdc31d3916ac615446847fb01960e2719`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/LeanSearchClient/blob/95e037bfdc31d3916ac615446847fb01960e2719/LICENSE)
- importGraph, `10930f8138f0462dbd744a91fc03a16fae0e046f`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/import-graph/blob/10930f8138f0462dbd744a91fc03a16fae0e046f/LICENSE)
- proofwidgets, `4c70ac059693669e5756e32a7a94b57ee1e99dc5`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/ProofWidgets4/blob/4c70ac059693669e5756e32a7a94b57ee1e99dc5/LICENSE)
- aesop, `75d936c7af167cc93fac0d31237682fc2204591d`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/aesop/blob/75d936c7af167cc93fac0d31237682fc2204591d/LICENSE)
- Qq, `786b7acdca7eb4e9c76c5d1d5bd810e7e5c56334`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/quote4/blob/786b7acdca7eb4e9c76c5d1d5bd810e7e5c56334/LICENSE)
- batteries, `ed9b316aabe389fec1ef43c3326ab48c7e59be42`, Apache-2.0. [Upstream license](https://github.com/leanprover-community/batteries/blob/ed9b316aabe389fec1ef43c3326ab48c7e59be42/LICENSE)
- Cli, `2842b9871b04862f944c032e34052cb9448ccb71`, MIT. [Upstream license](https://github.com/leanprover/lean4-cli/blob/2842b9871b04862f944c032e34052cb9448ccb71/LICENSE)
- LeanArchitect, `d9013cc08bd2b5483e837368dfa4cc7ead92a5c2`, Apache-2.0. [Upstream license](https://github.com/hanwenzhu/LeanArchitect/blob/d9013cc08bd2b5483e837368dfa4cc7ead92a5c2/LICENSE)

## Mathematical sources

- Alexander Razborov, *More about Sparse Halves in Triangle-Free Graphs*, including Theorem 3.6 and the greedy argument of Section 4.5. [Primary paper](https://arxiv.org/abs/2104.09406)
- Sergey Norin and Liana Yepremyan, *Sparse halves in dense triangle-free graphs*, particularly Sections 4–6 and their weighted C5 and Petersen-extension witnesses. [Primary paper](https://arxiv.org/abs/1311.5818)

The formal dependency chain uses the checked Lean versions of the required arguments. The cited statements serve as provenance and mathematical context.
