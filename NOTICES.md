# Source notices

## Upstream Erdős #128 R2

The hereditary-potential induction and balanced-blowup proof come
from the public Open Math Agents R2 reduction, which credits
`@iskamag`. See the source attribution and the R2 implementation
at commit `756a9d39895133cf0342809e9804355a66a91378`.
[Source and credit](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/756a9d39895133cf0342809e9804355a66a91378/reductions/Erdos128.erdos_128.R2.lean#L34-L37)

The archive does not vendor the upstream file or its Lean excerpt.
The build fetches the exact public file and checks SHA-256
`776e68e99d5915d527f10b90283accbb20074384f1a9b53701e3bf6c76a57598`
before generating a local Lean module. The extractor retains the
needed helper proofs and the balanced blowup proof. It exports the
local `hind` induction from the upstream theorem as
`hereditary_potential`, retaining its proof and original
hypotheses. It does not import the full R2 reduction or assume
its unresolved premises.
[Pinned upstream bytes](https://raw.githubusercontent.com/GuillaumeBAUD-coder/open-math-agents/756a9d39895133cf0342809e9804355a66a91378/reductions/Erdos128.erdos_128.R2.lean)

## Lean and Mathlib

Toolchain and library dependencies are acquired separately under
their respective upstream terms. The Lake manifest pins Mathlib
and the exact revisions of its transitive packages.
[Lean notice](https://github.com/leanprover/lean4/blob/v4.35.0-rc2/LICENSE)
· [Mathlib notice](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/LICENSE)
