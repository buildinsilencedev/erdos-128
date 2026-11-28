# Erdős #128 — positive-width independence strip

There exists a fixed real `η > 0` such that every nonempty finite triangle-free simple graph `G` of order `n` with `α(G)/n ≥ 2/5 − η` has a set of exactly `⌊n/2⌋` vertices inducing at most `⌊n²/50⌋` unordered edges. Here `α(G)` is the cardinality of a maximum independent set. Both parities and arbitrary finite vertex types are included. The width is existential. The full [Erdős #128 conjecture](https://www.erdosproblems.com/128) remains open.

The declaration is [`Erdos128StripCompactness.existential_independence_strip_all`](StripFiniteStability.lean). The [audit file](Audit.lean) checks the fully expanded signature with an independently written statement. The proof goes from a hypothetical failing sequence through cut compactness, boundary equality and rigidity, and back to finite graphs using the checked near-pentagon and near-Petersen repairs. The two quotients in the output are natural-number division.

## Verify from a fresh extraction

Install Elan (or place the version in `lean-toolchain` on PATH). Git, curl, Bash, Python 3, and GNU coreutils are required. From the extracted directory, run

```sh
bash verify.sh
```

Lake fetches pinned packages and compiles as needed. The script checks the archive manifest, reconstructs the byte-identical R2 module and Graphon port from pinned public sources, runs the exact replay scripts, builds the proof modules from source, checks dependency revisions and tracked worktrees, audits transitive axioms, and runs the independent kernel-expression walker. Downloading and building Mathlib directly can take substantial time and disk space. If you already have a checkout of the exact dependencies and a build cache for this toolchain, set `LEAN_PACKAGES_DIR` to that packages directory when running the same command. The tested replay used this option and a fresh extraction with an empty local build directory.

[Dependency and source notices](NOTICES.md) · [Per-file proof provenance](PROOF-SOURCES.tsv) · [Independent review](INDEPENDENT-AUDIT.md) · [Fresh replay and axioms](BUILD-AND-AXIOMS.txt)

## Provenance

Louis Rodriguez / Build in Silence designed and directed the multi-agent workflow. AI systems generated and formalized the mathematical work. A separate AI reviewer inspected the proof and dependency chain. The Lean build is the formal verification. This checkpoint carries no human peer-review or priority claim.
