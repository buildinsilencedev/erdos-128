# Erdős #128 — Lean density checkpoint

Checkpoint date: 2026-11-28

For every nonempty finite triangle-free simple graph of order $n$
with $2e(G)/n^2\le 47/250$, there is a set of exactly
$\lfloor n/2\rfloor$ vertices inducing at most
$\lfloor n^2/50\rfloor$ unordered edges. The result covers both
parities and all vertex-type universes. This is a partial result
for [Erdős #128](https://www.erdosproblems.com/128). The full
conjecture remains open.

The exported declaration is
[`Erdos128Release.density_sparse_half_all`](AllUniverses.lean).
The natural-number inequality `500 * e ≤ 47 * n^2` expresses
the density guard, and the output uses natural-number division
for both floors. The proof uses the pinned R2 hereditary bound,
exact fractional infill and rounding, a three-root sum with
replacement, and balanced doubling for odd order.
[Upstream proof and notices](NOTICES.md)

## Rebuild and audit

Install Elan or place the toolchain in `lean-toolchain` on your
PATH. The other prerequisites are Bash, Python 3, curl, Git, and
sha256sum. From the extracted directory run:

~~~sh
sha256sum -c SHA256SUMS
bash verify.sh
~~~

Lake resolves the pinned dependencies. To fetch Mathlib's pinned
build cache ahead of the check, run `lake exe cache get` from
the extracted directory. The replay uses that package cache if
present and builds the release modules from source in a fresh
directory. It fetches and verifies the pinned R2 input, prints
the exact theorem type, checks the compiled floor-half signature,
and audits transitive axioms against `propext`, `Classical.choice`,
and `Quot.sound`. [Clean replay log](BUILD-AND-AXIOMS.txt)

## Provenance

Louis Rodriguez / Build in Silence designed and directed the
multi-agent workflow. AI systems generated and formalized the
mathematical argument, and an independent AI audit checked the
density proof and its Lean scope. This checkpoint makes no
human peer-review or priority claim.

The release source is taken from the verified density build.
Supporting files contain only the declarations needed for this
proof. The scalar endpoint lemma omits checks for other endpoints.
The final graph theorem is checked end to end in Lean, using the
compiled R2 proof rather than a hypothesis for the hereditary bound.
