# Graphon right first variation in Lean 4

This source-only snapshot formalizes how the cheapest fractional-half energy changes when independent types are inserted into a graphon. The old space may be any probability space, including one with atoms. The insertion uses finitely many types and permits zero type masses and tied or changing optimizers.

## Statement

For a symmetric measurable kernel \(W\) with values in \([0,1]\), let \(\beta(W)\) be the least unordered energy \(\tfrac12\iint W(x,y)g(x)g(y)\,d\mu(x)d\mu(y)\) over measurable profiles \(0\le g\le1\) of mass \(1/2\). Write \(B=\beta(W)\). Give the old space mass \(1-t\), and add independent types of masses \(t\pi_i\) with prescribed measurable old neighborhoods \(I_i\) and no new-to-new edges. For an optimal half \(g\), \(\Lambda_g\) is the interval from the essential supremum of its degrees on the occupied set to the essential infimum on the set with available capacity. Then
\[
\left.\frac{d^+}{dt}\beta(W_t)\right|_0
=\min_{g\text{ an optimal half}}\max_{p\in\Lambda_g}
\left[\frac p2-2B-\sum_i\pi_i\left(p-\int_{I_i}g\,d\mu\right)_+\right].
\]
Both extrema are attained. A triangle-free old kernel and independent \(I_i\) give an almost-everywhere triangle-free insertion for all \(0\le t\le1\).

The main declarations are **Erdos128Variation.graphon_has_right_derivative** and **Erdos128Variation.triangle_free_insertion_right_derivative**. The first uses Mathlib's right-derivative API on Set.Ioi 0. The second adds preservation of probability, measurability, symmetry and triangle-freeness. **Erdos128Variation.graphon_right_first_variation** states the equivalent right limit of the scaled difference quotient. **Erdos128Variation.half_price_attained** verifies the inner price maximum at every genuine optimum, and **Erdos128Variation.attained_price_box** gives the attained finite saddle. See [Derivative.lean](Derivative.lean), [Saddle.lean](Saddle.lean), and the [fully explicit signatures and transitive axiom log](axioms.txt).

The theorem is a tool for sparse-half research. No claim is made to resolve the full Erdős #128 conjecture or to establish priority.

## Verify

From the extracted root, with Bash, Git, Python 3 and Lean v4.35.0-rc2 available, run:

    sha256sum -c SHA256SUMS
    bash verify.sh verification

The verifier uses a temporary directory for a fresh project-source build and writes its reports to the designated empty output directory. It fetches dependencies from the public URLs at the exact commits in [dependency-pins.tsv](dependency-pins.tsv). The checked [Lean version](verified-toolchain.txt) includes compiler commit 11acb17ec6b07a8f9e9173e6845197929540936b. With elan, the included lean-toolchain selects that release. A full dependency build from source requires the usual Mathlib build time and storage.

Set VARIATION_MATHLIB_CACHE=1 to request upstream Mathlib dependency build artifacts, or set VARIATION_PACKAGES to an existing installed package tree at the recorded pins. The verifier checks the Git revisions and tracked-source cleanliness before and after the build. In every mode it freshly compiles the project's source and compares the exact theorem and axiom output byte for byte against the included audit. The audit checks 39 declarations, with only propext, Classical.choice, and Quot.sound permitted. No upstream build artifacts are included in this archive.

The exact controls are standalone Python replays. Run python3 -I -B replay-z13.py and python3 -I -B replay-cycle.py. Their checked output files show derivatives 1/169 and −3/32 respectively. These are independent rational computations rather than inputs to the Lean proof.

[Provenance and notices](NOTICES.md) · [Proof source manifest](PROOF-SOURCES.tsv)
