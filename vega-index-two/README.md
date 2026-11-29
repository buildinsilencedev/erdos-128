# Sparse halves in two index-two Vega templates

This package proves the ordinary `J=0` sparse-half bound for the two singly deleted index-two Vega templates, with deletion flags `(μ, ν) = (0, 1)` and `(1, 0)`. For every nonnegative weighting of total mass one satisfying all template degree inequalities `Aw ≥ 1/3`, it gives a fractional half of unordered cost at most `1/50`. Thus every proper finite blow-up of either template with minimum degree at least `n/3` has a set of exactly `⌊n/2⌋` vertices inducing at most `⌊n²/50⌋` unordered edges, for either parity.

This is a **paper proof with deterministic exact rational replay**. Its scope is the two specified templates. The full [Erdős sparse-half conjecture](https://www.erdosproblems.com/128) remains open.

- [Proof and finite transfer](PROOF.md)
- [First positive-remainder face](FIRST-FACE.md), [second face](SECOND-FACE.md), and [third face](THIRD-FACE.md)
- [Grötzsch endpoint for the two zero-remainder orbits](GROTZSCH.md)
- [Exact replay output](REPLAY.txt)

Run `python3 -B verify.py` in this directory. It uses the Python standard library and compares freshly computed output with the included log. There are no external solver, package, or network dependencies. The proof explains why checking the listed rational coefficients and stationary points suffices for continuous capacity domains.

## References and attribution

Related prior work: César A. S. Bispo, Walner Mendonça, Guilherme Oliveira Mota, and Roberto Freitas Parente, *Erdős sparse halves conjecture for blow-ups of Vega graphs*, [LAWCG 2024 proceedings](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf), p. 42. Their abstract reports a sparse-half result for vertex-deleted Vega templates. The two cases here are presented as exact certificates with the degree boundary included, not as a claim that the deleted-template cases were previously open.

The Vega templates and their positive canonical degree weights follow Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, §4 and Fact 4.2. The classification in their Theorem 5.1 provides context for studying these templates. [arXiv:2002.01498](https://arxiv.org/abs/2002.01498)

For the sparse-half normalization and fractional-to-finite viewpoint see Sergey Norin and Liana Yepremyan, *Sparse halves in dense triangle-free graphs*, §2. [arXiv:1311.5818](https://arxiv.org/abs/1311.5818)

Louis Rodriguez / Build in Silence designed and directed the multi-agent workflow. GPT-6.2 Astra at Max reasoning developed the mathematical arguments and strategy. Codex independently audited the arguments and ran the exact rational verification. The mathematical work and audit were AI-generated. No human peer review or priority is claimed. This result has no Lean formalization in this package.
