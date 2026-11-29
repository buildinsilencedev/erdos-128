# Sparse halves in intact ordinary Vega blow-ups

For every intact ordinary Vega template Upsilon_i^{00}, i ≥ 2, give its types nonnegative weights of total mass n. Assume every template degree row is at least n/3, including rows of zero-weight types. There is a fractional half of unordered edge cost at most n²/50. For a finite blow-up in this scope the exact bound is a set of ⌊n/2⌋ vertices inducing at most ⌊n²/50⌋ edges, for either parity.

This is a **paper proof with exact rational replay**. It is outside the repository’s Lean-verified results and covers the stated Vega family within the open [Erdős #128 conjecture](https://www.erdosproblems.com/128). It makes no priority claim.

- [Statement, template and finite rounding](PROOF.md)
- [Index-two proof and certificate](INDEX-TWO.md)
- [Proof for indices three and higher](HIGHER-INDICES.md)
- [Expected replay log](REPLAY.txt)

Run `python3 -B verify.py` from the extracted directory. The verifier uses only the Python 3 standard library, checks the manifest, recomputes the exact checks and matches the bundled log. Network access and installation are unnecessary.

## References and credits

Łuczak, Polcyn and Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, §4, defines the Vega templates. [arXiv:2002.01498](https://arxiv.org/abs/2002.01498)

César A. S. Bispo, Walner Mendonça, Guilherme Oliveira Mota and Roberto Freitas Parente, *Erdős sparse halves conjecture for blow-ups of Vega graphs*, LAWCG 2024, p. 42, reports a result for graphs homomorphic to a vertex-deleted Vega graph. [Proceedings](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf)

Every intact ordinary Vega template at index i embeds as an induced subgraph of the core-deleted template at index i+1. In zero-based core labels, shift the three consecutive color blocks by 0, 1 and 2, and fix the eight exterior vertices. Consecutive-block differences increase by one, first-to-third differences by two, and same-block pairs remain nonedges. The new adjacency interval is [i+1, 2i+1], and the image avoids the deleted vertex 2i+1. Thus the literal scope reported in the 2024 abstract would imply the present sparse-half statement by composition, even without the minimum-degree assumption. We have not verified the full theorem's exact scope in [Bispo’s dissertation](https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/en.html). The proof below is independent of that result and claims no priority.

Louis Rodriguez / Build in Silence designed and directed the multi-agent workflow. GPT-6.2 Astra at Max reasoning developed the mathematical arguments and strategy. Codex independently audited the proof and ran the exact rational checks. The mathematical work and audit were AI-generated.
