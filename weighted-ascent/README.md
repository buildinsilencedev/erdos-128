# Weighted ascent for sparse halves

**Status:** Weighted ascent, exact minimax with dual attainment, and the covering-half corollary are verified end to end in Lean. See the [standalone Lean project](lean/README.md) for source, reproduction commands, and the transitive axiom audit. The note below is the paper proof. This result is not an extension of the public density cutoff or a solution of Erdős Problem #128.

This standalone note restates the weighted-ascent argument from the AI-assisted Erdős #128 research run led by Louis Rodriguez. The accompanying script independently reproduces the finite control using exact rational arithmetic; it does not verify the general proof. The existing Lean releases are unchanged.

## Statement

Let H be a finite simple graph, w a strictly positive vertex probability vector, and S(w) the set of vectors s with 0 ≤ s ≤ w and Σs = 1/2. Write Q(s) = Σ_{uv ∈ E(H)} s_u s_v, counting unordered edges once, d_s(v) = Σ_{u ∼ v} s_u, and β(w) = min_{s ∈ S(w)} Q(s). Define T = max_{y ∈ S(w)} min_v d_y(v).

If β(w) > 0 and T ≤ 4β(w), then **every** optimal dual probability vector z for T satisfies

    β((1+t)w − tz) > β(w)

for all sufficiently small positive t. Here dual optimal means that max_{y ∈ S(w)} z·d_y = T. No triangle-free assumption is needed for the lemma.

## Proof

**1. Corners and prices.** Transferring mass between two coordinates makes Q a concave quadratic or affine function of the transferred mass (its quadratic coefficient is −1 if the vertices are adjacent and zero otherwise). Thus a minimum can be attained at a corner with at most one coordinate strictly between its bounds.

Fix any optimal s. Moving a small amount from an occupied coordinate i to an available coordinate j gives d_s(i) ≤ d_s(j); the inequality is automatic if i = j. Set λ = min_{s_j < w_j} d_s(j) and p_i = max(λ − d_s(i), 0). Then p_i > 0 only at full coordinates, while d_s(i) > λ only at empty coordinates. Since Σs = 1/2 and s·d_s = 2β(w), we get w·p = λ/2 − 2β(w).

This is strictly positive. Otherwise all occupied vertices have degree λ = 4β(w) > 0. An available vertex j attaining λ has an occupied neighbor i. Moving ε from i to j respects both capacities for sufficiently small ε, and changes Q by exactly −ε², a contradiction.

**2. A common ascent direction.** Finite linear programming duality (equivalently the bilinear minimax theorem on two compact polytopes) gives T = min_{z probability} max_{y ∈ S(w)} z·d_y. For an optimal z, z·d_s ≤ 4β(w). Consequently z·p ≥ λ − z·d_s ≥ λ − 4β(w) = 2w·p. In particular p·(z−w) ≥ w·p > 0 for *every* optimal s.

**3. Changing minimizers.** The weights w(t) = w+t(w−z) stay positive and sum to one near zero. The value β is continuous in the capacities: truncate a feasible half to the new capacities, then refill the lost mass within the remaining capacity. The ℓ¹ change is at most twice the ℓ¹ change of capacity. Applying this comparison in both directions and using continuity of Q on the bounded box proves continuity of β.

If strict ascent fails arbitrarily close to zero, take a sequence of such positive t and choose a minimizing corner at each t. Pass to a subsequence of fixed full, empty, and at most one residual coordinate. The corner is affine in t on this subsequence (the residual is determined by its total mass), including when it converges to an endpoint. Its limit s is feasible and optimal by continuity. Put δ = s_t−s, so Σδ = 0 and δ = O(t). For d_s(i) > λ, the limiting coordinate is zero and δ_i ≥ 0. For p_i > 0 the limiting coordinate is full, so δ_i ≤ t(w_i−z_i). It follows that

    Q(s_t)−Q(s) = (d_s−λ1)·δ + Q(δ)
                ≥ t p·(z−w) + O(t²).

The strictly positive first-order coefficient contradicts the chosen sequence. This handles ties without assuming the same corner stays optimal.

## Consequence for Erdős #128

A finite counterexample yields β > 1/50 at uniform weights: round a fractional half using the two-coordinate argument, then, for odd order, drop the final half-occupied coordinate. That gives exactly floor(n/2) vertices with energy no larger, and integrality takes care of the edge-count floor.

Choose a triangle-free support of smallest order admitting a weighted counterexample, and maximize β over its closed weight simplex. Continuity gives a maximizer; it is interior because every proper support passes the bound. The lemma forces T > 4β there. Thus there is **one fractional half** y with d_y(v) > 4β > 2/25 for every vertex simultaneously. In particular ξ = 2y is a probability vector with min_v d_ξ(v) > 4/25. A support whose maximum over all such ξ is at most 4/25 cannot be a smallest weighted counterexample.

The weighted formulation poses no extra obstruction: a strict violating real weighting can be approximated by rational weights by continuity. Equal-clone blow-up, with an even common denominator, realizes those capacities in a finite triangle-free graph. Any passing integral half in that blow-up would give a passing fractional half of the weighted graph.

The covering half y is not the sparse half being sought. For a uniformly weighted regular graph of ordered density 1/5, T = 1/10: taking y = w/2 achieves it, and averaging the degrees d_y(v) bounds T above by the same value. Thus the gate alone cannot dispose of the regular middle-density regime.

## Exact control

Run from this directory:

    python3 replay.py

The graph is a 5-cycle with a two-edge tail attached at vertex 0. Cycle weights are 19/100 each and the tail vertices have weights 1/40 each. At the original weighting the optimum is 557/40000. Moving with z concentrated at the tail tip and t = 1/100 gives optimum 5964757/400000000. The tip dual gives T ≤ 1/40. The feasible half with occupancy 1/40 at the tail's middle vertex, 0 at the tip and 19/200 at each cycle vertex attains T ≥ 1/40. The script enumerates all corners and checks both values, feasibility, and the dual bound.
