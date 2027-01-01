# Exchange packing audit

The general existential implication in §7 is open here. The independent arithmetic audit establishes both upper and lower LP certificates for all the minimizing corners of the five controls. It also gives an infinite family satisfying the base gate premises where the margin is positive, tends to zero and is strictly smaller than the margin predicted by replacing the LP optimum with its price upper bound. This is a paper and exact-computation result. No novelty, Lean certification, unrestricted counterexample or added stationarity hypothesis is claimed.

## An explicit family under all base gate premises

Take the graph on residues modulo 8 with differences ±1 and 4. Give vertices 0 through 4 weight a = 2r+1 and vertices 5 through 7 weight 1, where r ≥ 16 is real. Divide by N = 10r+8 for probabilities. Use unnormalized coordinates below. The graph is triangle-free and saturated. For example nonedges at distance 2 and 3 have common neighbors at displacements 1 and 4, respectively.

**Hereditary bound.** Rotate any omitted vertex to 0. Mapping the remaining vertices 1 through 7 to their residues modulo 5 carries each edge to an edge of the pentagon. Under arbitrary nonnegative weights of positive total, normalize to one and aggregate by image. A heaviest independent pair in the pentagon has mass h ≥ 2/5 by averaging the five pairs. If h ≥ 1/2 take an independent half. Otherwise rotate so the pair is 0 and 2. Each of vertices 3 and 4 has mass at least 1/2−h, since otherwise the other two remaining vertices would form an independent pair of mass greater than 1/2. Fill from whichever of 3 and 4 has the lighter neighbor in the pair. Cost is at most h(1/2−h)/2 ≤ 1/50. Distribute each selected image mass within its fiber, which can only decrease cost, and scale back by the square of the total. Total zero is immediate.

**Other premises.** In raw units the independence number is A = 4r+3 (witness {0,2,5}). The exact check in family.py verifies 4N < 25A < 10N and 5A w(N(I)) > 3N w(I) for every nonempty independent set I. It checks all 65,536 ordered rectangles at both endpoints of (2), including arbitrarily small normalized arc capacities. Explicitly, 400e + 4N(c−p) dominates both the complementary directed mass and N min(x+y,2x+p+c,2y+p+c). Affine interpolation covers every θ. To pass to (1) subtract the lower arc matrix. Its row and column sums are ≤ w_i/8, leaving nonnegative supplies and demands of equal total. The residual cut inequality follows since deviations on exclusive pieces have difference ≤ θ min(x+y,2x+p+c,2y+p+c)/8 by individual bounds and zero total. A maximal feasible flow exists by compactness of the finite capacity box with flow conservation. If it does not attain the required total, taking vertices reachable from the source via positive residual arcs either yields an augmenting path or a violated cut. Thus the endpoint verification suffices for the full real flow premise.

**Minima.** The minimum raw cost is B = 2r²+2r+1. The four minimizing corners are
```
sA = (0,a,0,r,a,0,1,1)
sB = (0,a,r,0,a,0,1,1)
```
and their images under i ↦ 4−i mod 8. The check enumerates every full subset, then every legal single split, with exact quota N/2. All 236 other corners have strictly greater cost. A transfer between any two partial coordinates has quadratic coefficient −Aij ≤ 0, so one endpoint is at least as cheap and repeating reaches a corner. This proves the unrestricted fractional minimum too.

**Packing and dual.** At every minimizing corner the maximum raw gain is H = 3a²+4a+1. Here are pairs of exchanges using coefficient one each. Write i:x for taking amount x at i.

| Corner | Withdraw | Add |
|---|---|---|
| sA | 1:r, 3:r, 6:1 | 2:a |
| sA | 1:r+1, 4:a, 7:1 | 0:a, 3:r+1, 5:1 |
| sB | 6:1 | 2:1 |
| sB | 1:a, 4:a, 7:1 | 0:a, 3:a, 5:1 |

Each pair respects both resource vectors. For an upper certificate take λ=a+1 and the two price vectors from §7, then reduce the withdrawal price at vertex 6 by r for either displayed corner. The verifier checks nonnegativity and every positive-gain finite column inequality. Cost of the dual is H. By reflection this covers the other two corners. The proof works for the unrestricted LP and the cap-four variant. After normalization one obtains

- β = B/N².
- Maximum gain minus the gate threshold = (95r+28)/(25N²).
- The price upper bound minus the gate threshold = 2/25−4β = (120r+28)/(25N²).

Thus the optimal gain misses the price upper bound by r/N² on every minimizing corner. Even the **best** corner has no uniform additive improvement over the gate across all instances in its base scope. This does not show that β ≤ 1/50 can hold while the gate fails. The family does not meet strict failure and makes no assertion about interior maxima over weightings.

**Why the polynomial verification covers a continuum.** All masses of fixed subsets are affine with integer coefficients and intercept in [0,8]. For the min in the cut demand, compare x−y and x+y versus 2x+p+c or 2y+p+c. The intercept of each difference has absolute value at most 8, so the order is fixed for r ≥ 16. Feasibility comparisons in corner enumeration involve N/2 and a subset mass. Column enumeration compares a subset sum on each shore and possibly the sum with one coordinate removed. The intercepts of these sums are again in [0,8]. Every nonconstant comparison has slope of magnitude at least one, hence all branches are fixed. The same applies to comparisons against λ. The remaining products have degree at most two. The code evaluates the same expressions at r=16,17,18, uses exact finite differences to obtain twice the coefficients in powers of r−16, and checks all coefficients nonnegative and strict constants wherever required. Identities are checked by equality at all three points. This also justifies evaluating N/2 by integer division at these three integral nodes. The symbolic proof depends on these degree and branch arguments.

## Exact control results

| Control | All corners | Minimizers | Unrestricted minimum β | Gate threshold | Optimal gain |
|---|---:|---:|---:|---:|---:|
| C5 | 30 | 10 | 1/50 | 3/25 | 3/25 |
| Petersen | 252 | 60 | 1/50 | 7/100 | 7/100 |
| Clebsch | 12870 | 10 | 1/64 | 61/800 | 3/32 |
| Irregular 200 | 76180 | 1 | 147/20000 | 337/5000 | 499/5000 |
| Irregular 18, class 1 | 2440 total | 16 | 1/54 | 727/8100 | 31/324 |
| Irregular 18, class 2 | same | 12 | 1/54 | 13/150 | 5/54 |

All five controls are saturated and pass endpoint transport. C5 and Petersen both have α=2/5 and expansion ratio 3/2, outside both strict assumptions. The other three meet the strict numerical restrictions. Every optimal gain above also holds with coefficient sum at most four. The scripts distinguish the all-weight hereditary premise from finite tests and label it unchecked by code.

At paper level, the four-bit graph for Clebsch and Irregular 200 is precisely the host of [Reznikov, Theorem 1.1 and §1.2](https://hexagonmath.org/pdf/2612.03191v1#page=1). The theorem as stated covers all probability weights, so extend a proper weighting by zeros and rescale. The C5 and Petersen maps are in maps.log. Every proper support of Irregular 18 has at most eleven labels, covered by the small-host input stated in [Núñez Gallego-Albertos, §2, revision d26e5a48](https://raw.githubusercontent.com/Jotanune/erdos-128-formalization/d26e5a48/companions/companion_03_inertia_structure/en/inertia_en.tex). These are external manuscript results whose proofs were not independently replayed. The eight-label parametric family above uses neither.

## Verification details

Run `sh replay.sh` from this directory with Python 3.12. It hashes and executes the supplied entry point, compares the original control inputs to the archived data, re-enumerates corners and checks the exact primal and dual certificates without importing an LP solver, then replays maps and the parametric proof. See replay.log. Positive-supply rows and residuals are kept in integer mass units throughout, so objective values are divided by N². The z dictionary keys index enumerated columns starting at zero, and u concatenates the two raw dual vectors with the optional cap price last.

For every independent support pair, take both full if their available masses agree. Otherwise partially reduce exactly one coordinate on the larger side by the mass difference if that leaves it positive. Zero residuals are represented by the smaller support. Zero gain columns may be removed since resource uses and all dual prices are nonnegative. This covers the finite reduction of §7 including tied masses and shared split labels. For each certified solution the verifier checks legal resources, all dual inequalities on this entire column list, and equality of primal and dual values. Floating-point solvers helped find candidate bases only. Exact fractions verify them, with a rational tableau fallback. The capped optimum adds one resource of capacity four and unit use per column. No assumption that the list of exchanges itself is a probability law is used.

For weights satisfying 399 min(w) ≥ 8N, every residual edge capacity dominates its full column demand, so for fixed X a worst cut adds all nonneighbors of X to Y and excludes its neighbors. This argument is valid for each fixed profile and thus for their supremum. For the small-cap stress test, caps.py fixes X and minimizes the θ=0 expression by individual column signs. For θ=1 it tries each of three affine upper bounds on the minimum separately. If none suffices, it includes columns with 400 w(N(j)∩X) ≤ 3N, excludes those with this quantity ≥ 5N, and enumerates all ambiguous columns. These choices follow from the unit Lipschitz bound per added mass on the minimum of the three affine expressions.

## Bounded searches and negative controls

**Complete saved LP checks.** The five original controls cover 109 minimizing corners and 52,544 positive-gain columns before adding the optional cap. The sweep archive adds 75 runs over 40 generated twin-free maximal triangle-free graphs of orders 8 through 13, with 917 minimizing corners and 1,079,155 positive-gain columns. Every graph was run uniformly and 35 received a distinct center weighting from maximizing a common lower bound on all coordinates and 2/5−α. Labels count runs and may overlap the controls. Of these runs, 62 (758 corners) pass saturation, the strict α and expansion restrictions, and endpoint transport. All 917 corners reach their thresholds, and adding the cap never changes the optimum here. The smallest margin among those 62 runs is 3/440. The sweep does not certify the universal hereditary premise across these hosts.

The generator grows a graph by adding a vertex with neighbor set S, removing old edges in S, and testing saturation. Conversely, deleting a vertex in a saturated triangle-free graph and then completing the remaining graph to saturation adds edges only within the old neighborhood. Canonical graph certificates supplied by pynauty remove duplicate children. Generation counts and canonicalization are exploratory. The exact replay on the stored labeled graphs requires no canonicalization assumptions.

**Small capacities.** On Clebsch, assign weight a to an induced Petersen graph and 1 to its six other vertices. In the labeling of stress.py the weighted degree of 13 is five. For a=1001 the upper row capacity 250/N is less than 1/2, and for a=41 it is less than 5/8. These fail (1) at θ=0 and θ=1 respectively, using deviation +1/8 at vertex 13 balanced over the others in the latter case. For a=39 the full cut check succeeds, α=157/396, expansion ratio 239/157, and all 30 minimizing corners among 60,480 have β=1541/78408, threshold 136759/1960200, and gain 1847/26136. The margin is 883/980100. The stress archive has 187,500 positive-gain columns over those 30 corners.

**Additional screens.** The seeded broad run proposed 3,933 host/weight combinations, rejecting 2,702 on α and one on expansion. It evaluated 1,230 remaining cases. The induced-C5 perturbation run evaluated 1,886 cases. A separate seeded Petersen perturbation run screened out 341 of 1,000 proposals and evaluated 659. These are attempts, possibly overlapping. For each evaluated case all minimizing corners were enumerated, with LP checks stopping at the first exact feasible success for the existential gate. The loops continue across unsuccessful corners and retain negative results if any. No failure was found. The search logs record exact margins but only selected cases retain full primal/dual certificates. No transport or all-weight heredity is inferred from an α/expansion screen. In particular the smallest Petersen-screen margin came from the a=1001 case rejected above. The earlier seed 101 run was interrupted for speed and is excluded from counts.

Optional regeneration in a new copy (the solver may produce a different tied basis) used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, highspy 1.16.1 and pynauty 2.8.8.1. Install the latter two into a local deps directory when using these generation commands.

```sh
export OPENBLAS_NUM_THREADS=1
python -B generate.py 13
python -B gate.py
python -B search.py 8 13 100 102
python -B sweep.py sweep
python -B sweep.py near
python -B petersen.py
python -B stress.py
```

No computation here resolves the proposed implication for arbitrary hosts or its narrower joint-stationarity version.
