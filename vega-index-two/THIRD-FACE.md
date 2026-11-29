# Third positive-remainder face: tight p0,p4,p3

Use the notation and normalization of the [assembly proof](PROOF.md). Before hardening, the tight rows and normalization give t4=z, t2=2−z, t3=2−t0. The q1 and q4 rows give t0≥q0+q2 and z≥q0+q3. The p2 row gives t1≥t0. Thus q2+q3≤t0+z≤t1+t4≤2, so the common copy reduction and lift apply.

At Q=2 let delta_i=1+q_i−p_(i−1)−p_(i+1)−r·1_{i in {0,2,3}}. The checker reconstructs the base polytope and intersects it with every sign pattern for delta1 through delta4. An unlisted strict pattern is impossible because at least one signed affine constraint vanishes on every vertex of its closed chamber. For each delta_i, some base vertex is off its zero hyperplane, so the strictly signed points are dense in the base. Taking closures covers all boundary points. The seven fixed-law charts listed in the checker cover the closed patterns except -+++ and +++- with delta0≤0. Their 616 expected polarized coefficients are within budget, with seven equalities.

## Direct certificate for -+++ with delta0≤0

## Affine identities and domain

Use (x,y,u,v,z,t0,r)=(q0,q1,q2,q3,z,p0+q0,r), with q4=2-x-y-u-v. The inherited reconstruction gives the capacity vector
`(t0-x,2-z-r-y,2-z-u,2-t0-v,z-q4,x,y,u,v,q4,z,r)`.
The base uses nonnegative capacities, all degree lower bounds of two, and the closed signs delta0,delta1<=0 and delta2,delta3,delta4>=0.

Mask 1010 selects p1,p4 and all copies. Mask 978 drops q0 from that mask. Their masses are T+2 and T+2-x. For a profile H_{M,k}, the derivative of its unordered cost at anchor a along w-a is
`2 P(H_{M,k}(a), H_{M,k}(w)-H_{M,k}(a))`, with `P(h,g)=h^T A g/2`.
Both anchor profiles (2922,4) and (489,9) cost B. The affine-basis replay verifies that five times the derivative for the first minus that for the second equals D(w) on the face. This is an identity of the affine profile formulas, independent of whether the profile is feasible away from the charts on which it is used.

The split covers the domain because x>=0. Use the first chart for T>=1+x, the second for 1<=T<=1+x, and for T<=1 split by the sign of Y, then by D on the Y<=0 side. All inequalities are weak. The inherited rational clipping routine computes all vertices of each chart, including boundaries, by retaining old vertices and testing crossing segments for full active rank.

## Verification and extension

| Chart | Vertices | Polarized coefficients | Maximum | Budget ties |
|---|---:|---:|---:|---:|
| T>=1+x | 17 | 153 | 7/10 | 0 |
| 1<=T<=1+x | 21 | 231 | 18/25 | 2 |
| T<=1, Y>=0 | 17 | 153 | 18/25 | 1 |
| T<=1, Y<=0, D>=0 | 44 | 990 | 18/25 | 1 |
| T<=1, Y<=0, D<=0 | 41 | 861 | 18/25 | 1 |

Each checked profile fills its mask and uses only its designated pivot for the remaining quota. Every coordinate, including the pivot, fits its capacity at each vertex. The apex coordinate is zero. These constraints extend by affinity to the whole chart. For capacities given by convex vertex weights lambda_i, use one shared draw of the listed action, with normalized multiplicities. The expected unordered cost is the sum of lambda_i lambda_j times the expected polarized costs for the two vertex occupancies under that same draw. Since all 2388 coefficients are bounded by B, some outcome is within budget at each capacity. The table counts budget ties per chart including overlaps. The smallest positive slack is 1/25800.

## Final hardened region

Use coordinates (x,y,u,v,z,t0,r)=(q0,q1,q2,q3,z,p0+q0,r), with q4=2-x-y-u-v. Total mass is six, quota three, and budget 18/25. The tight rows p0,p4,p3, normalization and Q=2 give
`(t0-x,2-z-r-y,2-z-u,2-t0-v,z-q4,x,y,u,v,q4,z,r)`.
We reconstruct the closed charts from the nonnegative capacities, all twelve degree inequalities, the sign rows for +++- and delta0<=0, and the supplied T,U thresholds. Since x>=0 these thresholds cover the region. The three mask deficits follow because 1010 selects p1,p4 and all copies, 978 omits q0 from that selection, and 1012 replaces p1 with p2 in 1010. The replay verifies the identities on an affine basis.

Exact clipping from the bounding simplex enumerates all vertices. It cuts by each weak halfspace, keeping old feasible vertices and crossing segments that have full active rank. Every newly created vertex lies on a crossing old edge, and the rank test excludes any extra intersections. The reconstructed vertices are exactly the 33 normalized records after filtering the charts and taking their hulls. In the second chart 433431243252 satisfies the domain rows and is absent from the vertex set, so omitting it leaves the hull unchanged. Every mask and pivot fits the corresponding capacity, has quota three, and omits the apex at each chart vertex. These constraints are affine and therefore hold throughout each hull.

Use one draw of a rule for each capacity with the listed probabilities. With vertex weights lambda, the affine profiles give expected cost lambda^T C lambda, where C_ij is the expectation of h_i^T A h_j/2 under a shared draw. The coefficients alone need not be below budget.

For the exact maximum over the simplex take a global maximizer with smallest support. On the relative interior of its supporting simplex it is stationary and the quadratic form is negative semidefinite on the tangent subspace. If a nonzero tangent direction has zero quadratic form, the objective is constant along the entire feasible line segment in that direction by stationarity. One endpoint eliminates a coordinate, contradicting smallest support. Hence the form is strictly negative definite on this tangent subspace for nonsingletons. Fix the least support index a as base, let y be the other coordinates, and put
`H_ij=C_ia+C_aj-C_ij-C_aa` and `d_i=C_ia-C_aa`.
The objective is C_aa+2d^T y-y^T H y, so positive-definite H gives the unique stationary candidate y=H^(-1)d, admissible exactly when its coordinates are positive and their sum is less than one. Its value is C_aa+d^T y. The replay checks all singletons and searches every positive-definite support by exact Schur-complement bordering. Positive definiteness is hereditary under principal submatrices. The squared tangent distance along e_i-e_j in H must also be positive, which justifies skipping any extension failing that pair test. Stationary feasibility does not prune extensions.

| Chart | Vertices | Largest coefficient | Exact maximum | Nonsingleton stationary candidates |
|---|---:|---:|---:|---:|
| T>=1+x | 23 | 3/4 | 11/16 | 93 |
| 1<=T<=1+x | 25 | 43/56 | 156/217 | 142 |
| T<=1, U>=1 | 16 | 16/21 | 156/217 | 50 |
| T<=1, U<=1 | 11 | 31/40 | 18/25 | 14 |

The middle law costs 85 in expectation on the 66-vertex control against cutoff 87. The last law attains equality at the specified anchor, which is a feasible capacity and need not be a chart vertex. Some outcome of each law always costs at most its expectation. The seven original charts and the direct -+++ replay cover the other parts of this hardened face. Their weak sign cells include all boundaries, so this closes the whole hardened face.
