# Reciprocal-weight inequality for the weighted Grötzsch graph

**Proved.** For every nonnegative capacity vector on the Grötzsch
graph of total mass one with all weighted degrees at least 1/3,
the five indicated top-ups are feasible and

    Σ_i (F_i−1/50)/s_i ≤ 0.

The proof uses a deterministic integer polynomial replay and a
paper inequality, with exact rational constants, near the equality
point. It yields an ordinary sparse half for every finite blow-up
in this scope. It covers the doubly deleted index-two Vega template
at J=0 and supplies both zero-r terminal orbits in the assembly.

## Feasibility and the fiber bases

Use Mycielski labels p_0,...,p_4,q_0,...,q_4,z. The originals
form C5, each copy sees the two original neighbors of its
index, and the apex sees all copies. The replay checks this
against the independent Vega adjacency, including the
isomorphism and triangle-freeness. The canonical integer
vector has entries 3,2,4 on originals, copies and apex
respectively. Denote it by Q. The exact checks give AQ=10·1
and ΣQ=29. A is invertible, so the degree excess coordinates
Aw−1/3 correspond to a simplex with nonnegative coordinates
and Q-weighted sum 1/3. Mapping its 11 generators back gives
nonnegative capacity vectors, hence no further clipping is
necessary. Label the generators 0 through 4 as B_i,
5 through 9 as C_i and 10 as A.

For rotation i put a=p_(i−1), b=p_(i+1), s_i=a+b,
x=q_(i−2), y=q_(i+2), and
r=1/2−s_i−q_(i−1)−q_(i+1).
The topology gives prices 0,0,a,b,s_i on the indicated
copies, with masses x,y at a,b. Affine generator checks
give s_i≥1/6, r≥1/18 and
Σ q_j≥1/2−s_i. In particular the quota h=1/2−s_i
is positive and the top-up is feasible including equality
of supply and demand. Since the copies are independent
and the two originals are nonadjacent, the cost is unordered
and has no further edge term. The knapsack dual gives
the maximum of the three expressions

    D_i(a)=a r−(a−b)_+ y,
    D_i(b)=b r−(b−a)_+ x,
    D_i(s_i)=s_i r−b x−a y.

The zero dual price can be omitted since the cheaper
positive-price expression is nonnegative. Zero masses,
ties and exact exhaustion are allowed by the dual or
ordinary greedy fill. For fixed p, F_i is a maximum of
affine functions of the remaining weights, hence convex.
All reciprocal weights are fixed and positive. Therefore
their excess sum has a maximum at a fiber vertex, in
barycentric coordinates of the 11 capacity generators.

Projection to p identifies the five B_i at B=(1/9,...,1/9).
A projects to (1/12,...,1/12) and C_i to 1/6 on the
consecutive triple centered at i. After identifying B,
the seven projected columns augmented with a 1 have
rank six and unique relation Σ C_i=2A+3B (with equality
also in the augmented coordinate). This is checked exactly.
Each support at a barycentric fiber vertex is an independent
column set, otherwise an infinitesimal dependence gives
two-way feasible movement. Extend it to a full basis by
adding zero coefficients. This covers lower-dimensional
faces. All six-element choices of distinct projected
columns are independent because the unique relation uses
all seven. Restoring the choice of B_i gives 31 bases.
The replay enumerates those bases by rank and checks their
partition into five dihedral orbits. The only basis omitting
B is A and all C_i; omitting A gives B_0 and all C_i;
omitting a C yields three distance classes relative to B_0.

## Rational subdivision and polynomial tests

On a simplex split the difference a−b at zero in each
rotation. To do so, pick vertices of strictly opposite
sign, split their edge at the exact zero and replace
one endpoint in each child. These two convex hulls
cover the original hull. Repeat at the same sign until
there is no crossing edge, then continue to the next
rotation. Each split reduces the number of nonzero
vertices for this sign along the path. Closed zero
faces are included in the resulting cells.

For each dual choice consider the polynomial margin

    Σ_i (1/50−D_i) ∏_(j≠i) s_j.

It has degree at most six and equals the negative
reciprocal excess times the positive product of all s_j
when the maximizing dual prices are used. Homogenize
in barycentric coordinates on each cell. The checker
uses a common positive integer denominator and multiplies
out each quadratic margin times its four linear factors.
For each monomial it sums, over i, the least coefficient
of that rotation among its relevant prices. Thus a
nonnegative result bounds every selection of dual prices.
These are ordinary homogeneous coefficients, equivalently
Bernstein coefficients after division by positive
multinomial factors.

Some cells can omit dual choices using the signs of
r minus the cheap nonzero capacity and r−x−y. They identify
which tier can be marginal in greedy filling. Tied tiers
give identical costs on the tie and the check keeps at
least one optimal expression. When the check fails, first
try an exact split at a crossing tier threshold. If no
such crossing remains, bisect the longest edge. The
quasi-symmetric local check below treats cells close
to equality; it is used only on the two bases with all C_i.

## Local inequality at the equality point

The local cells satisfy p_i∈[9/100,11/100], the dual price
s_i is optimal in each rotation (r≥x+y), and, putting
P=Σ p_i and s0=2P/5, the ratio |s0/s_i−1|≤eta. These are
linear conditions after multiplying by the positive s_i.
The checker uses either eta=1/16 and s0≤101/500 or
eta=1/15 and s0≤201/1000. Thus K=(1/25)/s0² is bounded
below respectively by k=49/50 or 99/100.

On the A+C basis, q_j=1/6−p_j and P≤1/2. On the B+C basis,
q_j=1/6−p_j+gamma t_j where gamma is the B coefficient
and t_j=±1/18 from the chosen B ray, with Σt_j=1/18.
In this case P=1/2+gamma/18. Let
D_i=p_(i+1)−p_(i−1), E_i=p_(i−2)−p_(i+2), v_i=s_i−s0.
Using the s_i dual expression, the reciprocal excess is

    P − (1/50)Σ 1/s_i + (1/2)Σ D_i E_i/s_i − gamma G,

where the gamma term is absent on A+C and on B+C

    G=3Σ t_j+(1/2)Σ D_i(t_(i−2)−t_(i+2))/s_i.

Here G≥1/6−5/162=11/81>1/9 by the p interval, since
|D_i|≤1/50, s_i≥9/50 and |t_j−t_l|≤1/9.
The exact identity
Σ1/s_i=5/s0+s0^(-2)Σ v_i²/s_i therefore reduces
the variable part to the comparison
Σ D_i E_i/s_i≤K Σ v_i²/s_i. The constant term
P−1/(4P) is nonpositive on A+C. On B+C it is at most
2(P−1/2)=gamma/9 by its derivative or direct algebra.
This is paid by gamma G.

To prove the comparison, decompose the mean-zero p-vector
into the two orthogonal real Fourier planes of the cycle,
at frequencies 2π/5 and 4π/5. On a plane at angle theta,
D has multiplier 2i sin(theta), E is −2cos(theta)D, and
v has multiplier 2cos(theta). Write V_N,V_P for the
Euclidean norms of the two parts of v. The unweighted
D·E to v² factors on the two planes are respectively
−(5+3sqrt(5))/2 and (3sqrt(5)−5)/2. The first is at
most −5 and the second at most 6/7. The cross coefficient
in D_i E_i when the two D parts are used is one, since
the two E/D ratios sum to one. The product of their
D-to-v norm ratios is sqrt(5).

Now weight by s0/s_i∈[1−eta,1+eta]. The cross term was
orthogonal without weights, so after weighting its
absolute value is at most eta sqrt(5) V_N V_P.
The weighted numerator minus k times weighted Σv_i²
is therefore at most

    −(5+k)(1−eta)V_N²
    −[k(1−eta)−(6/7)(1+eta)]V_P²
    +(9/4)eta V_N V_P.

The replay checks both diagonal coefficients in brackets
are positive and four times their product dominates the
square of the cross coefficient. The spectral constant
bounds follow from the rational square comparisons
(5/3)²<5<(47/21)² and 5<(9/4)². Thus the expression
is nonpositive. This proves the local inequality with
no approximation to a zero margin.

## Coverage, controls and finite implication

The replay certifies all leaves of each orbit:

| Basis indices | Initial sign cells | Bernstein leaves | Local leaves | Uncovered |
|---|---:|---:|---:|---:|
| 5,6,7,8,9,10 | 357 | 1974 | 50 | 0 |
| 0,5,6,7,8,9 | 357 | 3413 | 81 | 0 |
| 0,6,7,8,9,10 | 34 | 462 | 0 | 0 |
| 0,5,7,8,9,10 | 75 | 331 | 0 | 0 |
| 0,5,6,8,9,10 | 31 | 344 | 0 | 0 |

Since all s_i are positive, the reciprocal inequality
forces some F_i≤1/50. On a finite blow-up the corresponding
fractional half has vertex mass n/2 and unordered cost at
most n²/50. For odd n trim half a vertex of mass, then
round either parity by concavity of two-coordinate
exchange at the integer quota, fixing one fractional
coordinate at each step. The final half has floor(n/2)
vertices and cost at most floor(n²/50). This certificate supplies the ordinary weighted Grötzsch endpoint.
