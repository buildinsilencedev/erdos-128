# Proof and assembly

## The weighted theorem

For each of the ordinary singly deleted index-two Vega templates let $A$ be the adjacency matrix. For every capacity vector $w\ge0$ with $\sum w_i=1$ and $Aw\ge\mathbf 1/3$, there is a vector $0\le h\le w$ with $\sum h_i=1/2$ and $h^TAh/2\le1/50$. The degree inequalities apply also to any zero-capacity types in this statement.

The [template checker](terminal.py) constructs both graphs from the cyclic core and rim/special adjacencies in Łuczak–Polcyn–Reiher §4. It verifies explicit isomorphisms to the same labeled graph. Labels $p_0,\ldots,p_4$ form a five-cycle. Each $q_i$ sees $p_{i-1},p_{i+1}$; the apex $z$ sees all copies; the extra type $r$ sees $p_0,q_0,q_2,q_3$. These are all edges. Write $t_i=p_i+q_i$ and $Q=\sum q_i$, using labels for capacities as well.

## Terminal reduction

Move positive mass from any nonapex donor $j$ to $z$ while all degree rows remain feasible. The slope of degree row $v$ is $A_{vz}-A_{vj}$; it is nonnegative on $N(z)$ and nonpositive outside $N(z)$. A donor is blocked exactly when it has a tight neighbor outside $N(z)$. At every step move until the donor is exhausted or a new outside row becomes tight. Exhausted donors stay at zero and tight outside rows stay tight. Hence the process terminates. Any half omitting $z$ at termination fits the original capacities at unchanged cost.

To enumerate all terminal faces, take each set of tight outside rows, set every nonapex donor unblocked by those rows to zero, and intersect these equalities with the capacity polytope. These are closed faces, and their union is exactly the set of terminal records. The checker builds the capacity polytope via the positive canonical vector $q$ with $Aq=k\mathbf1$ and $\sum q=3k-1$. For the excess $s=Aw-\mathbf1/3$ one has $s\ge0$ and $q^Ts=1/3$. Since $A$ is invertible, the capacities are the affine image $A^{-1}(s+\mathbf1/3)$ of that simplex clipped by $w\ge0$. To enumerate its vertices, for each support of size $r$ in the simplex coordinates, intersect with each $r-1$ independent active nonnegativity cuts on the capacity coordinates, keeping feasible solutions. An active set with smaller rank would allow a two-sided motion and could not define a vertex. Cuts never negative on the excess simplex are redundant.

The resulting 17 vertices determine the closed terminal faces. After dropping proper subfaces there are seven maximal faces in five reflection orbits. Reflection sends $i$ to $-i$ on originals and copies and fixes $z,r$. The checker verifies these counts and both template isomorphisms.

| Tight rows of representative | Additional reflected face | Certificate |
| --- | --- | --- |
| $p_0,p_1,p_4$ | | [First face](FIRST-FACE.md) |
| $p_0,p_4,p_3$ | $p_0,p_1,p_2$ | [Third face](THIRD-FACE.md) |
| $p_0,p_2,p_3,r$ | | [Second face](SECOND-FACE.md) |
| $p_1,p_2,p_3$ | $p_2,p_3,p_4$ | [Grötzsch, $r=0$](GROTZSCH.md) |
| $p_2,p_3,r$ | | [Grötzsch, $r=0$](GROTZSCH.md) |

At $r=0$ all other degree rows are those of the Grötzsch graph. Its certificate gives an apex-free half.

## Copy reduction on the three positive-remainder faces

Scale total mass to six, quota to three and the unordered budget to $18/25$. The apex degree requires $Q\ge2$. Each of the three face analyses proves $q_2+q_3\le2$, so $q_0,q_1,q_4$ together can supply $Q-2$. Move that much from those copies to their corresponding originals. All $t_i$ and $r,z$ remain fixed. Original and $r$ degree rows are unchanged, the copy degree rows weakly increase, and the apex degree becomes two. Thus each face is preserved, including where capacities are zero. When lifting a passing apex-free half, return any occupied excess on an original to the corresponding copy. The restored copy capacity suffices. With $z$ omitted, the donor copy neighborhood is contained in the corresponding original neighborhood, and these two types are nonadjacent. Each reverse transfer therefore weakly decreases cost.

The face certificates reconstruct the closed degree and sign polytopes and verify admissible apex-free profiles. A common randomized choice of profile proves existence of at least one passing outcome whenever the expected cost is within budget. Standard bilinear polarization applies in unordered normalization $P(h,g)=h^TAg/2$. A fixed profile law yields a quadratic in barycentric coordinates. If profile probabilities also interpolate affinely, the resulting cubic has symmetrized coefficients checked over vertex triples. The third-face proof treats four charts by exact maximization of the quadratic itself.

## Finite transfer

For a proper $n$-vertex blow-up with minimum degree at least $n/3$, the normalized class sizes satisfy every degree row. Scale the half by $n$ and distribute its occupied mass among individual vertices of each independent type, with each vertex holding at most one. Class completeness gives exactly the unordered quadratic cost in these vertex units, at most $n^2/50$. On any two fractional coordinates take opposite changes to a feasible endpoint with cost no higher. Along this line the quadratic coefficient is $-1$ for an edge and zero otherwise, so at least one endpoint has cost no higher. Each step fixes a coordinate and keeps total mass $n/2$. For even $n$ the result is integral. For odd $n$ the single remaining fractional coordinate is $1/2$; discard it, which weakly lowers cost. Integer cardinality and edge count now give the two exact floors. The replay includes finite even and odd rounding controls.
