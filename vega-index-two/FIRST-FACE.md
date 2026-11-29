# Complete first terminal Vega face

**Verified.** Every admissible record on the terminal face with
p0,p1,p4 tight admits an apex-free fractional half at normalized
unordered cost at most 1/50. This closes the whole first terminal
face, combining the two new sign cases and the preceding hardened
chamber with reflection. The remaining terminal faces are outside
this result.

## Sign union and the lower corner

Use total mass six. A half has mass three and budget 18/25.
At Q=Σq=2 let q=(x,y,u,v,w), a=p1,c=p4, P=z−x,
U=2−z−u and V=2−z−v. The p-coordinates are
(P,a,U,V,c) and r=x+u+v−a−c. The degree constraints
give u,v≤P, u+v≥2−z, a+y≥z, c+w≥z, and z≤1.
In particular P≥U,V. The signed corrections satisfy

    delta1=1−v−w,       delta4=1−y−u,
    delta2=P+c−1,       delta3=P+a−1,
    delta2−delta1≥P−V≥0, delta3−delta4≥P−U≥0,
    delta1+delta4=x≥0.

If delta1,delta4 are nonnegative then all four are
nonnegative. Otherwise reflect if needed so delta1≤0
and delta4≥0. Now delta3≥0. If delta2≥0 the record is
in the [certified hardened chamber](#wall-reduction);
if delta2≤0 it is paired-negative. Equality boundaries
are included by these cases.

Lower a and c to z−y and z−w simultaneously at fixed
q,z. Those lower limits are nonnegative since
y+w≤z−x follows from the r row. The upper bounds
a≤x+v, c≤x+u and a+c≤x+u+v persist. All degree
constraints therefore persist. The all-nonnegative
signs persist by delta2≥delta1 and delta3≥delta4;
the paired-negative signs persist because delta2
can only decrease. The signs of delta1,delta4
depend on q alone.

In the all-nonnegative case use the law on F0,
F1 adding q1 and F4 adding q4 with weights (1,2,2)/5.
The two copy additions fit: delta1−y=x+u−1≤0
and delta4−w=x+v−1≤0. Their costs depend on q,z alone.
The actual greedy F0 is nonincreasing in a,c at fixed
q,z by its two affine quota pieces. Its independent
top-up is feasible since a+c+r=x+u+v≥1+x.
Thus the expected cost at the original record is
at most the expected cost at the lower corner.

In the paired-negative case use F1 trimming p2 and
F2 trimming r with weights (1,4)/5. Their respective
costs are exactly

    Pw + Uv + (1−v−w)v,
    Vw + (x+u+v+P−1)(x+v) − va.

For p2 the remaining capacity after the trim is
1−z+x+y≥0. For r the remaining capacity is
z+u+v−a−1≥1−a≥0, since a≤z≤1. The first
cost is independent of a,c, and the second only
increases when a decreases. This law therefore
also has its upper cost at the lower corner.
Zero corrections and exact capacity exhaustion
are legal in both laws.

## Closed corner domains and F0 upper profiles

At a=z−y,c=z−w the exact common domain is

    x,y,u,v,w≥0, x+y+u+v+w=2, 0≤z≤1,
    x+u,x+v≤z, y+v,u+w≤2−z, u+v≥2−z.

For example, a≤x+v,c≤x+u give the middle two
upper bounds, and a+c≤x+u+v gives z≤1.
The r degree is z+u+v≥2 and implies y+w≤z
(and indeed ≤z−x), so its consequence for the
q0 row need not be listed separately. Substitution
gives all capacity and degree inequalities in
the reverse direction, with r=2−2z. The
all-nonnegative case adds v+w≤1,y+u≤1.
The paired-negative case adds 2z−x−w≤1;
the remaining signs follow from the sign
relations above.

For the all-nonnegative corner bound put
k=1+x−a−c and start with all copies except
q0. When k≥0 take both p1,p4 in full and k of r,
which fits by u+v≥1. Its cost is
ua+vc+(u+v)k. When k≤0 trim both full originals
equally by −k/2 and use no r. The trim fits
because |a−c|≤1≤1+x. The cost is
ua+vc+(u+v)k/2. These are valid upper costs for
greedy F0. The monotonicity used in the corner
argument is that of greedy F0 itself.

## Independent exact coefficient replay

The script derives the five-dimensional corner
polytopes directly, eliminating w by Σq=2.
It enumerates exact vertices by rational clipping
and the active-rank criterion of the hardened
certificate. After each cut, all crossing old
vertex pairs are tested, which includes every
crossing edge. Full active rank identifies
exactly the vertices of the resulting polytope.

For k≥0 the law and its bound are invariant
under reflection, so choose the closed half
y≥w. This gives the stated nine vertices.
The unreduced k≥0 polytope in fact has eleven
vertices. The replay checks all 66 of its pairs
as well and obtains the same maximum. The other
two polytopes are checked without an extra
reflection cut. The vertex count convention
is thus explicit.

Every profile is checked against the actual
graph adjacency, sign, capacity, apex omission
and exact quota. The profile maps are affine
in the capacity variables on each chart. For a
weighted cost E of the corresponding law,
the symmetric coefficient on two vertex slots
is computed by
2E((vi+vj)/2)−(E(vi)+E(vj))/2.
This gives the full quadratic expansion against
the barycentric weights, so bounding every
pair, with diagonals, certifies the entire
closed chart, including its boundary.

| Chart | Vertices | Pairs | Maximum |
|---|---:|---:|---:|
| All nonnegative, k≥0, y≥w | 9 | 45 | 57/80 |
| All nonnegative, k≤0 | 9 | 45 | 7/10 |
| Paired-negative | 6 | 21 | 7/10 |
| All nonnegative, k≥0, unreduced | 11 | 66 | 57/80 |

The normalized maximum for the two new sign
cases is 19/960<1/50. The companion hardened
replay checks all eleven closed polytopes and
2703 coefficients at most 18/25. The sign union
therefore proves the whole normalized Q=2 face.

## Lift from Q≥2 and exact finite quotas

Before the copy-mass reduction, put t_i=p_i+q_i.
The three tight rows and normalization give
t0=z, t2=t3=2−z, and t1+t4+r=2. Thus t1,t4≥z
and z≤1. The q1,q4 rows still imply q0+q2,
q0+q3≤z, so q2+q3≤2. Hence q0,q1,q4 can supply
Q−2 mass. Transfer it to the matching originals.
This preserves all t_i and z,r. Original and r
rows are unchanged, copy rows can only increase,
and the z row falls to its admissible level two.
The reduced record is still on the same face.

In the graph with z omitted each donor copy
has a neighborhood contained in its corresponding
original's neighborhood, and these two types are
nonadjacent. To lift a passing apex-free half
back to the old capacities, move any selected
excess on those originals back to their copies,
one type at a time. There is enough restored
capacity and the marginal edge cost cannot
increase. This covers every admissible record
on this terminal face, without an independence
or strictness assumption.

For a finite host express the fractional half
in vertex units. On odd order trim half a
vertex in mass, then for both parities round
by concave pair exchanges at the integer quota.
Each exchange can fix a fractional coordinate
without raising unordered edge cost. The final
size is floor(n/2) and the final edge count is
at most floor(n²/50).


<a id="wall-reduction"></a>
## Closed coverage by the three walls

Put P=z−x, T=2−z, U=T−u, V=T−v and d=1−P.
The lower bounds are a≥max(z−y,d) and c≥max(z−w,d),
and the upper conditions are a≤x+v, c≤x+u and
a+c≤x+u+v. These follow from the degree rows and
the addition sign constraints. On this domain
z≤1, u,v≤P, u+v≥T and y+w≤P. Hardening imposes
v+w≥1 and y+u≤1 as well.

For fixed copies and z the signed additions are
c−d and a−d in F2 and F3. For i=1,2,3,4 the starter fills all copies except q_i, together with the exterior neighbors of q_i. Write M=x+u+v. The q_2 starter costs x(a+r)+vr+wV. Its quota increment is c−d. The prices at p4 and q2 are T+x and T+x+u−c, respectively. The increment fits p4 because P≤1; it fits q2 since P+c−1≤P+x+u−1≤u. Consequently the minimum of these two legal additions has the score below, with B2=(x+v)M+wV−d(T+x). Reflection yields B3=(x+u)M+yU−d(T+x). F1 trims p2, which fits since p2+delta1=1−z+x+y≥0. F4 adds at q4, which fits since delta4−w=x+v−1≤0. The score formulas are
F2=B2−v a+V c−(c−d)(c−u)_+ and its reflection
F3=B3−u c+U a−(a−d)(a−v)_+. The B terms depend on
the copies and z only. Move a,c backward along
(u,U). The change in the linear part of F2 is
nonnegative because UV−uv=T(T−u−v)≤0, and that
of F3 is zero. Both subtracted hinge products
are nondecreasing in their respective argument
on the allowed domains, so lowering a,c cannot
lower F2 or F3. F1 and F4 depend only on q,z.
F0 is nonincreasing in a,c by its two greedy
quota formulas. Thus all five strict failures,
if present, persist until a lower wall. Lowering
a,c preserves their upper bounds and increases
r, and the lower bounds keep their quota signs.
The movement cannot vanish in both coordinates
because u+U=T>0.

The r degree and hardening give
w≥1−v≥1−P and y+w≤P. Consequently
z−y=x+P−y≥x+w≥d. Hence a=d can only occur
as a lower wall when it already lies on L.
The three covering walls are therefore
L with a=z−y, R with c=z−w, and D with c=d.
Equality cases lie in the closed charts.

For each wall split the F0 quota at a+c=1+x.
The first regime fills both originals and uses
r for the remainder. Above the split, fill p1
first if u≤v and p4 first if v≤u, with the
other taking the remainder. The ties are
allowed. The top-up capacity is at least 1+x because u+v≥2−z≥1. Each original has capacity at most 1, so the first filled type fits the quota in the larger-total regime. On L and R split the both-originals
case further at y=w. This gives exactly the
eleven closed charts. The checked actions
A through G are respectively F0, F1 trimming
p2, F2 adding p4, F2 adding q2, F3 adding p1,
F3 adding q3, and F4 adding q4.

## Exact vertex and coefficient replay

The replay starts from a bounding simplex in the seven
coordinates: each is nonnegative and their sum is at
most six because they are distinct capacity entries.
It clips by all coordinate, degree, hardening, wall,
and quota-region constraints using rational arithmetic.
After a halfspace cut a new vertex lies on a crossing
edge of the preceding polytope. Enumerating all crossing
pairs includes every such edge. The full active-rank
test keeps exactly vertices; a feasible point with
deficient rank could move in both directions along
a nonzero active null vector. This argument remains
valid as the wall equalities lower dimension, because
both inequalities of each equality are kept.
This establishes complete vertex lists without a
floating hull or vertex oracle.

Vertices are sorted lexicographically by
(x,y,u,v,z,a,c). The four overrides in L p1-first use one-based vertex positions 1, 4, 5, and 7. The fifth row for R with both originals and y≤w uses A30B12C50D9G79. Each integer weight string
is normalized by its own sum. Every action used
anywhere in a chart is checked at every vertex of
that chart, including vertices that put zero probability
on that action. Its occupancy is affine in the capacities
on the chart, so these exact quotas and capacity bounds
are sufficient for all barycentric combinations.

For each action the checker computes its unordered
energy and its polarized coefficient from midpoint costs,
and independently compares that coefficient against the
symmetric bilinear edge sum. If t_i are barycentric
weights for a capacity vector, apply an action to that
actual vector with probabilities Σ t_i pi_i. This gives
an expected cubic. For a triple of barycentric slots its
symmetrized coefficient is

    (pi_i · B_jk + pi_j · B_ik + pi_k · B_ij)/3.

Unordered triples with repetition suffice because the
coefficients are symmetric. Equivalently the cubic is
the expectation of these coefficients for three
independent vertex draws with probabilities t_i.

| Chart | Vertices | Coefficients | Equal to 18/25 |
|---|---:|---:|---:|
| L both y≥w | 9 | 165 | 2 |
| L both y≤w | 14 | 560 | 2 |
| L p1 first | 12 | 364 | 0 |
| L p4 first | 12 | 364 | 0 |
| R both y≥w | 11 | 286 | 2 |
| R both y≤w | 13 | 455 | 1 |
| R p1 first | 11 | 286 | 0 |
| R p4 first | 7 | 84 | 0 |
| D both | 7 | 84 | 0 |
| D p1 first | 5 | 35 | 0 |
| D p4 first | 4 | 20 | 0 |

All 2703 coefficients are at most 18/25, with seven
equalities and smallest positive gap 1/129600.
Thus some action passes at every wall point. A strict
failure off the walls would move to a strict failure
on a wall, which is impossible. This proves the closed
hardened chamber.
