# Expansion, quantitative independence and the symmetric reserve

Sources checked against the supplied erdos128_transport.md §§1,3,6 and [Razborov v2, Theorem 3.6 and §4.5](https://arxiv.org/html/2104.09406v2#S4.SS5). Everything in A/Expansion.lean is proved directly. A/Reserve.lean also imports the general real transportation theorem in B/Flow.lean.

## Scope

* V is an arbitrary finite type. Graph.adj is a symmetric relation. Graph.free forbids a triangle even with repeated labels, which also excludes loops. D sums weights over the open neighbourhood. E is directed. Q divides the diagonal evaluation of E by two. A subweight zero outside a vertex set computes exactly the induced cost.
* MaxI is a witness and upper bound for the maximum mass over independent subweights. existsMaxI proves existence by maximizing over finite sets and saturating supports. Has is exact quota feasibility with a weak cost bound. Fail is the negation of affordability at quota 1/2. Thus a strict minimum above 1/50 suffices immediately. These proofs avoid invoking the existence of a quadratic minimizer.
* Hered asks for half affordability for subweights bounded by w that omit a positive label. The stated arbitrary-reweighting assumption on proper support implies this weaker condition directly. Only the remainder R is used. No hereditary statement for an edge-deleted graph is needed.
* bounds and expansion prove the interval for α and the strict neighbourhood inequality. The input x of expansion is w restricted to an independent set, encoded by saturation on each positive coordinate and M x > 0. symmetricReserve uses strictly positive w and any δ below or equal to every weighted degree, including their minimum. Its floor is k w_i w_j on edges and zero elsewhere. No simultaneous upper capacity is claimed.

## Quantitative bound without a published axiom

The statement in the cited article needs care when the maximum independent fraction exceeds 1/2, since its displayed right side becomes negative. Thin the independent set to one half for zero cost in that range. The theorem razborov permits any b in [3/8,1/2] below or equal to the maximum. It gives a half of cost ≤ b(1/2−b)/2, including when the maximum is larger than 1/2. For mass T > 0, applying the unit result to w/T and scaling back multiplies the cost by T². This last rescaling is a paper observation. The formal quantitative result is for probability weights.

The stronger lemma large uses a seed x of mass A in [3/8,1/2] at least the maximum independent mass, with arbitrary internal edges. Its output costs at most Q(x)+A(1/2−A)/2. Here is the direct weighted adaptation of §4.5.

1. Write t=1/2−A. Add available mass at price ≤t until a half is reached or all remaining prices exceed t. Each step saturates a coordinate or completes the half. For the resulting y of mass B and u=1/2−B, Q(y)+Bu/2 ≤ Q(x)+At/2 follows from (B−A)(B+3A−3/2) ≥ 0.
2. Among remaining capacities, labels with price above B/2 are independent by disjointness of adjacent neighbourhoods. A subweight d of mass 1−α−B ≥ t+u can therefore be chosen with prices in [t,B/2]. Use the half immediately if u=0.
3. For e equal to the part of d adjacent to a label i, some i satisfies E(e,y)−(t+B/2)M(e) ≤ −t M(d)/2. Indeed average the left side with weights y_i/B, swap summations, and apply (p−t)(p−B/2) ≤ 0 to each price p on d. The formal lemma good implements this argument.
4. If M(e) ≥ u, thin e to u. Otherwise take all of e and any f ≤ d−e of mass u−M(e). Writing r=M(e), the added cost is bounded by E(e,y)+(B/2)(u−r)+r(u−r)+(u−r)²/2. Its excess over Bu/2 is at most −(u−r)²/2 − (t−u)(u−r) − t(t−u)/2. This avoids a separate second-moment optimization and gives the bound with no rational approximation.

## Quota and expansion

quota takes any half within budget and replaces it by the complementary half if cheaper. Interpolating with the full weight gives (4) using a bound on total directed mass. The zero-mass case is explicit. mantel splits off a maximum-degree neighbourhood of mass d and proves E ≤ 2d(m−d) ≤ m²/2. quota4 therefore gives the full minimum in (4). For (5), see the integrating audit's Quota.lean. In particular (4) gives a short alternative to the recursive range at a ≤ 2m/5. If Q ≤ 7m²/40, v=m/10 gives cost ≤ 239m²/5000. Otherwise an adjacent pair has degree sum above 7m/10, and completing each disjoint neighbourhood from the common remainder gives the required cheaper candidate by the pair estimate. The recursive proof itself is not encoded here.

For the expansion contradiction write a=M(I), b=M(N(I)), r=1−a−b and assume bα ≤ 3a/5. With b ≤ a, combine a half of R with the required mass of I. With a < b ≤ 1/2, apply quota to R at increment (b−a)/2 using independent mass ≤ α−a. The scalar lemma middle bounds the product (b−a)(α−a) by b(1−5b/3)α(1−5α/3) and uses α(1−5α/3) ≤ 3/20. This proves the same bound as the polynomial endpoint test. For b > 1/2 we have b ≤ 3/5. Apply large to I+R, whose internal cost is at most r(α−a)/2. The scalar lemma upper bounds this cost by (3/5−b)/16. This includes all restoration cost directly, with no deletion step.

## Symmetric flow and verification

The residual row z_i=w_i(1−k D_i) lies between l w_i and u w_i, where l=1−kα and u=1−kδ=(3/(5α))l. This equality avoids division by a zero residual when δ=α. For any anticomplete X,Y the intersection is independent and all its neighbours lie outside the union. Expansion and the residual bounds imply z(X)+z(Y) ≤ M(z). All other cuts can use capacity M(z) on a single edge. Apply Astra.transport, symmetrize and add the floor. This argument proves existence over real weights.

Use the top-level verify.sh for the combined replay and all declaration audits.

