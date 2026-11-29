# The intact index-two certificate

## Graph and exact cone

Use vertex order v0,…,v4,a,b,c,u,v,w,x,y. The independent replay reconstructs all 28 edges from the cyclic difference-two core, rim pairs and special tips. The graph is triangle-free. In this order the cyclic core consists of the weights on original Vega vertices 0,1,2,3,4, and its rim incidences are grouped by floor(i/2). This is the ordinary undeleted index-two instance of the Vega graphs in [Łuczak–Polcyn–Reiher, §4](https://arxiv.org/abs/2002.01498).

Let J be the all-ones matrix. For capacities T and n=sum T, write s=AT−(n/3)1. Then (3A−J)T=3s. The checked determinant is −531441. The inverse map T=3(3A−J)^(-1)s has nonnegative coefficients outside rows 0,3,11,12. Set z=s0−s3 and p=s11−s12. Those four rows are exactly

```
T0  =  z + s2 + s5 + s8
T3  = −z + s1 + s6 + s9
T11 =  p + s5 + s6 + s7
T12 = −p + s8 + s9 + s10
```

Thus s≥0 and the nonnegativity of these four displayed expressions define the entire admissible cone. All statements use the degree constraints even for zero-capacity types.

Peel min(s0,s3) times the support (0,3) and min(s11,s12) times (11,12). This leaves the signed amounts z and p unchanged. If z is positive, distribute its demand across s1,s6,s9 to attach s0; if negative, distribute −z across s2,s5,s8 to attach s3. For positive p distribute its demand across s8,s9,s10 to attach s11; for negative p distribute −p across s5,s6,s7 to attach s12. The four nonnegativity rows guarantee the respective total supplies. A donor allotted amounts alpha and beta to the two systems, each at most its slack S, can split into four types: use max(0,alpha+beta−S) for both, alpha and beta less the overlap for each alone, and the remainder for neither. All four are nonnegative and exactly preserve the two allotted amounts. The common components, the standalone s4, and the resulting one- and two-attachment donor generators give exactly the 27 supports in the replay. Conversely each generator has nonnegative capacities and meets the degree rows, as checked directly. This proves coverage, including residual demands or slacks equal to zero.

## Certificate and assembly

The packet is the full 27-generator section of the audited binary certificate. The replay reconstructs all 27 capacity vectors and their degree slacks from the graph, checks every occupation and half quota, and verifies all unordered generator pairs including diagonals.

Write T=sum_i lambda_i T_i for an admissible nonnegative combination of the generators. Set n_i=sum T_i, n=sum T, and b_i=lambda_i n_i/n. Use a single sampled outcome l for all generators with the packet's normalized probabilities. The occupation on T is sum_i lambda_i h_li/2 because the stored entries are doubled. This has exact mass n/2, stays below T componentwise. Its expected unordered cost divided by n² is b^T Q b. Polarizing the unordered graph cost and scaling the doubled occupancies gives exactly the denominator 8 sum(weights) n_i n_j in the replay.

The square certificates give a positive semidefinite correction D=sum (u/K)(a e_i−b e_j)(a e_i−b e_j)^T, so b^T Q b≤b^T(Q+D)b. Since the b_i are nonnegative and sum to one, an entrywise bound on Q+D bounds this last quadratic throughout the simplex. The 27 generators give 378 pairs, 74 outcomes of total weight 1644, and 58 positive square terms. The maximum is 3551/177552, below 1/50 by 1/4438800. At least one outcome is no more costly than the expected cost. [Finite transfer](PROOF.md#finite-transfer)
