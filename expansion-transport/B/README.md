# Rectangle and bounded transportation audit

## Scope

The entry point is `B.Rectangle`. Theorems `Astra.rectangle` and `Astra.boundedTransport` prove (2), including the strict endpoint, and (1), respectively. Both assume a finite symmetric triangle-free graph, strictly positive weights of sum one, failure at that weight and the hereditary half bound. In the shared definitions, failure excludes even an exact fractional half with cost at most 1/50. Hered suffices on subweights dominated by the given weights which omit at least one positive label. These are necessary consequences under the assumptions of the note. Neither assertion decides whether such failures exist.

The Lean proof uses the checked weighted independence result `AstraA.razborov` on the deleted graph, `AstraA.quota`, `AstraA.mantel`, and the team's separate proof of `AstraA.quota5`. There is no additional literature hypothesis in either final theorem. Intermediate cost assumptions in Scalar are discharged in Graph and Rectangle.

## Counting and witnesses

Write M(i,j) = w(i)w(j) on edges and zero elsewhere. The code sums all ordered pairs in X × Y, including both orders of an edge in the overlap. A selection s uses fractions of labels, so its actual vector is s(i)w(i). `Astra.cost_eq` identifies the cost with Q of that actual vector. The deleted graph is symmetric because its mask is the union of X × Y and Y × X. For the *same* selected half each ordered missing summand is at most the sum of those two masked edge masses. Summing and dividing by two gives exactly the directed rectangle upper bound. This argument also works when X and Y coincide.

For the first estimate, use half quotas on the two exclusive pieces. If c ≥ p take the whole intersection and (c−p)/2 of the exterior, otherwise take (c+p)/2 from the intersection and no exterior. The degree bound charges at most 2/5 per unit added. The only case with the larger exclusive mass equal to 1 requires no proper-piece hypothesis. For positive gap use all of the intersection and no exterior. For Case 1 an independent subweight on the larger exclusive piece extends by the full intersection after deletion. Apply the quantitative bound at min(b+p,1/2) whenever b+p exceeds 2/5. Restoration gives either 50e>1 or 3(b+p−2/5)≤20e.

## Scalar checks

All guards use homogeneous coordinates. The proof avoids division by q. With q positive and D nonnegative we have z≥8q and x+p≥3q+4D.

* For x<2q take the smaller piece in full, then add q−x/2 to the larger half. This lies in [0,y/2]. The excess cost from the independent mass correction is at most 2e/3 by T≥10q.
* For x>10q put all q on the smaller piece using the Mantel version of the extension. The complementary piece stays at half.
* For 2q≤x≤10q and y≥6q the same allocation is eligible for the large quota estimate. The proof splits at y=7q and uses nonnegative products and squares.
* For y≤6q and z≥10q both pieces lie in [4q,6q]. Each receives q/2. Above 5q a witness at 3m/5 is scaled down, giving 5(m+q)²/144.
* In the remaining regime the excesses q−y/10 and y/10 sum to q. The first lies in [x/10,x/2]. The endpoint argument for H=(y−x)/2 uses H≤2q−u/2 and H≤q+p+u/2−4D with u=z−8q. It uses the latter when u≤3q/2 and p≤q. The slack at either chosen endpoint and at zero is nonnegative.

Scalar also proves the lower-capacity endpoint and interpolation. The proof of the upper endpoint uses strict failure, so it excludes equality even when D=0 and q>0. No strictness is asserted for arbitrary interpolated cuts.

## Real flow proof

`Astra.transport` eliminates one variable at a time under the two-sided cut constraints. For an unfixed entry (i,j), each cut containing both indices gives a lower limit for that entry after fixing it. Take the maximum of these finitely many limits and the old lower bound. Cuts containing neither give upper limits. Crossing a lower cut (X,Y) and an upper cut (S,T) with (X∪S,Y∩T) and (X∩S,Y∪T) bounds the difference by the spare capacity, including all of U(i,j)−L(i,j). Thus every upper limit is respected. Other cuts do not depend on this choice. Once all entries are fixed, singleton and complementary cuts force both marginals. This works directly over the reals, including signed lower bounds.

The profile inequality follows by summing the deviation caps on the exclusive pieces, then using zero total deviation to bound the absolute difference by twice the smaller exclusive allowance plus the neutral allowance. The Lean direction used is (2) ⇒ (1). The converse is also sound on paper. If x≤y, assign the smaller exclusive set its full positive allowance and the larger a negative allowance of magnitude min(y,x+p+c), measured in units θ/8. Put the difference on the neutral set. These totals are attainable by proportional allocation, taking zero on zero-mass pieces. If the smaller exclusive set is Y-only, reverse all signs and interchange X,Y. This attains the minimum in (2). The cut follows by subtracting the complementary rectangle from the selected rectangle and using the marginal equations and entry bounds. This converse is outside the exported Lean claims.

## Replay

Run bash verify.sh in the checkpoint root. It builds B.Rectangle together with the other modules and audits the public declarations.

A separate run of `python3 -I -B erdos128_replay.py` matched the root replay byte for byte. The first four endpoint results are printed by the supplied script, so the actual True values in control.log matter. The 4,096 split-cycle and 65,536 Andrásfai cuts are tested directly. The reduced checks on the other hosts use an arc large enough to cover a whole residual column. All are finite controls. None of the five main examples has strict failure.
