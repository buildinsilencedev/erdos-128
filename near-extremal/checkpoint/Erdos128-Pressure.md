# Sparse halves · A common insertion test with a quadratic error

Private review for Louis. These are finite paper arguments. I do not claim a proof of Erdős 128, exclusion of the scalar schedule, or a new Lean build.

## Conventions

Let A be the symmetric adjacency matrix of a finite triangle-free simple graph. Write W for a positive probability vector, $Q(u)=u^\top Au/2$, and β for the minimum over $0≤u≤W$ of mass exactly 1/2. Let B be the supremum of β over all such hosts. Diagonals vanish and Q counts unordered edges. Two partial coordinates can move in opposite directions to an endpoint without increasing Q, by concavity. Thus some true minimum is a corner, meaning at most one partial coordinate. With weights 1/n, discard the last partial entry if present. This leaves exactly floor(n/2) entries, and integrality supplies the second floor. Order zero is immediate. Any failure gives B>1/50. Conversely a strict weighted failure persists under rational approximation and an even-denominator blowup, by continuity. To see continuity, truncate to changed capacities and refill any lost mass, moving at most the ℓ¹ weight change in ℓ¹.

For a half s put D=As and ξ=s/W. Take any W-median λ of D, so the weight strictly above and the weight strictly below are each at most 1/2. Put
$$
 p_i=(λ-D_i)_+,\quad r_i=|λ-D_i|,\quad
 G_s=2Q(s)-\min_{0≤u≤W,\ \sum u=1/2}D^\top u,
 \quad Δ_s=Q(s)-β.
$$
The linear minimum is $λ/2-\sum W_i p_i$ by increasing D order. All medians give this formula, even with ties. In particular
$$
 0≤G_s≤\sqrt{2Δ_s},\qquad
 \sum_i W_i r_i=s^\top AW-4Q(s)+2G_s.\tag{1}
$$
Indeed for a linear minimizer u move from s toward u by proportion $G_s≤1/4$. Since $\|u-s\|_1≤1$, $Q(u-s)≤1/2$. The energy falls by at least $G_s^2/2$. The second identity follows by expanding the absolute values. At a true minimum G vanishes, occupied entries have $D_i≤λ$ and available ones have $D_i≥λ$. The upper price from the question is a valid median.

A schedule h at mesh 1/(2K) is nonnegative, nondecreasing and constant on the mesh bins, allowing a separate endpoint at 1/2. A column at s removes $0≤a≤s$ and adds $0≤b≤W-s$ of the same mass q. Write $g=a^\top Ab-Q(a)-Q(b)$. For independent supports this is the required gain. For arbitrary supports the same net gain satisfies
$$
 g≤\sum_i(a_i+b_i)r_i+\min(Δ_s,q^2)
 ≤\sum_i(a_i+b_i)(r_i+\sqrt{Δ_s}/2).\tag{2}
$$
The expansion of Q(s−a+b) gives the first bound with Δ, and $g≤q^2$ gives the other. No resources are combined across origins.

## 1. A transport inequality on the actual corner law

Let π₀ be any probability on true minimizing corners with upper prices and insertion value at most d₀. For every independent I,
$$
 E_0(λ-s(I))_+≥κ_0-d_0,\qquad κ_0=E_0λ/2-2β.
$$
Such a law exists at d₀=d by finite minimax. Define $e_i=E_0p_i-κ_0+d_0$. Then $e_i≥0$ by the neighborhood test, and $\sum W_i e_i=d_0$ by (1).

For each i and independent Y disjoint from N(i), take arbitrary state-dependent demands $0≤z(s)≤s$ supported on Y with $\sum z(s)≤p_i(s)$. There is a flow on original edges from Y to N(i) with row bounds $E_0 z_j$, column bounds $E_0 s_k$, and total at least $\sum E_0 z_j-e_i$. Indeed for $Z⊂Y$ let $X=N(i)\cap N(Z)$. The set $(N(i)\setminus X)\cup Z$ is independent. The insertion inequality and
$$
 (λ-s(N(i))+s(X)-s(Z))_+
 ≤ p_i-\min(p_i,s(Z))+s(X)
$$
give $E_0 z(Z)≤E_0 s(X)+e_i$. These are the deficit min-cut inequalities. The flow depends on the demands. It need not pair a withdrawal and a deposit in a single state.

## 2. Uniform strengthening on hosts near the global supremum

**Theorem.** Fix $0<t≤1/4$. On every finite triangle-free host with $B-β≤t²$ there exists a common **finite** law π on exact halves s with a W-median λ such that for every real profile $0≤f≤1$,
$$
 E_π\left[λ/2-2β-(λ-s^\top f)_+
       +\frac{1-t}{t}Δ_s\right]
 ≤5t+t^{-3} Q(Wf).\tag{3}
$$
Here Wf denotes coordinatewise multiplication. Moreover $EΔ≤10t²$ and $EG≤\sqrt{20}\,t$. The constants do not involve the order, number of independent sets or smallest vertex weight. The law need not consist of minimizing corners. The quadratic term charges actual conflicts, even for fractional f.

### Proof for indicator profiles

Write $k=\lceil t^{-2}\rceil$ and $Λ=(1-t)/t$. Fix k subsets $I_1,\ldots,I_k$, with repetition allowed and without independence. Delete the old edges within any of the I's. Their total Q-weight is at most $\sum Q(W1_I)$. Scale old masses by 1−t and add k mutually nonadjacent labels of weight t/k with exactly those old neighborhoods. The new graph is triangle-free. At a minimizing new half let $x_j∈[0,1]$ be the fraction of new label j selected. In old unscaled units the selected vector u has mass $1/2+h$, where $h=t(1/2-\operatorname{avg} x)/(1-t)$.

Take a lower W-median L of Au. For h>0 remove h units from occupied labels with Au≥L. For h<0 add −h units at available labels with Au≤L. The median and the mass excess or deficit guarantee the requisite capacity. Call the corrected old half s. Then
$$
 Q(u)≥Q(s)+Lh-h^2/2.
$$
The lower median λ of As is within |h| of L by the sup norm bound and monotonicity of weighted quantiles. Thus $Q(u)≥Q(s)+λh-3h²/2$. The cross term uses $u(I_j)≥s(I_j)-|h|$. The bound $x_j(s(I_j)-λ)≥-(λ-s(I_j))_+$ now gives
$$
 B≥ (1-t)^2\big[Q(s)-\textstyle\sum_j Q(W1_{I_j})-3h^2/2\big]
 +t(1-t)\big[λ/2-k^{-1}\textstyle\sum_j(λ-s(I_j))_+-|h|\big].
$$
Since β≤1/8, the combined loss $(1-t)²3h²/2+t(1-t)|h|+t²β$ is at most t². Subtract β and divide by t(1−t). Writing $b(s,λ;I)=λ/2-2β-(λ-s(I))_+$ yields
$$
 k^{-1}\textstyle\sum_j b(s,λ;I_j)+ΛΔ_s
 -Λ\textstyle\sum_j Q(W1_{I_j}) ≤ 2t/(1-t).
$$

For any distribution on subsets choose k independent draws. The expected supremum over (s,λ) of the population bracket minus its empirical mean is at most $2/\sqrt k$. Subtract an independent empirical sample instead, an upper bound by Jensen. Swap paired draws with independent random signs and use subadditivity of the supremum. For the single signed supremum of the hinge, contraction removes the positive part. The one-sign argument is
$$
 \max_{u,v}(c_u+c_v+φ(z_u)-φ(z_v))
 ≤\max_{u,v}(c_u+c_v+|z_u-z_v|)
$$
for any 1-Lipschitz φ. Swapping u,v identifies the right side with the sum of the two linear signed suprema. Iterate over signs. The linear form $λ-s(I)$ is the inner product of $(λ-1/4,-ξ)$ and $(1,1_I-1/2)$ in $\mathbb R\oplus L²(W)$. The squared norms are at most 9/16 and 5/4, with product less than 1. Signed cross terms vanish in the mean square of the sum.

The empirical penalty has exactly its population mean. Averaging the deterministic bound with the supremum discrepancy added shows that for each opponent distribution some (s,λ) achieves the population bound with cost coefficient kΛ and right side $2t/(1-t)+2/\sqrt k≤5t$. Fix one corrected pair for each possible k-tuple before taking expectations. All samples take values in this finite list. Finite matrix minimax therefore gives one common law, with right side at most $14t/3$ before rounding the constant up. Finally $kΛ≤t^{-3}$.

### Fractional profiles and simultaneous quantifiers

Replace each old label by M equal independent copies. Both β and the original fields on copies of a label are unchanged after aggregating any selection. Apply the indicator theorem there and project the resulting law back to (s,λ). For a given f choose a random set including each copy independently with its label probability $f_i$. Its expected internal Q is exactly Q(Wf) since every edge has distinct endpoints. Conditional on the selected half the random selected mass has mean $s^\top f$ and variance at most 1/M. The hinge is 1-Lipschitz, so the projected law satisfies (3) with an extra $M^{-1/2}$ simultaneously for every f. Choose $M=\lceil9/t²\rceil$. This costs at most t/3, giving exactly the advertised 5t with a finite law. This is why one may charge Q(Wf) rather than all the edges of the support.

Average (3) over $f=1_{N(i)}$ with weights Wᵢ. The quadratic terms vanish. By (1) the result is
$$
 (Λ+2) EΔ ≤5t+EG ≤5t+\sqrt{2EΔ}.
$$
Since Λ+2≥1/t this implies $EΔ≤10t²$. This proves the theorem.

## 3. Bounded flows and a test visible to the schedule

Use the law of (3). With $κ=Eλ/2-2β$ and $e_i=E p_i-κ+5t$, all eᵢ are nonnegative and
$$
 \sum W_i e_i=5t+EG-2EΔ≤(5+\sqrt{20})t<10t .
$$
For any i and independent Y disjoint from N(i), choose demands as in §1 under π. For every $Z⊂Y$ and **every** $X⊂N(i)$ the profile $(N(i)\setminus X)\cup Z$ now gives
$$
 E z(Z)≤ E s(X)+e_i+t^{-3}
     \sum_{j∈ Z,k∈ N(i)\setminus X}W_jW_k A_{jk}.\tag{4}
$$
This proves the same flow conclusion with the additional arc caps $t^{-3}W_jW_k$ on actual edges. In detail, use source arcs with capacities $E z_j$, sink arcs with capacities $E s_k$, and the displayed internal capacities. A cut containing exactly Z on the left and X on the right has capacity at least the total demand minus eᵢ. This is a fractional matching with one common family of expected supplies. Varying i or Y yields different flow problems.

One consequence can be read without a flow algorithm. Write $D_i=(As)_i$. For each ordered pair (i,j),
$$
 E\min\{p_i,(D_j-λ)_+\}
 \le E\min\{p_i,s(N(j)\setminus N(i))\}
 \le e_i+t^{-3}(A\,\mathrm{diag}(W) A\,\mathrm{diag}(W) A)_{ij}.
$$
The last term counts weighted three-step walks. Common neighbors have no edges into either neighborhood by triangle-freeness. Take X empty and demands totaling the minimum in the middle term. The first inequality is immediate when $p_i=0$ and otherwise uses $s(N(i))≤λ$. For example, if we average over any coupling of W with itself, the e term is <10t, even for an adversarial coupling. If E and T are present one may use twice the symmetric reserve flow of T at zero tilt as such a coupling, or the general tilted marginals with the corresponding bounded change of measure. No inference that the expected transport is a legal exchange at any single corner is valid.

For an **actual origin** u and any of its independent equal-mass columns (a,b), let $f=(a+b)/W$. It is in the box, even when u splits a label, and $Q(Wf)=a^\top Ab$. Therefore every schedule covering that column satisfies
$$
 \sum_i(a_i+b_i)h(r_{ui})
 ≥ a^\top Ab
 ≥ t^3\left[κ+ΛEΔ-5t-E\left(λ-\sum_i ξ_i(a_i+b_i)\right)_+\right]_+ .\tag{5}
$$
The expectation is an insertion test, not the origin of the column. This lower bound loses scale as t decreases. Neither (4) nor (5) provides gain of a fixed positive size in the limit.

## 4. One simultaneous obstruction required by a failure

Here is a version requiring only finite lists. Use $0<t≤1/100$ and $k=\lceil t^{-2}\rceil$. Condition π on $Δ≤t$. The omitted probability is at most 10t. Drop the nonnegative Δ penalty before conditioning. The bracket has range of length at most 1/2, since $λ/2-(λ-s^\top f)_+$ lies in [−1/4,1/4]. Thus the conditional law has expected bracket at most $10t+t^{-3}Q(Wf)$.

There is a uniform list of k such pairs with
$$
 \operatorname{avg}_{j=1}^k
 [λ_j/2-2β-(λ_j-s_j^\top f)_+]
 ≤14t+t^{-3}Q(Wf)\qquad(0≤f≤1).\tag{6}
$$
Apply the signed-sum proof in §2 in the opposite order. The hinge class now uses (λ−1/4,−ξ) as the sampled vectors and (1,f−1/2) as the index, with the same norm bounds. The additional random λ/2 term is independent of f and has zero expected centered error. The expected one-sided supremum error is at most $2/\sqrt k$. The slack in 14t avoids any issue of nonattainment. One can also take a separate uniform list of k true upper-price corners from π₀, with error at most 3t over independent sets. Neither step presumes that independently sampled lists use matching indices.

The checkpoint's finite sequence statement, if the integer conjecture fails, supplies the following for arbitrarily small t or for any prescribed small t using δ<t/2. The hosts have positive probability weights, triangle-free saturation, $4/25<α<2/5$, strict expansion $W(N(I))>3W(I)/(5α)$ for nonempty independent I and the ordered-edge transport property T. In T, at $0≤θ≤1$ and a mass-1/2 vector f with $|f_i-W_i/2|≤θ W_i/8$, an edge flow with rows f and columns W−f has entries between $(1-θ)W_i W_j/8$ and $50W_iW_j$ on edges. These are the Base premises. The sequence has $B-β≤δ^3$ and upper-price insertion value at most $δ+δ²$, so we may require $B-β≤t²$ and $d≤t$. The identification of B here uses the supremum used in the construction of Slots.sequence, not an arbitrary number satisfying only an abstract lower bound. For each fixed host the true law of §1, the law of §2 and the list of (6) exist together.

Put $γ=(B-1/50)/2>0$ under failure. Then $β≥1/50+γ$ for small t. For any mesh width $b=1/(2K)≤t$, **one common schedule**
$$
 h(r)= b\big(1+\lfloor r/b\rfloor\big)+\sqrt t/2
$$
covers the net gains of every equal-mass exchange at every true minimum with its upper price and at **every** median pair with $Δ≤t$. This includes all the listed states. By (1) and (2) its cost at each such state is
$$
 \sum_i W_i h(r_i)≤s^\top AW-2/25-4γ+2\sqrt{2t}+\sqrt t/2+b.\tag{7}
$$
The per-mass supplement in (2) matters when many tiny exchanges are used. The error in (7) is independent of the graph order and vanishes. In particular the same strict price saving survives on the near-optimal list as well as on the true minimizers.

**A sufficient, still open finite-list task.** For each fixed saving σ>0 rule out, for all sufficiently small t, the simultaneous data below with $K=\lceil 1/(2t)\rceil$.

* A Base host with d≤t and a list as in (6) of median pairs of exact mass 1/2 with $0≤Δ≤t$.
* One schedule on that mesh covering every independent legal column at every true corner and every list entry, with $\sum W h(r)≤s^\top AW-2/25-σ$ at every one of these states.

One may additionally require the bounded flows and common-law tests (3)–(5), or coverage of all net columns, in this sufficient task. Any of these exclusions would imply the original theorem by (7). This changes the task from excluding schedules on all Base hosts with small d to excluding them in the presence of extra necessary structure for an actual failure. It need not imply the original schedule assertion on all of Base.

For a fixed rational list, (6) is finitely testable. Cut the profile cube by the k hyperplanes $s_j^\top f=λ_j$. On each polytope the violation is affine minus a quadratic. For every face solve for zero directional derivative on its affine hull and check feasibility on the face. Include dimension zero. A maximum in the relative interior is stationary. The quadratic is constant on the affine stationary solution set because the projected Hessian kills differences of stationary points. This handles singular cases and ties without a moment relaxation.

## 5. What is still missing

A flow in (4) is closer to the original edge constraints than an uncapacitated Hall test. But its row masses and column masses are expectations of selected amounts. A schedule needs legal equal-mass columns charged using the prices at the origin of each column. Even knowing two correct marginals does not give that correlation. In addition, (4) pays an inverse power of t to count conflicts. Substituting its lower bound on edge mass into an exchange estimate gives a vanishing guarantee in (5). Neither the placement nor the scale of the required gain has been recovered.

The companion notes give an unconditional independent-column bound, its sharp constant on arbitrary subresources, and a different minimax formulation testing exact-quota laws. None of the negative examples in those notes satisfies a verified all-minima obstruction to the question. No extrapolation from those examples to Base is justified.

## 6. A sharp distinction on Base itself

Here is a structural obstruction to replacing the column constraints by two explicit aggregate estimates. This is **not** an obstruction to the original schedule. It applies to every resolution and every choice of minimizing corners on the control.

For arbitrary subresources $0≤a≤s,\ 0≤b≤W-s$ of positive masses m,n let $L=\max(m,n)$, $C=a^\top Ab$, and $x=C/(mn)$. If a nonnegative schedule covers all legal columns then
$$
 \sum_i(a_i+b_i)h(r_i)≥
 \max\left\{\frac{C^2}{2L(m+n)},\ \min(m,n)^2 F(x)\right\},\qquad
 F(x)=x^2/4+r^2(1+2\log(1/r)),\quad
 r(1+\log(1/r))=x/2 .\tag{8}
$$
Take $0<r<1$ and $F(0)=0$. The proof via independent partitions is in cr25_greedy.md. In particular, to see the first bound remove maximum remaining independent classes successively from each side. For masses u,v scale down the larger class to the smaller and use coefficient $\max(u,v)/L$. This is a feasible packing. Each rectangle contributes its cross energy times $\min(u,v)/L$. At level y, classes of mass at most y on one side form a remaining suffix of independence mass at most y. A neighborhood on the opposite side is independent. Hence at most $(m+n)y$ cross weight touches either suffix. Integrating $(C-(m+n)y)_+/L$ gives the first expression. The first coefficient for equal masses is sharp as the density tends to zero for arbitrary subresources, as proved separately in j25_joint.md.

**Relaxed barrier.** On uniform Clebsch, $h\equiv3/40$ passes (8) on every subresource at every true minimum. Its cost is below the required $61/800$ by exactly $1/800$. It fails legal coverage.

To verify the continuum statement, $F(x)≤5x²/12$. In fact $r≤1/5$ since $\log5>3/2$ (use the first two terms of twice the arctanh series at 2/3). With $l=\log(1/r)$ one has
$$
 F(x)/x²=[1+(1+2l)/(1+l)^2]/4≤41/100<5/12.
$$
Put $u=\min(m,n)/L≤1$. Since $C≤uL²$, the two lower bounds in (8) divided by $m+n$ are respectively at most
$$
 \frac{u^{3/2}\sqrt C}{2(1+u)^2}≤\sqrt C/8,\qquad
 \frac{5u^{3/2}\sqrt C}{12(1+u)}≤5\sqrt C/24 .
$$
Both scalar factors are increasing up to u=1. Every minimizing corner has total cross mass 1/8, so the larger of these upper bounds is less than 3/40. This applies to all real subweights, including any applied after price thresholding.

**Exact Base checks.** Use labels 0 through 15 and XOR differences 1,2,4,8,15. The mask is triangle-free and every distinct nonedge has a common neighbor. The 393 independent subsets have maximum size five and minimum nonempty neighborhood ratio 11/5, strictly above $3/(5α)=48/25$. For T at tilt zero put 1/160 on each directed edge. At tilt one write $f_i=(4+u_i)/128$ with $|u_i|≤1$ and zero sum. For each S put $T'=N(S)$ and $c_i=1_S(i)+1_{T'}(i)$. The maximum of $\sum c_i u_i$ is the sum of the eight largest c entries minus the sum of the eight smallest. In all 65,536 cuts this is at most $4(|T'|-|S|)$, with at least 3 units of slack for nonempty proper S. This is precisely the flow cut condition $f(S)≤(W-f)(T')$. Individual arcs carry at most $5/128<50/256$. Interpolating between the zero-tilt reserve and such an endpoint flow proves all tilts with the required lower bound.

With integer unit capacities every corner is an eight-set, and checking 12,870 gives ten minima at four edges, so $β=1/64$. Each has upper price 4/16. The uniform law on all ten passes every independent set at expected bracket at most zero. The neighborhood average gives the opposite bound on d. Thus $d=0$. The raw cross count at each minimum is 32. These tests are in scalar_barrier.py.

At the particular minimum with rows given below, the following two legal columns together partition both shores.
 
| Withdraw | Add | Raw gain |
|---|---|---:|
| 0, 7, 11, 12 | 3, 4, 8, 15 | 12 |
| 1, 6, 10, 13 | 2, 5, 9, 14 | 12 |

Each costs $3/80$ under the constant schedule, less than its gain $12/256$. Any schedule covering the actual columns must pay at least $24/256=3/32$ here. Thus the relaxed blocker cannot extend to the requested blocker. In particular a proof using only (8) and any implications of Base and small d that do not further constrain h cannot work. This says nothing against more informative bounds on the edge arrangement.

## 7. Next independent check

The first verification target is the deterministic insertion inequality in §2 **before** minimax. Given any finite family of k subsets, construct the edited graph with k new slots and prove the bound on the empirical bracket with coefficient Λ on the sum of actual deleted edge weights (the weight of the union may replace the sum). Use the lower W-median correction for both signs of h. Discharge the construction, triangle-freeness, exact quota and energy expansion without importing an assumed extremal theorem. Then check the finite sampling and copying steps with $M=\lceil9/t²\rceil$. The test should fail if the graph order or least atom enters the final constants. Run the clean pinned build and transitive axiom audit with only propext, Classical.choice, Quot.sound. Exclude sorry, placeholders and assumed target lemmas. These are verification obligations, not a report that they have been executed.

The mathematical question after this check is the simultaneous exclusion in §4. Any proposed conversion of (4) must track which minimum supplies each legal column and what it consumes at every price threshold. The two-column test in §6 distinguishes a useful conversion from an aggregate bound that has already lost enough information to fail.

