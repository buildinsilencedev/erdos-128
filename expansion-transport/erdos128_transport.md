# Sparse halves, bounded edge transport and joint exchanges

Private mathematical review. This is a paper argument with finite arithmetic replay. It has not been checked in Lean. The sparse-half conjecture remains unresolved by this argument. All terminating decimals in this note are exact rationals.

## 1. Setup and quantifiers

Let $G$ be a finite loopless simple triangle-free graph, $A$ its symmetric zero-diagonal adjacency matrix, and $w$ a positive probability vector. Put

$$
 Q(x)=\tfrac12 x^\top A x,\quad d_x=Ax,\quad
 \beta=\min_{0\le s\le w,\ \sum s_i=1/2}Q(s),\quad
 \alpha=\max_{I\ \mathrm{independent}} w(I).
$$

An unordered edge contributes once. Write $e(X,Y)=\sum_{i\in X,j\in Y} A_{ij}w_iw_j$ for the directed rectangle mass, including both orders in the overlap.

Assume $\beta>1/50$ and that every strictly smaller support, at every weighting on the induced graph, has a fractional half of cost at most the square of its total mass divided by 50. The zero-mass case is trivial. It suffices to study these hypotheses. A failing finite graph would have a failing uniform weighting, and one could minimize the order over strict weighted failures. One can also saturate the edge set at that order, and maximize $\beta$ over the weight simplex. Neither extra step is needed below.

Indeed, $Q$ on the line $s+t(e_i-e_j)$ has quadratic coefficient $-A_{ij}\le0$. Moving to a cheaper endpoint leaves at most one partial coordinate after finitely many moves. At unit capacities and quota $n/2$, round that last coordinate down when $n$ is odd. This cannot raise the cost. The resulting count is integral so the floor in the budget follows. For the reverse direction, strict weighted failure is open by continuity. Truncate a feasible half to changed capacities and refill the missing mass, changing it by at most the $\ell^1$ distance of the two probability vectors. Approximate by positive rational weights and take a common even denominator. A half in the corresponding blowup gives a feasible fractional half. For $n=0$ use the empty set.

The only specialized input used in the proofs below is [Razborov, Theorem 3.6 and §4.5](https://arxiv.org/html/2104.09406v2#S4.SS5) in the range $.4\le a\le .5$. For total mass $T$ and independent mass $aT$ in this range, the cost of some half is at most $T^2 a(.5-a)/2$. If the maximum is larger, use monotonicity up to $.5$ and then cost zero. Rational blowups with even denominator and continuity give the weighted statement, since $.4$ is strictly above the theorem's lower threshold $.375$. This also applies after deleting edges. In particular
$$
 4/25<\alpha<2/5.
$$
For the lower bound, $d_w(i)\le\alpha$ by triangle-freeness, and $Q(w/2)\le\alpha/8$.

## 2. Main implication

For every $0\le\theta\le1$ and every $f$ with $\sum_i f_i=1/2$ and $|f_i-w_i/2|\le\theta w_i/8$, there exists a matrix $P$ with

$$
 P{\bf1}=f,\quad P^\top{\bf1}=w-f,\qquad
 \frac{1-\theta}{8}w_iw_j A_{ij}\le P_{ij}\le 50 w_iw_j A_{ij}. \tag{1}
$$

The matrix depends on $f$. It need not be symmetric. The upper bound is on individual ordered entries. Equivalently, for all $X,Y\subseteq V$, write $p=w(X\cap Y)$, $c=w(V\setminus(X\cup Y))$, $x,y$ the masses exclusive to the two sets, ordered so $x\le y$, $z=x+y$ and $q=(c-p)/2$. Then

$$
 50e(X,Y)\ \ge\ -q+\frac{\theta}{8}\min(z,2x+p+c)
       +\frac{1-\theta}{8}e(X^c,Y^c). \tag{2}
$$

For total mass $T$ multiply the first two terms on the right by $T$ and divide the entry bounds in (1) by $T$. The inequality is strict for the $\theta=1$ endpoint when $-q+\min(z,2x+p+c)/8>0$. The proof also excludes equality at zero demand on a nontrivial anticomplete rectangle with $q>0$.

To check equivalence, subtract the lower capacities $L$. The remaining marginals are nonnegative since $d_w(i)\le .4$ and $f_i,(w-f)_i\ge3w_i/8$. The bipartite max-flow cut inequality is exactly
$$
 f(X)+(w-f)(Y)-T/2 + L(X^c,Y^c) \le 50e(X,Y)/T.
$$
This follows by taking the left source-side vertices to be $X$ and the right sink-side vertices to be $Y$. For $h=f-w/2$, the maximum of $h(X\setminus Y)-h(Y\setminus X)$ is $\theta\min(z,2x+p+c)/8$. Apply the pointwise caps and $\sum h=0$ to obtain both bounds. To attain the smaller bound put opposite extreme signs on the two exclusive sets and balance on the neutral set. If there is insufficient neutral mass, reduce the absolute deviation on the larger exclusive set accordingly. This proves the equivalence for real weights. It suffices to prove (2) at $\theta=0,1$.

A complementary restriction proved in §6 is
$$
             w(N(I))>\frac{3}{5\alpha}w(I)
             \quad\text{for every nonempty independent } I. \tag{3}
$$

## 3. Two quota estimates for a proper piece

All costs and masses here refer to the piece alone. For mass $m$ and an optimal half $S$, put $W$ for the entire piece. The complementary half costs at least $Q(S)$, so $S^\top AW\le Q(W)$. For $0\le v\le m/2$ take $S+(2v/m)(W-S)$. It has quota $m/2+v$ and cost at most
$$
 (m-2v)^2/50+(2v/m)Q(W)
 \le (m-2v)^2/50+v\min(\alpha_W,m/2), \tag{4}
$$
where $\alpha_W$ is independent mass in the piece. The two bounds use degree at most $\alpha_W$ and weighted Mantel. For the latter, adjacent vertices have disjoint neighborhoods, hence degree sum at most $m$. Sum over edges with product weights and apply Cauchy to get $4Q(W)^2/m\le mQ(W)$.

We also use the larger-quota estimate
$$
  .6m\le h\le m \quad\Longrightarrow\quad
  \exists S,\quad |S|=h,\quad Q(S)\le m(h-m/2)/2. \tag{5}
$$
This range is known independently, see [Balogh, Clemen and Lidický, introduction and Theorem 1.3](https://arxiv.org/pdf/2203.15764). Here is an elementary proof given the hereditary half bound, so no additional computer-assisted inequality is needed.

Normalize $m=1$ and induct on support size. Let $a$ be maximal independent mass in the sense of maximum weight, and $E=Q(W)$. All degrees are at most $a$. For $a\le .4$ it suffices to attain mass $.6$ at cost $.05$. Adding a fraction $\lambda$ of the complement then costs at most
$$
 .05(1-\lambda)^2+.4(.6\lambda(1-\lambda)+\lambda^2/2)
 =.05+.14\lambda+.01\lambda^2\le .05+.2\lambda .
$$

For $a\le .38,E\le .17$, expand a half by a fifth of its complement. Direct expansion gives at most $.64(.02)+.08a+.04E\le .05$.

For two disjoint independent subweights of masses $b,d\le .4$ let the remaining mass be $r=1-b-d$. Complete each separately using fractions $\lambda=(.6-b)/r$ and $\mu=(.6-d)/r$ of that remainder. These are positive and at most one. The resulting costs satisfy $E_1/\lambda+E_2/\mu\le ar$ by summing degrees over the remainder and using $\lambda+\mu\le2$. Thus
$$
 \min E_i\le a(.6-b)(.6-d)/(1.2-b-d).
$$
When $a\le .38,E\ge .17$, some edge has endpoint degree sum at least $4E$ by Cauchy. Its independent neighborhoods are disjoint, so use them and bound the last expression by $a(.6-(b+d)/2)/2\le .0494$.

When $.38\le a\le .4$, take a maximum independent set $I$. Outside it, the vertices with degree into $I$ greater than $a/2$ form an independent set by the common-neighbor test. If their mass is at least $11/40$, use the preceding pair bound with $b=a,d=11/40$. After subtracting $.05$ and multiplying by the positive denominator, the result is $-(260a^2-196a+37)/800<0$. Otherwise the remaining low-price set has mass $\ell\ge29/40-a$. Set $h'=.6-a$. If $h'\ge .6\ell$, use induction on this set to fill $h'$ alongside $I$. Since $\ell\ge29/40-a>h'$, the cost is at most
$$
 ah'/2+\ell(h'-\ell/2)/2
 \le .05+(231-1600a^2)/6400\le .05.
$$
If $h'\le .6\ell$, thin an inductive $.6\ell$ selection to cost at most $5(h')^2/36$ inside that piece. Including the edges to $I$ costs at most $.05-a(65a-24)/180\le .05$. Recursion only uses proper induced low-price sets.

When $.4\le a\le .5$, write the quota as $.5+v$. Take $I$ and a low-price subweight of mass $\ell=1-2a$ outside it, which exists by the same common-neighbor argument. The remaining mass is $a$. Add fraction $(v-\ell/2)/a$ of the remainder, which lies in $[0,1]$. Weighted Mantel and the whole degree bound give cost at most $a\ell/2+\ell^2/4+a(v-\ell/2)=av+\ell^2/4\le v/2$, since $v\ge .1\ge\ell/2$. When $a\ge .5$, thin or extend $I$, at cost at most $a(.5+v-a)_+\le v/2$. This includes the one-vertex base case.

## 4. Rectangle proof

Use total mass $T$ to allow rescaling. Denote $e=e(X,Y)$. Delete every edge between $X,Y$ in either order. Restoration on the same selected half costs at most $e$, because each deleted edge was counted at least once. In the modified graph the exclusive pieces of masses $x,y$ are anticomplete to each other. The intersection of mass $p$ is independent and anticomplete to both pieces. Their individual induced graphs are unchanged. Write $D=\min(z,2x+p+c)/8-q$. When $D\ge0$ and $q>0$ both pieces are proper. More generally we can dismiss empty $X$ or $Y$ directly from the flow cut condition by nonnegative residual marginals, so in what follows both exclusive pieces are proper.

**A first estimate.** Combine optimal halves of the exclusive pieces with as much intersection as needed, up to mass $p$. If $q>0$ we still need $q$ mass, which can be added anywhere in the original graph with cost at most $.4Tq$ by the degree bound. It follows that
$$
 50e>T^2-x^2-y^2-20Tq_+
      \ge T(x+p+c-20q_+). \tag{6}
$$
Here $x^2+y^2\le Ty$. Also $e(X^c,Y^c)\le .4T(x+c)$, since the smaller complement has that mass. For $\theta=0$, inequality (2) follows because $-q+.05(x+c)\le x+p+c-20q_+$ if $q\le0$ or if $19q\le .95(x+c)+p$. In the remaining case $q>.05(x+c)$, so the required right side is already negative. For $\theta=1$ and $q\le0$, $D\le (2x+p+c)/8+(p-c)/2\le x+p+c$ also suffices.

**Positive gap.** For $\theta=1,q>0,D\ge0$, rescale so $q=1$. Now
$$
 c=p+2,\quad T=t+2p,\quad t=z+2,\quad z\ge8,\quad x+p\ge3,
 \qquad D=\min\{(z-8)/8,(x+p-3)/4\}.
$$
We will show $50e>TD$. Take the intersection fully and ignore the exterior. The exclusive pieces need total quota $z/2+1$. A modified-graph cost bound $E$ gives $50e>T^2-50E$. Except in the first case $E$ is independent of $p$. Increasing $p$ adds $2p(T+t)$ to this last lower bound. In particular it suffices to show, with $F=t^2-50E$, either
$$
       F\ge t(z-8)/8\quad\text{or}\quad F\ge t(x-3)/4. \tag{7}
$$
Indeed $TD=tD+2pD$, where $2pD\le pT/4$, and the second alternative needs at most an additional $tp/4$.

**Case 1, $x<2$.** Let $a'$ be maximum independent mass after deletion. If $a'\ge T/2$ we have $e>T^2/50$, enough since $D\le T/8$. Otherwise
$$
   a'\le .4T+e/(.15T).
$$
This follows from the Razborov bound and restoration whenever $a'\ge .4T$, and is immediate below that. The larger exclusive piece has independent mass at most $a'-p$. Take all of the smaller one and apply (4) to the larger with $v=1-x/2$. By Mantel, the target slack before the additional $e/(.15T)$ term is bounded below by
$$
 S(p)=\frac{T^2-(z-2)^2}{50}-\frac{x^2}4-(.4z-.2p+.8)(1-x/2).
$$
At $p_0=3-x$, this is $1+.22x-.07x^2+.12x(z-8)>0$. The increase is at least $(p-p_0)T/25\ge .16TD$ by differencing the two squares. Restoration and the degree correction together cost at most $e(1+1/(.15T))\le5e/3$, since $T\ge10$. Hence $50e>TD$.

**Case 2, $x>10$.** Put the entire unit of extra quota on the smaller piece using (4) and take a half of the larger. Then $50E=(x-2)^2+25x+y^2$ is an upper bound in scaled cost units. For the second alternative in (7),
$$
 4F-t(x-3)=(7x+19)(y-x)+6x^2-48x+6>0.
$$

**Case 3, $2\le x\le10,\ y\ge6$.** Again put the extra unit on the smaller piece, now by (5). Thus $50E=25x+y^2$. For $6\le y\le7$, $8F-t(z-8)$ is concave in $y$ and its two endpoint values are $7x^2-78x+240$ and $7x^2-64x+265$, both positive. For $y\ge7$ use
$$
 4F-t(x-3)=3x^2-34x+155+(7x+19)(y-7)>0.
$$

**Case 4, $y\le6,z\ge10$.** Each piece has mass $4\le m\le6$. Give each an extra half unit. For $m\le5$ use (5) at cost $m/4$. Above 5 thin a $.6m$ witness to $(m+1)/2$ at cost
$$
  5(m+1)^2/144=m/4+(m-5)(5m-1)/144\le m/4+(m-5)/4.
$$
Since $(x-5)_++(y-5)_+\le z-9$, use $E=z/4+(z-9)/4$. At $v=z-10$, $F-t(z-8)/8=(7v^2-22v+28)/8>0$.

**Case 5, $2\le x\le y\le6,\ 8\le z\le10$.** Use (5) with quotas $x/2+1-y/10$ and $.6y$. The lower guard on the first comes from $z\le10$, the upper from $x\ge2$. Write $u=z-8$, $H=(y-x)/2$. The cost bound is
$$
 E(H)=z/4+H(u/20-.1+H/10),\qquad
 0\le H\le\min(2-u/2,1+p+u/2-4D),\quad 0\le D\le u/8.
$$
We need $T^2/50-E(H)-TD/50\ge0$. The expression is concave in $H$. At zero the slack before subtracting $TD/50$ is $.15u+.02u^2+.8p+.08pu+.08p^2$, which suffices. When $u\le1.5$ and $p\le1$ use the other endpoint $1+p+u/2-4D$. The slack after subtraction is
$$
 D(.2+.58u+.76p-1.6D)+p(.7-.07u-.02p)+u(.05-.03u)\ge0.
$$
Otherwise use endpoint $2-u/2$. Before subtraction the slack is
$$
 u^2/50+(u-1)/5+.8p+.08pu+.08p^2 .
$$
For $u\ge1.5$, the second term alone is at least $.1$ and $TD/50\le .06+.01p$. For $p\ge1$ the negative part is at most $.2$, covered by $.8p$ with room to spare. This exhausts the cases and proves (1)–(2).

## 5. What the bounds buy

At $\theta=1$, if $e(X,Y)=0,\ q>0$, strictness forces $q>\min(z/8,(x+p)/3)$. In particular two disjoint anticomplete sets of masses $x\le y$ with positive exterior mass $c$ satisfy $c>\min((x+y)/4,2x/3)$ when both are nonempty. At $\theta=1/2$, every half in $[7w/16,9w/16]$ has a transport with entries between $w_iw_j/16$ and $50w_iw_j$ on every edge.

These are restrictions on **actual edge mass** for all rectangular cuts. The transports provide legal equal pieces of the two shores but need not preserve the quadratic interaction of choices made from those pieces.

## 6. Independent expansion

Normalize $T=1$. Let $I$ have mass $a>0$, its open neighborhood mass $b$, and the rest $R$ mass $r=1-a-b$. The independent mass in $R$ is at most $\alpha-a$. Suppose $b\le ka$, $k=.6/\alpha$, so $b\le .6$.

If $b\le a$, take an optimal half of $R$ plus mass $(a+b)/2$ from $I$, giving cost at most $r^2/50$. For $a<b\le .5$ take $I$ fully and apply (4) on $R$ with $v=(b-a)/2$. The bound is
$$
 U(b)=(1-2b)^2/50+(b-a)(\alpha-a)/2.
$$
Its polynomial extension is convex on $[a,ka]$. At $a$ it is strictly below $.02$. At $ka$ its excess over $.02$ is
$$
 a[\alpha(k-1)/2-.08k]+a^2[.08k^2-(k-1)/2].
$$
The first bracket times $2\alpha$ is $-(\alpha-.3)^2-.006$, and the second is $.08(k-1.25)(k-5)<0$ since $1.5<k<3.75$.

For $.5\le b\le .6$, write $v=.6-b$. Delete the edges inside $R$, producing independent mass $.4+v$. Use Razborov and restore these edges on the very same selection. The bound is
$$
 .02-.15v-v^2/2+r(\alpha-a)/2.
$$
Here $a\ge5\alpha b/3$, so $\alpha-a\le5\alpha v/3$, $r\le.5-5\alpha/6$. The restoration term is at most $v/16$ by $u(.5-u)\le1/16$ with $u=5\alpha/6$. This proves (3).

A separate symmetric flow consequence is useful. Put $\delta=\min d_w$ and $k_0=(.6-\alpha)/(\alpha(.6-\delta))$. There is a symmetric edge flow with row sums $w_i$ and entries at least $k_0w_iw_jA_{ij}$. Subtract this lower matrix. The residuals $z_i=w_i(1-k_0d_w(i))$ have maximum to minimum ratio of $z_i/w_i$ at most $.6/\alpha$ when $\delta<\alpha$. By (3), $z(N(I))\ge z(I)$ for every independent $I$. This implies Hall for every $S$ by applying it to the independent $I=S\setminus N(S)$ and observing $N(I)\subseteq N(S)\setminus S$. Take the transport with both marginals $z$, symmetrize and add back the lower matrix. When $\delta=\alpha$ the lower matrix is already exact. This stronger floor is a separate result, with no simultaneous upper bound asserted for it.

## 7. One remaining sufficient condition

For a fractional half $s$ let $t=w-s$, and assume there exists a price $\lambda$ with $d_s(i)\le\lambda$ on $s_i>0$ and $d_s(i)\ge\lambda$ on $t_i>0$. A minimizing half always has this property by single-coordinate variations. Set $p=(\lambda-d_s)_+$ and $r=(d_s-\lambda)_+$. For an exchange $0\le a\le s,0\le b\le t$ of equal mass with each support independent,
$$
 Q(s-a+b)-Q(s)=p\cdot a+r\cdot b-a^\top Ab.
$$
This is true even when the supports overlap at a split label. For any finite list and nonnegative coefficients $z_k$ with $\sum z_ka_k\le s$, $\sum z_k b_k\le t$, write $G_*=\sum z_k a_k^\top A b_k$. Then
$$
 \sum_k z_k[Q(s-a_k+b_k)-Q(s)]
 \le p\cdot s+r\cdot t-G_*
 =s^\top A w-4Q(s)-G_*. \tag{8}
$$

**Open sufficient gate.** Consider all finite, saturated triangle-free weighted graphs with positive probability weights, $.16<\alpha<.4$, the hereditary proper-support bound, (1), and (3). Show that there exist a globally minimizing saturated/split half $s$ and a finite legal packing at $s$ satisfying
$$
                 G_*\ge s^\top Aw-2/25. \tag{9}
$$
Here saturated/split means that at most one coordinate is strictly between zero and its cap. This gate would prove the full conjecture by (8) and the minimal-order reduction. A version allowing any price-ordered half instead of a minimizer works if also $\sum z_k\le4$. Indeed add weight $4-\sum z_k$ on the original half to obtain a weighted mean of cost at most $1/50$. This latter certificate needs no proof of optimality. No universal existence is claimed for either version. The implication from these transport bounds to (9) remains unproved.

For fixed $s$ this packing is a finite LP. It suffices to include columns with at most one partial coordinate in total across $a,b$, measured relative to $s,t$. To prove that, fix independent supports and the common mass. Vary a pair of partial coordinates of $a$ oppositely until an endpoint is reached in each direction. The original column decomposes as a convex combination of those two columns preserving its gain by linearity. Repeat on $a$ and $b$. When a partial coordinate remains on each side, vary both by the same amount in either direction. The cross gain has quadratic coefficient $A_{ij}\ge0$. Splitting into the two endpoints preserves resource use and weakly increases average gain. This proves finite reduction without an LP duality assumption. The corresponding finite dual has prices $u,v\ge0$ and constraints $u^\top a+v^\top b\ge a^\top Ab$ on the columns. A feasible dual of cost $u^\top s+v^\top t<s^\top Aw-2/25$ refutes the condition for this particular $s$. To refute the existential form certify the hypotheses and all minimizing corners. To refute the original problem one must instead exclude **every** affordable half.


### A narrower gate using joint stationarity

For sufficiency one may also require an interior maximum of $\beta$ on this fixed graph, since a maximum exists by compactness and any boundary maximum greater than $1/50$ would have smaller support. Here is a finite form of the price condition that restricts the search further, in the spirit of the [weighted-ascent project](https://github.com/buildinsilencedev/erdos-128) and the [inertia companion](https://github.com/Jotanune/erdos-128-formalization/blob/d26e5a48/companions/companion_03_inertia_structure/en/inertia_en.tex).

Take the **upper** valid price $\lambda_s=\min_{i:s_i<w_i}d_s(i)$ on every minimizing corner and form $p_s,r_s$ as above. There exists a law on at most $|V|$ such corners with $\mathbb E p_s=\kappa{\bf1}$ for some $\kappa>0$. In fact project all $p_s$ to the zero-sum subspace. If their convex hull missed zero, separation would give a zero-sum vector $h$ with $p_s\cdot h<0$ on every minimizing corner. At nearby weights $w+\epsilon h$ take a minimizing corner. Along a subsequence its full and split pattern is fixed, so it is affine and tends to an optimal corner $s$. For its displacement $b=O(\epsilon)$ we have $b_i\le\epsilon h_i$ at full coordinates and $b_i\ge0$ at empty ones. Hence its cost change is at least $-\epsilon p_s\cdot h+O(\epsilon^2)>0$, impossible. Carathéodory in dimension $|V|-1$ gives the support bound. For each minimizing corner, $w\cdot p_s=\lambda_s/2-2\beta>0$. Equality would force constant occupied price $\lambda_s=4\beta>0$. An available vertex at this price has an occupied neighbor, and shifting a small amount along that edge drops the cost by its squared amount. Thus $\kappa>0$.

Writing $y=\mathbb E s$, the same law satisfies
$
 \mathbb E\lambda_s=4\beta+2\kappa,\qquad
 Ay=(4\beta+\kappa){\bf1}+\mathbb E r_s .
$
In particular it supplies a covering half. The law here is for one fixed simultaneous price choice. It does not authorize optimizing a different law for each vertex and combining the results. To close the conjecture it would suffice to find a legal packing at **one** corner of **one** such law meeting (9), on the remaining extremal models. A computational falsification of this narrower implication needs to check its added hypotheses.

## 8. Checks and scope

Run `python -I -B erdos128_replay.py` with a standard Python 3 interpreter. On the five main fixtures the checker enumerates every saturated/split half, checks individual exchanges and total resource use, and tests the two endpoint flow requirements by exact subset calculations. It also checks scalar polynomial identities by interpolation over a product grid. Those identities have individual degree at most two. The proofs of the inequalities and the range splits are in this note.

| Control | Corners | Minimum | Exhibited gain | Threshold (9) | Largest directed radius without entry bounds |
|---|---:|---:|---:|---:|---:|
| Uniform pentagon | 30 | 1/50 | 3/25 | 3/25 | 1/4 |
| Uniform Petersen | 252 | 1/50 | 7/100 | 7/100 | 1/4 |
| Uniform Clebsch | 12,870 | 1/64 | 3/32 | 61/800 | 1/3 |
| Irregular 200 | 76,180 | 147/20000 | 499/5000 | 337/5000 | 35/186 |
| Irregular 18 | 2,440 | 1/54 | 31/324 | 727/8100 | 1/4 |

The 18-copy graph on twelve labels is saturated. The six prescribed edges $(2i,2i+1)$ have matching endpoint capacities $(1,2,2,2,1,1)$ per pair. Across all 64 ways of selecting one whole endpoint per pair the minimum combined cost with the complementary orientation is 13. Its average $6.5$ exceeds the budget $6.48$. Choosing labels $0,2,4,7,9,10$ costs 6 while the complement costs 7. A different unrestricted selection and its complement both cost 6. Thus a fixed-pair two-shore averaging rule fails even on a host with (1) and (3). This does not exclude more flexible pairings or the exchange criterion.

A further cap stress test is built into the replay using uniform cycles with cloned labels. Splitting any label into positive-mass independent twins leaves the original optimization invariant. Transport can be lifted or combined by the same proportional split when profiles are split proportionally. The replay separately checks all rectangular cuts on a nonuniform eight-label Andrásfai host with small entries, without assuming any lift for arbitrary profiles.

## 9. Lean and verification plan

Use the existing Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 pins in a private separate checkout. Keep all public files and previous hashes unchanged. Treat the above as candidate lemmas. For a complete audit check each definition expansion and the count-once versus directed convention explicitly.

1. Formalize the hereditary subpiece quota lemmas (4) and (5), including zero mass, the low-price recursion and the support induction. Supply a checked quantitative weighted large-independence lemma, including deletion, by adapting Razborov §4.5. The qualitative independence cutoff alone does not pay the restoration term.
2. In a disjoint file prove the five scalar cases and the endpoint cut estimates. In the graph bridge represent deletion by an unordered set and prove that the lost energy on the same selected half is at most the directed rectangle mass, with no extra factor on the overlap. State the rectangular bound before the flow corollary. A real max-flow proof or a proved compactness limit from rationals is needed for (1).
3. Independently formalize (8), finite column splitting and soundness of both forms of the gate. Use an exact rational primal/dual checker before searching for a failed gate. Stop first on a checked obstruction or a proof of the stated quantified gate. Report any unresolved implication with its precise type. A timeout or a failed search gives no theorem.

For every exported claim require an isolated clean build from pinned sources, full log, expanded statements and transitive axiom reports limited to propext, Classical.choice and Quot.sound. Reject placeholders, assumed target lemmas and compiler-trust shortcuts. Re-run the standalone arithmetic independently and treat all computed fixtures as scoped tests. Nothing here uses the December moving-quota account as an axiom.

