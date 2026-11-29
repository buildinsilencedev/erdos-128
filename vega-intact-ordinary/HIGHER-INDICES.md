# Intact indices three and higher

## Degree identities and capacities

Use the ordered core from [Łuczak–Polcyn–Reiher, §4](https://arxiv.org/abs/2002.01498). Let M=R+G+U and write the two rim capacities of each color j as b_j±d_j. The plus rim sees x and the minus rim sees y. Write K for the mean tip mass and kappa for its half-difference, so the tip masses are K±kappa. Let alpha_j,delta_j be the mean and half-difference of the two rim degree excesses over n/3 and let p,sigma be the corresponding quantities for x,y. Thus alpha_j,p>=0, |delta_j|<=alpha_j, and |sigma|<=p.

The sum of the six rim excesses is twice the mean tip mass because each core unit contributes twice to rim degrees, each rim unit twice, and each tip unit three times. Consequently K=sum_j alpha_j. The mean tip degree is sum_j b_j+K, and the mean color-j rim degree is sum_{k!=j} b_k+m_j+K. Subtraction gives b_j=m_j+p−alpha_j. The tip half-difference is sigma=sum_j d_j−kappa and the rim half-difference is delta_j=d_j−sigma. Thus d_j=sigma+delta_j and kappa=2sigma+sum_j delta_j. Since |kappa|<=K and sum_j |delta_j|<=K, this gives |sigma|<=K. Summing capacities now gives n=3M+6p.

Write s_l for the core excess at position l. The packet on B_q and its shifted positions, R_(q+1) and G_q, has degree three everywhere except four at B_q. Pairing with the excess vector yields
`w(B_q)=2K+s_(R_(q+1))+s_(G_q)+s_(B_q)`.
Indeed the triple consists of one vertex of each color. A rim sees two opposite rims and one triple position, a tip sees three rims, and a core vertex sees two rims and exactly one triple position unless it is the packet center, where it sees two. For B_q the red and green incidence thresholds against the two opposite-color triple positions are complementary, and a blue vertex sees both red and green positions precisely when its index equals q. For the R_q packet the triple is (R_q,G_q,B_(q−1)); the same comparison now gives two hits only at the red center. Canceling 3n on pairing the packet with the excess vector proves the displayed mass identity. This is valid for both blue endpoints. Consequently
`U>=2(i−1)K+s_(R_last)+s_(G_0)`.
Likewise the packets centered at R_q for q>=1, including R_last, give w(R_q)=2K+s_(R_q)+s_(G_q)+s_(B_(q−1)). Subtraction of the blue sum gives R−U=w(R_0)+s_(G_last)−s_(G_0). The G_0 degree row is 2b_G+w(R_0)+U, hence s_(G_0)=G−R−2alpha_G+w(R_0). Substituting gives G−U=2alpha_G+s_(G_last). Reflection interchanges red and green and reverses the blue order, yielding R−U=2alpha_R+s_(R_0).

The R_last degree row is 2b_R+w(G_last)+U, so R−G<=2alpha_R+s_(R_last). The reflected bound is G−R<=2alpha_G+s_(G_0). For h_j=M/2−m_j these bounds imply h_R>=(i−1)K−alpha_R and h_G>=(i−1)K−alpha_G. For blue use h_B=(R+G−U)/2>=U/2+alpha_R+alpha_G>=(i−1)K−alpha_B. All h_j are therefore at least K>=|sigma|, because i>=3. Moreover for any distinct colors j,k, m_k−h_j=h_l where l is the remaining color. Thus both adjusted top-ups h_j±sigma fit color k.

If U=0 these identities give K=0, alpha_j=delta_j=sigma=0 and R=G. Write C=R=G, so the nonblue rim capacities are A=C+p, the blue rim capacities are p, and n=6A. The whole red core, both green rims, and one blue rim have quota 3A and cost Ap. The three rims of one shore and the whole red core also have quota 3A and cost AC. The smaller cost is at most A²/2=n²/72.

For the rest normalize U=1. Then K<=1/4. Set
`R=v+t, G=v−t, a=(alpha_R+alpha_G)/2, e=(alpha_R−alpha_G)/2, s=v+p, z=v−1−2a`.
We have 0<=a<=1/8, |e|<=a, z>=|t−2e| and |t|<=1/2. Also v+|t|>=1+2a+2|e|, since each nonblue mass is at least one plus twice its rim excess. In particular s>=v>=1, n=6s+3, and the budget is D=(6s+3)²/50.

## Exterior top-up bound F1

Take the whole nonblue color j, both exterior types of the other nonblue color k, and the cheapest blue exterior mass at prices b_k±d_k until the half quota. The required blue exterior mass is rho=3/2+p+2alpha_k±t, with the plus sign when j is red. It is nonnegative since |t|<=1/2. The omitted mass ell=2b_B−rho=1/2+p−2K+2alpha_j∓t is nonnegative: the endpoint bound gives ±t<=alpha_j+1/2−(i−1)K. No other occupied edges contribute.

If d_k and d_B have the same sign, the cheaper blue exterior type has greater capacity, so cost is at most b_k rho. If they oppose, the excess over b_k rho is at most |d_k|(2|d_B|−ell)_+. Now |d_k|+|d_B|=|delta_k−delta_B|<=alpha_k+alpha_B. For x=|d_k| this bounds the excess by x(2Q−2x)_+ where
`Q <= 1/4−2alpha_j−p/2 ± t/2`.
Here we used K<=1/4. Maximizing gives Q_+²/2. Put q=1/4−2a−p/2 and r=t/2−2e. Since the derivative of x_+² is 2-Lipschitz, the mean of (q+r)_+² and (q−r)_+² is at most q_+²+r². Averaging the red and green choices thus gives
`F1 <= (s−a)(s+1/2−z) + q_+²/2 − 7t²/8 + 2te`.
The signed imbalance terms follow by expanding the mean of b_k rho and adding r²/2.

## Small-s budget

For 1<=s<=127/100, maximize the F1 bound in z by setting z=0: the derivative from q_+²/2 is at most 1/8 over 0<=z<=s−1−2a, while the first term falls at rate s−a. Use −7t²/8+2te<=8a²/7. The resulting upper bound is decreasing in a: the positive correction has derivative at most 16a/7, smaller than s+1/2, and the squared positive part is nonincreasing. At a=0 the normalized slack is the concave quadratic D−s(s+1/2)−(3/4−s/2)²/2, positive at the two endpoints with values 71/800 and 2351/2000000.

## Four-direction capacity

The reflection R_q↔G_(i−1−q) and B_j↦B_(i−2−j), together with exchanging red and green on each rim shore, preserves the graph and fixes both tips. For example s<q is equivalent to i−1−q<=i−2−s. We may therefore set m_R=v+t, m_G=v−t, m_B=1 after normalizing U=1, with 0<=t<=1/2.

A direction j→k takes N(x) or N(y) with equal probability, fills all of core color j, and takes a uniform mass h_j∓sigma from color k, where h_j=v+1/2−m_j. The sign is minus for x because the mass of N(x) is n/3+p+sigma; the mass of N(y) is n/3+p−sigma. Neither neighborhood contains a core vertex. Since n=3(2v+1)+6p, the proposed top-up gives quota n/2 on both sides. The degree identities above give h_l>=K>=|sigma| for every color l, where K is the average tip mass. For all distinct j,k the third color l satisfies m_k−h_j=h_l. Hence both h_j−|sigma|>=0 and h_j+|sigma|<=m_k. This covers all four directions on both shores, including equality.

## Four-direction law

Let theta_jk be the actual weighted density between full colors j,k. The mean unordered cost in direction j→k is
`m_j b_j + h_j b_k − sigma d_k + theta_jk m_j h_j`.
This uses independence of the apex neighborhood and the uniform partial core selection. The signed covariance term can be positive.

Use the four directions R→G,G→R,B→R,B→G with probabilities lambda/2,lambda/2,(1−lambda)/2,(1−lambda)/2, respectively, where
`lambda=(v−1/2)/(v−1/2+v−2t²)`.
It is positive and at most one half since v>=1 and 2t²<=1/2. In the law's core cost the RG density coefficient is lambda(v/2−t²), while BR and BG each have coefficient (1−lambda)(v−1/2)/2. The choice of lambda makes the three nonnegative coefficients identical. Sampling one weighted vertex from every core color, the triangle-free incidences give at most two edges, so the densities sum to at most two. Consequently substituting density 2/3 in every direction gives an upper bound for the law, even when a particular realized density exceeds 2/3.

The within-pair covariance for both direction pairs is the same, namely −sigma(d_R+d_G)/2. This is −sigma²−sigma(delta_R+delta_G)/2, at most a²/4 by completing the square. Let
```
G0=(s−a)(v+1/2)+v/3,
E=4t²/3−2te,
J=2(v−1)/3−a+g=(a+2z)/3+g.
```
At the substituted common density the two pair means net of covariance are exactly G0+E and G0−J. To compare them, if 2e>=t then 3E<=t²<=t/2<=a. Otherwise
`a+2(t−2e)−3E=(a−e)+(1−2t)(2t−3e)>=0`.
Since z>=|t−2e|, both cases give E<=J. As J>=0 and lambda<=1/2, lambda E−(1−lambda)J<=0. Thus the four-direction mean F2 is at most G0+a²/4.

## Residual slack

Use the audited exterior bound
`F1<=(s−a)(s+1/2−z)+(1/4−2a−(s−v)/2)_+²/2−7t²/8+2te`.
The last two terms are at most 8a²/7. With D=(6s+3)²/50, the slack of the 4:3 mixture multiplied by 350 is therefore at least
```
52s²−73s+13+(225−100s)a+475a²/14+50(s−a−1)z
−100(1/4−2a−(s−v)/2)_+².
```
The replay derives this polynomial and the following endpoints by exact rational expansion. Since v=1+2a+z and p>=0, the allowed z interval lies in [0,s−1−2a]. The displayed slack is concave in z on that larger interval, so it suffices to lower-bound its endpoints.

Set X=s−127/100>=0. At z=0 the positive part is at most 23/200 because a>=0 and s>=127/100. The resulting lower bound is
`28383/10000 + 98a + 475a²/14 + (1477/25−100a)X + 52X²`.
At z=s−1−2a the positive part is 1/4−2a>=0. The endpoint equals
`7779/5000 + a(315/2−3725a/14) + (2152/25−250a)X + 102X²`.
All nonconstant summands are nonnegative for 0<=a<=1/8 and X>=0. The smaller constant is 7779/5000. Thus restoring units the mixture has slack at least 7779 U²/1750000, for all s>=127/100. Some realized outcome is no more costly than the mean.
