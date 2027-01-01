# Erdős 128 · Independent pressure audit

**The common pressure law and the capacitated cut pass Lean.** The insertion states are exact halves, with an expectation bound on their excess cost. They can differ from true minimizers. The obstruction in §4 of the supplied paper remains open. No conclusion about a joint exchange, uniform schedule exclusion or the full conjecture follows here.

The private Library review and replay were read from their supplied IDs. The two copies of the review are byte-identical. The unchanged 393-declaration checkpoint was recovered from Library. The audit uses these files, without assuming additional claims from the conversation link. SHA-256 inputs follow.

    4e92aad209a31dd276553b505f1b271c30e273387cc33b9dee9933c797e8010d  Erdos128-Exchange-Audit.zip
    79021c75150247f5cdbeb83bef9e30e6d8c6cd64be0f0da4e94d92360f96ae59  Erdos128-Pressure-Replay.zip
    ee9077c25ff31bf545189bec3ec9d53156451e0badd90788c6ac8c2a3889b484  Erdos128-Pressure.md

## What Lean verifies

See logs/final-axioms.log for the types, definitions and transitive dependencies. All new names below belong to Pressure. The paper numbers the profile estimate and bounded cut (3) and (4). The conventions also use (1) and (2) for the field identities and signed exchange estimate. Both pairs are covered.

**Main theorem.** In Cuts.lean, pressure accepts Slots.Domain G (W,β), 0<t≤1/4 and Slots.B−β≤t². Domain supplies a probability host and a nonnegative lower bound on all exact half costs. Taking β to be the attained minimum gives the requested version. The proof even allows zero original weights. Slots.B is the previous supremum over finite weighted hosts.

There exists one finite probability p on pairs (s,λ), where 0≤s≤W, Σs=1/2 and λ is the lower W-median of As. With Δ=Q(s)−β and Λ=(1−t)/t, Good gives, simultaneously for every f in the entire real unit cube,

    E[λ/2 − 2β − max(λ − Σ sᵢ fᵢ,0) + ΛΔ] ≤ 5t + Q(Wf)/t³.

Here Wf means pointwise multiplication. The law also satisfies EΔ≤10t². The errors eᵢ=E(λ−(As)ᵢ)₊−Eλ/2+2β+5t are nonnegative and Σ Wᵢeᵢ<10t. No minimum atom or order enters the constants.

### Proof map

1. Median.lean and Repair.lean define Low by the first crossing of half mass. Finiteness gives a crossing at a degree, including ties. The opposite closed tail has mass at least one half. For excess h≥0 trim occupied mass above or at the old median. For h≤0 fill available mass below or at that median. At zero the selected correction has zero mass. Pointwise monotonicity of the degree field moves the lower median in the favorable direction in each case. This avoids needing the full quantile Lipschitz estimate. The exported bound is Q(u)≥Q(s)+λh−3h²/2, with the cross-test error at most |h|.
2. Edit.lean deletes every edge within any specified subset, adds mutually independent slots with exactly the requested neighborhoods, proves triangle-freeness, and computes the old and cross energies. Charging each removed edge to at least one subset bounds the loss by the sum of the individual conflict costs, allowing overlaps and repetitions. Tuple.lean uses Slots.attained and the definition of Slots.B on the edited graph. It keeps the new selected amounts in scaled units between zero and td, with d the uniform mass and Σd=1. This avoids dividing by the selected fraction. The empirical bracket plus ΛΔ minus Λ times the **sum** of conflicts is at most 2t/(1−t). The theorem takes β≤1/8 explicitly, discharged in pressure using eighth and an attained feasible half.
3. Sample.lean proves the one-sided sampling result by a finite recursive expectation of a maximum. A pair of draws and the Lipschitz inequality for the positive part give oneStep. The state-independent centered penalty cancels under the swap. Signed linear shifts are bounded with a quadratic potential, using (λ−1/4)²≤1/16, Σs=1/2, s≤W, and centered indicator squares ≤1/4. The total expected bound is at most 9/(16t)+5kt/4≤2kt for kt²≥1. Realization gives a single tuple controlling all states on the fixed finite list. This proves the error needed here without assuming a general empirical-process theorem.
4. Law.lean fixes a corrected state for every possible tuple **before** sampling. The selected tuple may depend on the opposing distribution. The old finite minimax lemma then produces one law against every subset. The estimate is 14t/3 plus Q(W1ᵢ)/t³ for each indicator. Here k=⌈1/t²⌉ gives kΛ≤t⁻³.
5. Coins.lean verifies the product Bernoulli law, its first and distinct-coordinate second moments, the variance bound and the exact expectation of Q. The missing diagonal is essential. Profile.lean bounds the hinge error by t/3 using variance ≤t²/9. Copies.lean uses m=⌈9/t²⌉ mutually nonadjacent copies per label. Aggregation preserves degree, cost, quota and the median condition. The indicator theorem only needs the numerical β upper bound and proximity to the global supremum, so no separate theorem identifying the copied optimum is needed. The projected law precedes the universal profile quantifier.
6. Loss.lean constructs a linear minimizing fill at the median. Testing a segment of length 4t toward this fill and bounding Q(v−s)≤1/4 gives 4tG≤Δ+4t². Averaging the neighborhood profiles in Means.lean gives (Λ+2)EΔ≤5t+EG. Combining them even yields EΔ≤8t² internally. The exported statement retains 10t². In supplement/Fields.lean, identities proves 0≤G, G²≤2Δ and Σ Wᵢ|λ−Dᵢ|=sᵀAW−4Q(s)+2G. expectedGap proves (EG)²≤20t². signed and supplement give the arbitrary-support net-gain bound, with d≥0 and Δ≤d² as the polynomial version of the square-root supplement d/2.
7. Attach.lean instantiates Slots.sequence at tolerance t/2 under nonempty supremum domain and Slots.B>1/50. It obtains Base, the upper selector, insertion value ≤t, an attained **true** minimizing corner at β, B−β≤t², and the separate pressure law on the same host. The antecedent is explicit. It is unnecessary for pressure itself.

### Bounded-flow cut

Cuts.lean, cutBound, allows any independent Z disjoint from N(i), any X (automatically intersected with N(i)), and state-dependent 0≤z≤s with total at most pᵢ. Thus it applies to every Z⊆Y in the question. It gives

    E z(Z) ≤ E s(X∩N(i)) + eᵢ + E_G(W|Z, W|(N(i)∖X))/t³.

E_G is the directed edge rectangle. Both internal costs vanish by independence and triangle-freeness. The proof tests the union, keeps the hinge inequality state by state, then sums. This is the capacitated cut requested. The standard network consequence is a flow of at least total expected demand minus eᵢ, with edge caps WⱼWₖ/t³. That final network extraction is a paper consequence here. No new Lean flow witness is exported. Different demands can give different flows. Expected marginals alone cannot identify a single legal origin or its price charges.

## Exact controls and supplementary paper checks

All ten supplied runs reproduce replay.log byte for byte. See logs/pressure.log. The new joint.py independently enumerates the corners on three controls and checks all edge joint moments of the uniform law on minima. Its output and the actual ten Clebsch decompositions are in logs/joint.log and joint.json. These finite computations are separate from Lean.

**Clebsch.** The supplied enumeration verifies saturation, α=5/16, minimum expansion ratio 11/5, all 65536 Hall tests with minimum nontrivial slack 3/128, 393 independent sets, 12870 half corners and ten minima of cost 1/64. The upper insertion game has value zero. For the continuum check, log 5>3/2 implies F(x)≤41x²/100≤5x²/12. With u=min(m,n)/max(m,n) and C≤u max(m,n)², the two aggregate lower bounds divided by m+n are at most √C/8 and 5√C/24 respectively. Both follow by increasing the factors u^(3/2)/(1+u)^j up to u=1 for j=1,2. Since C≤1/8, both are below 3/40. The constant schedule therefore passes these relaxed tests and misses 61/800 by 1/800.

At **each** minimum the independent enumeration found two legal columns partitioning both shores, each of raw gain 12. A column costs 3/80 under the constant schedule, below 12/256. Together they force 3/32. The obstruction is to replacing actual column tests by the two aggregate estimates. It does not falsify the required schedule claim.

**Second moment, paper audit only.** For a nonempty symmetric mask, positive W and directed edge probability, the normalization H=K/D₂ lies on the boundary ∫H²=∫H. A nonzero interior point scales up to the boundary, and normalizing its integral recovers an edge probability. This gives a compact convex optimization over nonnegative symmetric H supported on the mask. For fixed H the minimum occurs at an exact-quota corner by two-coordinate concavity. Finite-dimensional minimax against the simplex on **all** these corners is therefore applicable. Completing the square centers the ball at A/2 with radius √ρ/2 in the weighted edge norm. For joint matrix C the maximizing direction AC is nonnegative and symmetric. When AC vanishes the objective is zero directly. This gives the expression (∫AC+√(ρ∫AC²))/2 minimized over the corner law. It is a directed cost. There is no change of quota.

For the three controls, constant edge joint moments give equality with the binary-mask lower bound 2β. The exact values are 1/25 on C₅ and Petersen, 1/32 on Clebsch. No uniform power-two upper bound is established. The supplementary stationary equations, sharpness constructions and the subsequent finite-list exclusion were outside the formal proof.

## Reproduction

Run from the unpacked pressure directory with Bash, Python 3.12 assertions enabled, unzip, standard GNU tools, curl, Git, and Lean 4.35.0-rc2 including Lake on PATH.

    sha256sum --quiet -c SHA256SUMS
    bash all.sh

The two constituent entry points were tested in order. verify.sh makes a clean temporary stage, extracts the intact nested archives, verifies the manifests, reruns the pressure and exchange controls, compares earlier audit lists, and builds 49 proof files. finish.sh takes that printed stage, compiles the four supplementary declarations in Fields, reruns the expanded transitive audit and checks joint.json. The earlier 393-declaration archive's own complete verify.sh was also run separately, including its older replay suites, as recorded in logs/prior.log.

The tested path used LEAN_NUM_THREADS=7 and ASTRA_SOURCES set to the absolute unpacked Mathlib source tree with dependencies under .lake/packages. The inherited provenance script checks the nine Git tree IDs against pinned commit metadata with its documented build-file exclusions. Mathlib commit 065356127b1dc0016f66b7283ce0ce2c4055aa55 and Lean commit 11acb17ec6b07a8f9e9173e6845197929540936b were used. Package caches and binaries are external. The default Git download branch was not exercised.

The full audit comprises 456 named public declarations across 50 proof files, including definitions and 63 additions. Only propext, Classical.choice and Quot.sound occurred. See logs/entry.log, logs/finish.log, logs/provenance.log, logs/final-build.log and logs/final-axioms.log. The source scan rejects placeholders and native decision shortcuts. This was private scratch work. No public repository or release was changed.
