# Many starts can produce one shared measure of change

[Lean](ClockMerger.lean) · [Finite checks](clock_merger.cpp) · Results · [Rare alignments](CLOCK_SEED.md) · [Ancestry](CLOCK_ORIGIN.md)

[Expansion and clock agreement](CLOCK_OVERLAP.md) replaces the line by three expanding spatial dimensions and ongoing emissions. The boundary for late agreement depends on both the geometry and the source law.

One site can receive a signal from an extremely rare alignment long before its own oscillators align. Even if different regions receive different signals first, their measures of subsequent change can converge. **The accumulated readings can keep growing, the collective direction can keep changing, and the difference between two readings can settle to a constant.** No site controls a positive fraction of the late inputs.

This is an analytical result for a reversible lattice model with a prepared boundary. It assumes an order of propagation, initially empty channels, independent signs and a particular way to count change. It gives no absolute first event in an eternal history, preferred cosmological arrow or derivation of physical space. The dimension in the result counts independent components of an internal signal. The model uses a line throughout.

## 1. A rare start and its first arrival

Take an infinite set S of possible sources on the integer line. For each x in S let Tₓ be the first local alignment after the preparation cut. Take integer 0 ≤ Tₓ < P. This can be the first joint return of several coprime rotors, with P the product of their periods. Choosing the offsets independently and uniformly makes Tₓ uniform. A finite return condition matters. An infinite list of simultaneous requirements can have no return at all, as in [Clock Seed](CLOCK_SEED.md).

For this paragraph take S = ℤ and independent uniform delays. A signal traverses one edge per propagation step. Let W be the depth of the first arrival at site 0. For 0 ≤ n < P,

    Pr(W > n) = (1 − (n+1)/P) ∏_{j=1}^n (1 − j/P)².

The site at distance zero has n+1 chances among its P offsets. Each distance from 1 through n gives two sites. For n = floor(s √P) and fixed s ≥ 0, the logarithm is

    −(n+1)²/P + O((n+1)³/P²)  →  −s².

Thus the median first arrival grows like √(P log 2). The median wait at one isolated source grows like P/2. This law uses independent initial offsets and deterministic recurrence. New random trials at every step would be a different model.

There is no unique first founder on this infinite line. Infinitely many sites trigger at the cut almost surely. More generally, a stationary random set of events indexed by all integers cannot have a finite earliest member with positive probability. The probabilities of each integer being first would be equal and have sum at most one. A local onset relative to a prepared region has a different meaning.

## 2. Local reversible addition

Give each source a mark Xₓ with d independent equiprobable ±1 entries, independently across sources and independently of all delays. At a receiver y set

    Aₙ(y) = {x ∈ S : Tₓ + |x−y| ≤ n},     Nₙ(y) = |Aₙ(y)|,
    Vₙ(y) = Σ_{x ∈ Aₙ(y)} Xₓ,             Uₙ(y) = Vₙ(y)/|Vₙ(y)|.

Use U = 0 when V = 0 and before the first arrival. Count the accumulated squared distance between successive directions,

    Hₙ(y) = Σ_{k=0}^n |Uₖ(y) − Uₖ₋₁(y)|².

This counts angular change in chord units. There is no increment on an empty step. A null signal has no physically assigned direction and the convention at zero is explicit.

A reversible realisation has two travelling integer vectors, one integrated vector and retained local input. First shift the two lanes one step in opposite directions. With incoming values l,r and previous integrated value v, emit x = Xᵧ at the trigger, zero otherwise. Apply

    (l,r,v) ↦ (l+x, r+x, v+l+r+x).

Subtract x from the outgoing lanes and subtract their incoming sum plus x from the updated v to invert, then undo the shifts. The integrated vector counts each source once, including a local source. Equal-depth arrivals add commutatively. Opposite signs can cancel in V while the underlying update remains bijective. H can either be calculated on the history or updated by an additional reversible shear, since the inverse recovers both directions.

One implementation of the one-shot trigger translates an integer counter starting at −Tᵧ and emits on zero. That counter explicitly orders crossings and prevents a second emission. A cyclic rotor on its own would repeat. The construction supplies unbounded counters and comparison of depths. It does not create a chronology from an unordered set or establish a thermodynamic cost for maintaining it.

## 3. Agreement theorem

For **any infinite S** and **any bounded delay assignment independent of the marks**, if d ≥ 3 then almost surely, simultaneously for every fixed pair of receivers y,z,

    |Uₙ(y) − Uₙ(z)| → 0,
    Hₙ(y)/log Nₙ(y) → (d−1)/(d−2),
    Hₙ(y) − Hₙ(z) → a finite random constant.

In particular, for any ε > 0, every sufficiently late interval gives elapsed readings within ε at those two receivers, however long the interval. The same statement holds on any fixed finite patch. The bound is not uniform across the infinite line. The common direction never settles permanently. In arrival order every component of V is a recurrent one-dimensional walk, and sampling in bounded batches still captures arbitrarily large excursions of both signs. A limiting unit vector would have a nonzero component of fixed eventual sign.

For d = 3 a fully populated line has Hₙ ∼ 2 log n. With sources only at 0 and ±k² for k ≥ 1, Nₙ ∼ 2√n and Hₙ ∼ log n. The density of random source bits in that second preparation vanishes. The total supply is still infinite. That arrangement singles out an origin. To retain statistical homogeneity with arbitrarily low positive density one can randomly shift a lattice of spacing K. The leading coefficient against log n then stays at 2 for every fixed K, with a larger onset scale.

### Escape of the cumulative signal

Condition on the delays. At a fixed receiver order the incoming marks by arrival, breaking simultaneous ties deterministically. The partial sums Sₘ in this order form a walk with independent coordinate walks. At most 2P marks arrive at once, and Nₙ → ∞. For d ≥ 3,

    |Sₘ| = m^(1/2+o(1))    almost surely.

Here are details for the lower exponent, which is stronger than transience alone. On a dyadic block [M,2M] put r = M^(1/2−ε), with 0 < ε < 1/2. The central binomial bound in each coordinate gives expected occupation of the ball of radius 2r on [M,3M] at most C M (r/√M)^d. If a point of radius at most r is hit in the first block, then for each of the next floor(r²/(2d)) steps the conditional probability of being in the larger ball is at least 1/2. This follows from the fresh increments' mean square displacement. The hit probability is therefore at most C′ (r/√M)^(d−2), summable over dyadic M. For the upper exponent apply the L² maximal inequality to the coordinate walks on [0,2M] at threshold M^(1/2+ε). Borel–Cantelli for a countable sequence of ε gives the claim. No independence between receivers is needed.

At depth n the source sets of two fixed receivers differ only in strips of bounded width near the two ends of the cones. Thus |Vₙ(y)−Vₙ(z)| and |Nₙ(y)−Nₙ(z)| are bounded uniformly in n. Normalisation changes the first bound by at most a factor 2/|Vₙ(y)| once both vectors are nonzero. This proves direction agreement.

### Counting change

Use the filtration of the incoming marks at one receiver, separately for each receiver. At that receiver write R = |Vₙ|, J = Nₙ₊₁−Nₙ and wₙ = 1/max(1,R)². Write Bₙ = Σ_{k<n} Jₖ wₖ. The new increment Z has conditional mean zero, covariance J times the identity, and length bounded by 2P√d. Use log max(1,R) to avoid a singularity on the finite initial segment. For large R, putting u = Vₙ/R,

    Δ log R = u·Z/R + (|Z|² − 2(u·Z)²)/(2R²) + O(J/R³),
    ΔH      = (|Z|² − (u·Z)²)/R² + O(J/R³).

These expansions follow from log(1+v)/2 and 2 − 2(1+u·Z/R)/√(1+v) with v = 2u·Z/R + |Z|²/R². Constants may depend on d,P. For every a > 2 the series Σ J/R^a over late arrivals converges, by the escape estimate and bounded batches. Only steps with J positive matter.

The angular conditional mean is (d−1)Jwₙ plus summable errors. Its conditional variance is O(J/R⁴), so the centred sum converges almost surely. For clarity, a martingale with finite total conditional variance almost surely converges by stopping before its accumulated conditional variance exceeds an integer bound, applying L² convergence and taking the union over bounds. This gives

    Hₙ − (d−1)Bₙ → a finite limit.

The logarithmic conditional mean is (d−2)Jwₙ/2 plus summable errors. Its centred sum Mₙ has conditional variance increments at most C Jwₙ, including small R by enlarging C. Consequently Bₙ must diverge, since otherwise log R would converge. The sum of centred increments divided individually by 1+Bₖ₊₁ converges by the same martingale argument, since Σ ΔB/(1+Bₖ₊₁)² ≤ 1 and the weights are predictable with delays fixed. Summation by parts gives Mₙ/(1+Bₙ) → 0. Since log R ∼ (log Nₙ)/2, this proves the claimed coefficient.

### Why even the offsets settle

The preceding ratio alone would allow an unbounded discrepancy between two readings. Write bₙ = Nₙ(y)−Nₙ(z). Split the difference of the B sums into

    Σ Jₖ(y) [wₖ(y)−wₖ(z)] + Σ (bₖ₊₁−bₖ) wₖ(z).

The first series converges absolutely because the radii differ by a bounded amount and the weight difference is O(1/R³). The second converges by summation by parts. Indeed b is bounded, w tends to zero and its successive absolute differences are summable by the same cubic estimate at arrivals. Combining with convergence of the two angular remainders gives convergence of the offset. Subtracting offsets at any two late endpoints proves uniform agreement on elapsed readings.

## 4. Failure at lower rank and under an imposed bias

For d = 1,2 with S = ℤ and independent uniform delays, receivers 0 and 1 have exactly opposite unit directions **infinitely often** almost surely. The core sum over [1−m,m] is zero with probability

    (binom(2m,m)/4^m)^d ∼ (πm)^(−d/2).

These probabilities have divergent sum. The core grows by independent pairs, so the usual return argument applies. If return probability were less than one the expected number of returns would be finite by the strong Markov property. Thus returns recur indefinitely. This is the product-walk version of [Pólya recurrence](https://www.tamuz.caltech.edu/teaching/ma140b/lectures.pdf#page=24).

At a returning m look at depth m+P−1. Require that all 2P sites in [−m−P+1, m+P] outside the core have delay P−1. Then only −m contributes beyond the core to site 0 and only m+1 to site 1. Require opposite marks there. Even for P = 1, each receiver sees an odd number of signs. The shared core is the even sum that returns to zero. The two readings are nonzero and opposite. The conditional probability is P^(−2P) 2^(−d). After revealing this strip, wait for a fresh return with core containing the whole strip. Future marks remain independent, so infinitely many trials succeed. A snapshot can still show excellent agreement, even in those low dimensions.

A second control is to give the independent bounded marks a common nonzero mean. Then the strong law gives linear growth of radius in the arrival count. The squared turns are summable, since each batch is bounded. Alignment persists while this particular clock has only finite total advance. Perfectly identical contributions freeze it after the first step. The continuing unbiased variation is doing essential work.

## 5. Scope and checks

The origin is local to a preparation. The walk uses infinitely many distinct inputs. The proposed record counts squared turns, so the coefficient depends on its calibration. A physical law selecting this accumulator, a clock free of a supplied propagation order and gravitational backreaction are open. Nothing in the argument identifies d with spatial dimensions or singles out three over every larger d.

[ClockMerger.lean](ClockMerger.lean) checks both inverses of the local addition rule, cone and waiting-exponent arithmetic, the two exact cones including P = 1, the opposite-endpoint and normalisation estimates, drift algebra, the coefficient, finite and limiting summation by parts and the late-interval implication. The random-walk, Taylor and martingale arguments are analytical. No claim of a fully formalised stochastic theorem is made.

[The C++ checks](clock_merger.cpp) compare the local rule with direct cones on 284,400 site updates, reverse all 150 runs, enumerate 14 small waiting laws and verify 10,380 paired cone memberships. The last columns of the output give the mean maximum deviation from the starting offset in the final doubling block, the fraction of paths with opposition in that block and the mean slope across the last factor of 16 in depth. There are 48 seeded samples per fully occupied case and 1,024 for squares. Finite samples cannot certify recurrence, convergence or the limiting coefficient.
