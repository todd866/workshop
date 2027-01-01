# Can a population choose and keep a clock phase without an initial pulse?

[Lean](ClockRecruitment.lean) · [Finite checks](clock_recruitment.py) · Output · [One receiver](CLOCK_SATURATION.md) · [Earlier recruitment model](CLOCK_SEED.md)

[Timing the relay](CLOCK_TAIL_ECHO.md) derives a carrier for the two windows per round from a second scalar field. Its amplitude fades in expanding dust. A fixed continuous switch using only the instantaneous carrier cannot supply unit pulses indefinitely.

**In this driven, reversible circuit the collective phase starts without a founder signal.** Start with one receiver, a centred field and fresh unbiased pointers. If all current receivers signal readiness, one extra receiver joins the next round. Every receiver applies the same signed feedback rule. With probability one there is a finite, random last error after which the sign of the population mean alternates forever. Each of the two phases has probability one half. Every fixed finite panel of receiver positions still gives the wrong sign infinitely often, almost surely.

Write σⱼ for the sign of the mean. Every single reading has E σⱼ = 0, yet the two-reading law approaches

    E[σⱼ σⱼ₊ₖ] → (−1)ᵏ    uniformly over all lags k ≥ 0.

The gain has a negative sign and the circuit supplies ordered rounds, so the preference for alternation is built in. The emerging property is which phase the records select and the indefinite persistence of that choice. The expected population per round grows logarithmically. Only the common field is passed on as an analogue signal. A separate digital control retains recruitment history. Every active slot receives a fresh pointer each round.

This is an extension of [the noisy chain](CLOCK_SATURATION.md) to adaptive population width. Logarithmic width is familiar in noisy information transmission. For example, [Makur, Mossel and Polyanskiy](https://arxiv.org/abs/1811.03946) study reconstruction of a supplied bit on noisy directed acyclic graphs. Here the initial bit is absent, receiver counts are random and we ask for simultaneous correctness of all sufficiently late mean signs. No priority claim is intended.

## 1. Model and resources

Retain the [prepared Gaussian field](CLOCK_SATURATION.md#4-a-field-preparation-with-uniformly-bounded-differences) in a spatially flat dust universe. The timelike tail of a free massless minimally coupled scalar gives unit earlier-to-later brackets for the ordered windows X₀, B₀, X₁, B₁, ... after normalization. See [Blasco et al., equations 6 and 9](https://arxiv.org/pdf/1501.01650#page=3). Leave the auxiliary initial window G unused. The preparation gives Var X₀ = 3/2. The increments Xⱼ₊₁−Xⱼ have variance 2, with zero symmetrized covariance across different increments and with X₀. These field operators need not commute.

At round j write m = mⱼ ≥ 1 and r = √m. Initially m₀ = 1. Use independent vacuum pointers [Qᵢ,Pᵢ] = i with both variances 1/2. Define

    S(y) = (3y−y³)/2 for |y|≤1, extended by sign(y) outside,
    f(y) = −y − 20 S(y),        a(y) = 1/2 + S(y)²/4.

Each row applies the receipt and broadcast unitaries in order,

    exp(−i Xⱼ Σᵢ Pᵢ/r),         exp(i Bⱼ Σᵢ f(Qᵢ)/r).

The normalization keeps the total squared receipt coupling fixed as the population grows. The two pulses address the same field windows across receivers. These are collective interactions, with local nonlinear responses. We assume the gate phases from time ordering are compensated as in [Clock Renewal](CLOCK_RENEWAL.md). This may require collective controls.

After broadcast each position controls a fresh qubit rotation by α(y) = arcsin √a(y), mapping a blank flag to cos α |0⟩ + sin α |1⟩. All flags equal to one give mⱼ₊₁ = m+1. Otherwise mⱼ₊₁ = m. Retain the flags. Later gates are diagonal controls in their computational basis, using the implied count. A finite circuit can allocate its maximum possible width in advance. This implements the rule unitarily without reading, overwriting or discarding a flag. It requires supplied blank registers, a joint readiness check, a supply of pointers, the width normalization and a prescribed gate order. It addresses a growing number of slots in a common apparatus, with no claim of an expanding spatial front.

## 2. Why the position sampler works

For a fixed width history let Uⱼ be the incoming Xⱼ including the accumulated shift. Reading position i gives Yⱼᵢ = Uⱼ/r + Qⱼᵢ. The incoming field bracket cancels the pointer backaction in every record's bracket with future field windows. Conjugation and cancellation of Uⱼ give

    Uⱼ₊₁ = −20 r Vⱼ + Rⱼ,           Vⱼ = (Σᵢ S(Yⱼᵢ))/m,
    Rⱼ = Xⱼ₊₁−Xⱼ − (Σᵢ Qⱼᵢ + Σᵢ Pⱼᵢ)/r.

In particular the signal fed back by each site depends only on its own position and the width. For j > 0 define Eⱼᵢ = Rⱼ₋₁/√mⱼ + Qⱼᵢ and E₀ᵢ = X₀/√m₀ + Q₀ᵢ. These linear variables commute. For consecutive rows the field term i/(√mⱼ √mⱼ₊₁) cancels the contribution of the earlier Q and the next record's negative momentum term. Other distinct rows have zero bracket by differencing, and the same row shares a single common variable. Thus the records are ordinary functions of jointly Gaussian commuting innovations.

Use lower-case samples q,p with independent N(0,1/2) entries, U₀ sampled from N(0,3/2), and independent Hⱼ from N(0,2) for the field increments. All these samples are independent before computing the records. Substitute Hⱼ for Xⱼ₊₁−Xⱼ in Rⱼ. This gives exactly the symmetrized Gaussian covariance of the commuting variables, hence their joint law. U and R are latent variables of this sampler. No joint measurement of the bare quantum inputs is asserted.

For any specified flag history the rotations multiply the fixed-history position law by the product of the corresponding a(Y) and 1−a(Y) factors. This follows by projection onto that orthogonal flag branch, since the old positions commute with every later gate. Summing branches gives exactly the sequential sampler using fresh conditionally independent flags. In particular the next round has a fresh q,p,H draw before generating its own flags. Conditioning on the new flags first would bias these draws.

## 3. Recruitment pays for the risk of losing a beat

Let θⱼ = Uⱼ/√mⱼ. Say the phase has a margin when |θⱼ| ≥ 4. Use b = sign(θⱼ), choosing + at zero. All the following estimates condition on the sampler history up to the incoming θⱼ and mⱼ. Call a row bad if at least one of these events occurs.

- More than m/4 coordinates have b qᵢ < −3.
- |Rⱼ| > 3√m.
- |Σᵢ qᵢ / m| > 2.

An individual lower tail is at most exp(−9). Union over subsets bounds the first event by 2ᵐ exp(−9m/4) ≤ 4⁻ᵐ. The second uses Var Rⱼ = 3 and costs at most 2 exp(−3m/2). The last costs at most 2 exp(−4m). Together these give probability at most 5·4⁻ᵐ.

At a good row with a margin at least three quarters of the signed clipped votes equal one. Hence b Vⱼ ≥ 1/2. The observed mean has signed value at least 2. Also −b Uⱼ₊₁ ≥ 7√m ≥ 4√mⱼ₊₁ regardless of the recruitment decision. This preserves the opposite margin. On any good row, even without a margin, |θⱼ₊₁| ≤ 23.

Let p be the conditional chance of a new receiver. Then 2⁻ᵐ ≤ p ≤ (3/4)ᵐ. With w = 2⁻ᵐ the expected decrease of 10w is 5pw ≥ 5w². This covers the probability of a bad row without assuming independence of error and recruitment. Summing gives at most 10 E[2^(−mₙ)] expected bad rows from n onwards. In particular the total is finite and almost surely only finitely many rows are bad.

For clarity, write dₙ = E[2^(−mₙ)]. Then dₙ₊₁ ≤ dₙ − dₙ²/2 by the second-moment inequality. Induction gives dₙ ≤ 2/(n+2). The expected number of bad rows from n onwards is therefore at most 20/(n+2). This bound controls loss of an existing margin. It does not bound the time needed to reach a margin.

For the other direction take W = (4/3)ᵐ. Its expected increment pW/3 is at most 1/3. Jensen's inequality now gives

    log₂(1+n/2) ≤ E mₙ ≤ log base 4/3 of (4/3 + n/3).

Thus a logarithmic width emerges from the readiness rule even though the rule never uses the round index. The count grows without limit almost surely since it is nondecreasing and dₙ tends to zero.

## 4. No founder signal is needed

We must still show that a margin occurs arbitrarily late. The preceding estimates alone would allow the process to stay near zero forever.

Let μ(t) = E S(t+q). This is odd and concave on the positive half-line. Indeed S′ is even, nonnegative and decreasing away from zero. Write it as an integral of indicators of symmetric intervals. Convolving each indicator with a centred Gaussian gives an even function decreasing on the positive half-line, by comparing the densities at its endpoints. Thus μ′ decreases there. Also μ(4) ≥ 1 − 2 exp(−9) ≥ 1/2 since q ≥ −3 gives a saturated vote. Concavity gives μ(t) ≥ t/8 on [0,4].

While |U| < 4√m, the conditional mean M of the next U has magnitude at least (5/2)|U|. The conditional variance is at most 500. Indeed the standard deviation of 20 Σ S(Yᵢ)/√m is at most 20 by conditional independence across sites, and that of R is √3. The triangle inequality handles their dependence. Chebyshev's inequality gives

    Pr(|U_next| < 2|U| given the past) ≤ 2000/U²      for U ≠ 0 without a margin.

Starting with |U| ≥ 100, either a margin is already present or the probability of any failed doubling before reaching the margin is at most Σⱼ≥₀ (1/5)4⁻ʲ = 4/15. This follows by bounding the first failed doubling after j successes. Exponential growth overtakes 4√m because each step can add at most one slot.

From any state, condition on the new q,p draws. The additive H has a fresh N(0,2) law. Whatever the conditional offset, the probability of |U_next| ≥ 100 is at least η = Pr(H ≥ 100) > 0, using the tail in the direction of the offset. This is deliberately a very weak bound. It establishes no useful waiting time.

For a block starting at round j, take a first step and then k doublings, where k is the least nonnegative integer with 100·2ᵏ ≥ 4√(j+2+k). This deterministic deadline works since m₀ = 1. The conditional chance of a margin somewhere in that block is at least 11η/15. Successive blocks, chosen with these lengths, miss a margin B times with probability at most (1−11η/15)ᴮ. No independence of blocks is needed. Repeating from every integer start gives arbitrarily late margins almost surely. At least one lies past the final bad row. From there the phase is locked.

This argument uses a countable sequence of opportunities in an already ordered circuit. It has no need for an infinite past. It also works from other finite initial U, with the symmetry claim below requiring a sign-symmetric initial law.

## 5. What is retained in the relationships?

Negate U₀ and all q,p,H draws, keeping the flag uniforms unchanged. Since f is odd and a is even, widths stay identical and all positions change sign. Exact ties have probability zero. Thus every individual mean sign is unbiased. Almost surely (−1)ʲ σⱼ is eventually one constant sign, which by this symmetry is a fair bit. The chance gₙ that the entire tail from n is already correct tends to one. For all k ≥ 0,

    |(−1)ᵏ E[σₙ σₙ₊ₖ] − 1| ≤ 2(1−gₙ).

There is a different conclusion for any fixed finite set of slots. Those slots eventually all exist. Almost surely |θ| ≤ 23 eventually. For any fixed k slots, every one of their q values exceeds 24 with a fixed positive probability per round, and all are below −24 with the same probability. Take the infinite independent tables of fresh q coordinates before selecting widths. Both extreme events occur infinitely often on each parity of rounds almost surely. Intersect this full-probability event with the eventual bound on θ and the phase lock. Whichever polarity the population chose, the mean of that panel gives the wrong sign infinitely often. There are countably many finite panels, so the statement holds for all of them simultaneously.

With m ≤ M fixed in advance as a cap, the fresh H can force U_next above 2√M or below −2√M uniformly in the past. For instance restrict the current q,p coordinates to [−1,1] and take H above 25√M or below −25√M. On the next round put every q in [−1,1]. Each two-round pattern has a positive probability bounded below independently of the past. Starting the disjoint blocks on even rounds produces both mean signs infinitely often at odd rounds. This proves failure of an eventual lock for the bounded-width control.

These are exact-tail statements. They do not imply that a single receiver has no predictive value, that an individual physical pointer persists forever or that a panel's failures would be common during an experiment.

## 6. Energy accounting

The field input per receiver has uniformly bounded mean square. Since |V| ≤ 1 and m′ ≥ m,

    U_next² ≤ 800 m + 2 R²,       E[U_next²/m′] ≤ 806.

In particular E Uⱼ² ≤ 800 E mⱼ + 6 for j ≥ 1. The summed position second moment in a row is E Uⱼ² + E mⱼ/2. For momentum use the incoming broadcast field W = U + (B−X) − Σ Pᵢ/√m. The transformed W commutes with the current positions and earlier flags. To obtain its joint law with the records, adjoin the linear part of W to the fixed-branch calculation in §2. This linear part is √m Eᵢ−Qᵢ + (B−X)−Σ Pᵢ/√m for any current i. Add back the same earlier nonlinear signal shift as in U. The field bracket with a current position cancels the negative momentum bracket, and the earlier brackets vanish by the same difference calculation. Since Var(B−X) = 1 and the new normalized momentum has variance 1/2, E W² ≤ 3(E U²+3/2).

Broadcast changes momentum i by f′(Yᵢ)W/√m, with |f′| ≤ 31. Flag rotation adds a term of norm at most one since |α′| ≤ 1. Future flag-controlled gates commute with the spent pointer's physical momentum. Using the squared triangle inequality before conditioning on the current flags bounds the expected sum of outgoing squared momenta by

    3( E m/2 + 31² E W² + E m ).

The same estimates divided row by row by m give uniformly bounded expected energy per active pointer averaged over each row. The fixed-frequency outgoing pointer energies through N rows sum in expectation to order N log N. The lower order follows from the position noise alone and the width bound. This result counts output pointer energies. It gives no bound on pump work, global field energy, control apparatus cost, memory reset or gravitational backreaction. It is not an optimality theorem for all architectures.

## 7. Verification and limits

[Lean](ClockRecruitment.lean) checks 27 scalar and discrete statements, including cancellation in the row, sign margins, doubling and the finite block estimate, width recurrences, error summation, propagation after the final error, the panel inequality and the uniform correlation limit. The quantum realization, state preparation, probabilistic estimates and passage to almost-sure events are analytic arguments outside Lean.

[Independent checks](clock_recruitment.py) cover all 32 birth histories through five decisions and 2,920 exact pairs of linear record brackets. Dropping the momentum backaction breaks commutation. The script also checks the budget inequalities at 256 endpoints and compares 128 sign-reversed pairs for each of two controls over 512 rounds. Mean final width was 17.617 in the adaptive case. In both controls the last phase change seen was at round one. Finite simulations here cannot resolve the infinite-tail difference.

The result establishes a phase choice within a common field model. The supplied order and negative feedback already distinguish successive rounds. Deriving a chronology or a geometry, realising the preparation dynamically, replacing the common apparatus by local interactions and paying for the controls all remain open.
