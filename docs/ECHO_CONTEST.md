# Can local competition erase a collective memory?

A fair contest for adjacent resource sites can generate the rare total resets in [Order of shared noise](ECHO_ORDER.md). Two contests have the same expected number of exchanges and the same joint one-step response of any pair of readers given the old panel. They give very different guarantees on how long a cue remains readable.

## One boundary moves

Take N = 169m+1 sites in a line for a positive integer m. A competing activity occupies a prefix of length R. The other sites support renewal. Each encounter at the boundary gives the disputed neighbour to the winning side, increasing or decreasing R by one with equal probabilities. Start each round afresh at R = r+B, where r = 39m and B is one with probability p = 3/13 and zero otherwise. The parameters are chosen to match the earlier noise law.

After the contest assign readers uniformly at random to sites. Readers on competing sites redraw independently and uniformly. The rest use the three-source [phase vote](ECHO_RETENTION.md). Site assignment, contest coins, votes and redraw labels use independent randomness. Only the boundary contest is local. The model supplies the initial allocation, random assignment, global sampling and synchronised updates.

* **Fixed duration.** Allow both sides to contest all sites for H = 30m encounters. Neither endpoint is reachable in H steps.
* **Protected allocation.** The competitor keeps its first r sites. Contest the remaining L = N−r sites until either side owns that entire region. At B = 0 the contest has already ended.

There is no coin that orders a population reset. If the competitor wins every available site, every reader independently loses its old information.

## Cost and takeover

At i = R−r in the protected contest the probability of takeover is i/L. Mean remaining duration is i(L−i). The expected duration multiplied by the indicator of takeover is i(L²−i²)/(3L). Each formula solves the first-step equation with the given endpoint values. The respective increments over the average of neighbouring values are 0, 1 and i/L. Absorption has finite mean since any L successive losses suffice. Differences between solutions have constant slope and vanish at both ends.

Averaging over B gives

    takeover probability = p/L = 3/(10N+3)
    mean duration = p(L−1) = H
    mean duration given takeover = (L²−1)/3.

A successful takeover occupies quadratically many encounters on average. The time comparison below counts completed rounds, so it gives no equal elapsed-time guarantee.

## Why pair observations miss the difference

The protected contest ends at r or N with exactly the weights in [EchoOrder](ECHO_ORDER.md). For the fixed duration, a fair step preserves the mean of R and increases the mean of R(R−1) by one. Hence

    E[R] = r+p = Np
    E[R(R−1)] = r(r−1)+2rp+H = N(N−1)p².

Uniform assignment gives the independent redraw law for any pair under either contest. Full takeover is impossible in the fixed duration contest.

## A deadline on the same protected contest

As a third control, keep the same protected sites and stop at absorption or H encounters, whichever comes first. This still preserves the mean of R, costs less on average and prevents takeover. Pair statistics now change. At N = 2,029 the mean falls from 360 to about 6.76 exchanges. This isolates what an upper limit on contest duration can do.

For either bounded contest, track any phase fraction X after one round conditional on the old panel. Given final R, the conditional mean is

    v + (1/5−v)R/N,

where v is the probability of this phase under a vote. The N outputs conditional on the site assignment are independent and the mean depends only on R. The centred log moment generating function of X about this conditional mean is at most λ²/(8N) by the [bounded Bernoulli argument](ECHO_RETENTION.md).

The initial B contributes at most λ²/(8N²) to the log moment bound for the random conditional mean. Each fair boundary increment contributes at most λ²/(2N²), using |1/5−v| ≤ 1 and log cosh(u) ≤ u²/2 by twice differentiating. Stopped increments are zero. Iterated conditioning adds these bounds. Since N+1+4H ≤ 2N, the total is at most λ²/(4N). Both contests retain the original conditional mean and inward margin 1/520. Exponential Markov and the five first-exit bounds give

    P(exit by T) ≤ 5T exp(−N/270400).

Start unanimously on a uniformly drawn one of five cues. At N = 7,436,001 and T = 250 million completed rounds the bounded contests allow decoding above 99.8% from the largest count. For the uncapped protected contest, avoiding takeover has probability at most exp(−pT/L) below 0.00005. After takeover no initial cue information survives. Even the entire final panel permits accuracy at most 20.004%. These bounds use algebra and probability, with no simulation of millions of readers.

## Scope and checks

The result identifies an effect of resource rights and encounter duration at fixed mean competition cost. Reassigning sites, starting each contest and maintaining votes have no energetic price in this model. The derivation does not explain how the protected allocation develops.

[Lean](../lean/mathlib/Unification/Signalling/EchoContest.lean) verifies the recurrence identities, slope lemma, factorial-moment increment, cost matching and the imported pair identity. Run `lake build Unification.Signalling.EchoContest` in lean/mathlib. Probability bounds and interpretation are on paper. The [exact check](../checks/verify_echo_contest.py) solves the finite difference equations, enumerates the stopped walk and checks both pair laws for m from 1 through 12. The large example evaluates exponentials numerically. Run `python3 -B checks/verify_echo_contest.py` at repository root.
