# Can every pair agree about the noise and still miss a memory failure?

Two populations start with the same cue. Given any current panel, every pair of readers has exactly the same joint distribution of next responses in the two systems. Yet after 100 million updates one system allows recovery of a uniformly chosen five-way cue with probability above 99.7%. In the other, even an observer of the entire final panel can score at most 20.016%.

These bounds use 3,510,001 readers and the [finite retention model](ECHO_RETENTION.md). Each initial panel is unanimous. The decoder sees only the final panel. The example compares conditional one-step laws. Longitudinal observations can distinguish the systems.

## Where the histories separate

Keep independent sampling of three old readers with replacement, the same vote, and independent uniform replacement labels. Alter only which members redraw. In the first system each redraw flag is independently set with probability p = 3/13. In the second, take N = 13m + 1 and independently repeat this lottery each round.

* With probability q = 3/(10N+3), redraw everyone.
* Otherwise choose exactly r = 3m readers uniformly without replacement to redraw.

For redraw count R the probabilities that one, two or three specified distinct readers all redraw are the corresponding falling factorial moments divided by those of N. They are p, p² and p³ + 300/[2197(N−2)]. Thus the flags of each pair are independent. Conditioning on the old panel transfers the equality of pair laws to actual outputs. Even the conditional variance of each phase count agrees. The triple excess shrinks as N grows.

This lottery maximises the chance of a simultaneous redraw among all pairwise independent flags with these marginals. Every such law has E[(R−r)²] = Np(1−p)+p² = 3(10N+3)/169. The all-redraw event contributes its probability times (N−r)². The lottery spends the entire second moment on that event.

For the independent system, the largest phase count decodes correctly whenever the panel stayed in the protected region. The [retention bound](ECHO_RETENTION.md) gives failure probability at most 5T exp(−N/135200), below 0.003 at the stated N and T. In the lottery, one full redraw makes the future independent of the initial cue. The probability of avoiding this is at most exp(−qT), below 0.0002. Even granting perfect recovery on that branch gives success at most 1/5 + (4/5) exp(−qT).

## How many readers must an independence guarantee cover?

Suppose each round, conditional on all past states, every k distinct flags have the independent law. Keep the independent votes and fresh labels independent of flags. The worst-case guarantee for memory lasting exp(cN) updates for some constant c > 0 requires k proportional to N. This is a statement about what follows uniformly from limited independence. Particular systems can do better than their stated guarantees.

**Sufficiency.** For one phase let X be its new population fraction and Y its fraction in a uniformly sampled subset of k distinct readers. Given the realised panel, the conditional mean of Y is X. Jensen's inequality bounds the exponential moment of X by that of Y for either sign of the exponent. Given the past, kY is binomial. The same one-sided calculation as for [finite retention](ECHO_RETENTION.md) therefore bounds exit by 5T exp(−k/135200). If k ≥ aN with fixed a > 0, any c below a/135200 gives vanishing failure probability.

**Obstruction.** Start from the binomial count law with parameters N,p. For 1 ≤ k and N ≥ 13(k+1), take k+1 consecutive nodes beginning at the mode floor(3(N+1)/13). Add mass

    ε = k! / [(N+1)(4N)^k]

at N. At each node j subtract ε times the Lagrange weight Lⱼ(N) for interpolation on these nodes. For any polynomial of degree at most k the change in expectation is zero, including for the constant one.

The mode has mass at least 1/(N+1). Each subsequent step to node j multiplies the mass by 3(N−j+1)/(10j), at least 1/2 since j ≤ 4N/13. At node offset i, the absolute weight is bounded by N^k/[i!(k−i)!] ≤ (2N)^k/k!. Thus every subtraction fits the available mass. Conditional on the new count, choose a uniform subset. The probability of a specified pattern of a redraws and b survivors is a polynomial in the count of degree at most a+b, by sampling without replacement. All patterns through order k keep their independent probabilities.

Repeat independently each round. The mean wait for total erasure is at most 1/ε. Since k! ≥ (k/e)^k by integrating log, log(1/ε) ≤ log(N+1) + k log(4eN/k). This is o(N) when k = o(N). Any proposed positive exponential lifetime then loses the cue with probability tending to one. The argument applies along any subsequence where k/N tends to zero.

## Evidence and interpretation

The underlying extremal probability problem is established work. See [Peled, Yadin and Yehudayoff](https://arxiv.org/abs/0801.0059). The application here compares acquisition-independent memory guarantees under matched low-order noise. Nothing requires a cell to implement either lottery. Measuring pairwise errors alone leaves the frequency of collective failures unresolved.

[Lean](../lean/mathlib/Unification/Signalling/EchoOrder.lean) checks the pair construction's three scaled factorial moments, the centred square identity and the algebraic cap given the event contribution inequality. Run `lake build Unification.Signalling.EchoOrder` in lean/mathlib. The probability and general k arguments are on paper. The [Python check](../checks/verify_echo_order.py) verifies the pair construction at 101 sizes and all specified pattern counts through order k in 30 interpolation examples for k from 1 to 10 using exact fractions. The final exponential estimates use floating point. Run `python3 -B checks/verify_echo_order.py` from the repository root.
