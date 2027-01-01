# Does a majority of paying readers survive finite sampling?

Start 100 passive copiers under the [costly contact rules](ECHO_CONTACTS.md). At **every specified generation**, the probability that at least 60 readers are paying, monitoring one unit and resetting on stillness is below 12.3%. Yet this majority occurs and is lost infinitely often with probability one. The deterministic frequency model keeps at least 60% from generation 8,750,003 onwards.

Only the offspring draw changes. Keep the 32 types, fitness based on the expected score against the current payer frequency, and mutation probability 1/100000. Draw 100 offspring independently with replacement from the selected and mutated distribution. Each reader's partner law includes its own type at the population frequency. No actual pairs or contests are sampled. The target comprises types 21 and 22 together.

## What can happen in a finite group?

From any population, after 2,502,500 generations or more the expected target fraction lies between 0.004 and 0.121. The probability of a 60% majority at that time lies between 0.0013 and 0.123. These are bounds, not point estimates. The neutral long-run mean of 0.0625 lies inside the interval, so this comparison alone cannot establish an advantage over neutral inheritance.

Look every 2,502,500 generations. Conditional on the full history, the chance of missing a majority for the next k observations is at most 0.9987ᵏ. For 534 observations this is below one half, giving a conservative median first-passage upper bound of 1,336,335,000 generations. The chance of seeing only majorities for the next k observations is at most 0.123ᵏ. Both tails vanish. Applying this after each starting block gives the repeated gains and losses. A bound at a fixed time and a bound on ever reaching a majority answer different questions.

## Why the finite sample changes the result

For any binary class let p be its present fraction and H the expectation of p(1−p). All fitness ratios are at most 1+ε with ε = 0.000592. Weighting changes p by at most εp(1−p), since the difference is p(1−p) times the gap in class mean fitness divided by population mean fitness. If mutation changes membership with probability at most u, the next diversity satisfies

    H′ ≤ 0.99 [(1+ε) H + u].

The factor 0.99 comes from the 99 other draws out of 100. The map p ↦ p(1−p) has slope bounded in magnitude by one. The recursion has fixed point below 105.2u and multiplier below 0.991. Thus H ≤ 105.25u after 2,500 generations for u ≥ 1/500000, or immediately from a single starting type.

## Fifteen parity tests

A mask chooses some of the five bits. Its sign is +1 for even parity and −1 otherwise. Take the 15 nonempty masks giving types 21 and 22 the same sign. For each, orient the target sign positively. One plus the sum of those signs equals 16 on the target and zero elsewhere. This follows by cancellation and is checked on all 32 types.

For a mask of size k the sign reverses with probability u = k/500000. Its expected value b therefore follows

    b′ = (1−2u)(b + selection shift),    |selection shift| ≤ 2εH.

Once diversity is bounded, each absolute bias after another t generations is at most 105.25ε + (1−2u)ᵗ. At t = 2,500,000 this is below 0.0624. Summing all 15 bounds gives the expected target interval above.

From the original passive start compare each sign with its neutral trajectory. The initial difference is zero, so the discrepancy is at most 105.25ε at every step. Neutral signs summed by mask size have coefficients −1, −2, 2, 1, −1 multiplying (1−2k/500000)ᵗ for k from one to five. Their sum is nonpositive by pairing the positive terms with earlier negative terms. Thus the expected target fraction never exceeds (1+15 × 105.25ε)/16.

Finally let Y be the target fraction and I indicate Y ≥ 0.6. Pointwise,

    −(5/2)Y(1−Y) ≤ I−Y ≤ (5/3)Y(1−Y).

Use the same diversity estimate for target membership with u = 1/100000. This gives the majority bounds, including the upper bound at every time from the passive start.

[Lean](../lean/mathlib/Unification/Signalling/EchoSampling.lean) checks the weighting, sampling and mutation identities, diversity and bias steps, neutral sign comparison and final inequalities. The [exact checker](../checks/verify_echo_sampling.py) verifies the masks, fitness range, decay estimates, threshold conversion and representative binomial sums. The expectation argument and repeated-block proof are on this page.

Run `python3 -B checks/verify_echo_sampling.py` at the root and `lake build Unification.Signalling.EchoSampling` in `lean/mathlib`.

The [large population bound](ECHO_QUORUM.md) gives a finite window of reliable assembly and retention.

**Thesis.** A population can repeatedly assemble a receiver without reliably preserving it. At small population size, sampling can remove the variation on which selection acts. The model leaves open how much population size, exchange across groups or biased inheritance is needed for dependable retention.
