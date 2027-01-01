# What stays after a rare reader wins a majority?

Start at the first time at least 55% of the population carry type 53. The other 45% may be **any mixture**. For the next billion generations, with probability above 0.999999, both statements hold.

* More than 8% of the population carry the rule throughout.
* Every stretch of 50,000,001 consecutive observations includes a share of at least 55%.

This allows temporary loss of the majority. The [stronger continuous majority bound](ECHO_SHELTER.md) requires more information about the competitors. The percentages and durations are sufficient bounds for a model of 40 billion individuals, with one attempted edit per 100,000 offspring on average.

## From a founder to a persistent lineage

Use the [three-use model and first crossing bound](ECHO_ESTABLISHMENT.md). The probability of reaching 55% within 500 million generations **and then** satisfying both conditions above exceeds one in 4.1 million from a single carrier and 99% from a 1% seed. Multiply the unrounded crossing bound by the uniform conditional guarantee. No independence across stages is needed.

Both results hold under ordinary mutation and when further edits into 53 are rejected. In the second case every surviving carrier descends by faithful copies from the founding carriers. With one founder and rejected re-entry, the neutral probability of the whole event is at most one in 22 billion, since it requires crossing once.

## Reproductive comparison

Write y for the carrier share, x for the payer share and U for the population mean of the [new weights](../lean/mathlib/Unification/Signalling/EchoReturnBand.lean) in units of 10⁻⁸. Carriers have weight zero. Every other weight lies in [0.1,1.08]. Put p = E[y′] and u = E[U′] conditional on the current population.

For y ≤ 0.55 use the same row comparison as in the first crossing proof. P is carrier fitness and q = 0.99999. In units of 16 million, qP times parent weight minus fitness times expected offspring weight is at least −64 for carriers, 409 for other payers and 99 for nonpayers, evaluating 21 at x = 0.55. Its extra cost above this point is at most 310(x−0.55) after weighting by its population share. Other payers supply 310(x−y) above the basic 99. Hence the average margin is at least

    99(1−y) − 64y ≥ 20(1−y).

Since U ≤ 1.08(1−y), the margin in fitness units is at least 3 × 10⁻⁷ qP U. Faithful copying gives p ≥ qP y divided by mean fitness. Consequently u/p ≤ (1−3 × 10⁻⁷)U/y when 0 < y ≤ 0.55.

For y ≥ 0.55, the fitness envelope gives p ≥ q × 0.55 × 2499/2500. Thus u/p ≤ 1.08(1−p)/p < 0.89.

## Controlling a finite sample without dividing by zero

Let Y = Ny and k = 144. Sum the products of weights over ordered samples of k distinct individuals and divide by (Y+1)⋯(Y+k). Call this nonnegative quantity V. The number 144 is a proof parameter. No reader samples 144 neighbours.

Conditional on j carriers next generation, the expected numerator is the falling product of k factors starting at N−j times (u/(1−p))ᵏ. Multiply by the binomial probability of j and divide by the rising denominator. The factorial terms shift the binomial coefficient from j to j+k. Summing leaves

    E[V′] = (u/p)ᵏ Pr{Binomial(N,p) ≥ k} ≤ (u/p)ᵏ.

This uses independent offspring draws and p > 0. At p = 1 the numerator vanishes. The denominator is defined even when the sample loses every carrier.

Each draw without replacement removes at most 1.08 from the available total weight. Hence V to the power 1/k is at least (U−1.08k/N)/(y+k/N). In the band 0.08 < y < 0.55 this is at least (1−1.5 × 10⁻⁷)U/y. Thus E[V′] ≤ (1−10⁻⁷)ᵏ V there. For y ≤ 0.08 the root exceeds 1.14, and for y below 0.55 it exceeds 0.08.

## Excursions

From any observation at or above 55%, the next expected V is at most 0.89ᵏ. Stop at the first subsequent exit from the band or the horizon. The chance of exiting downwards before returning is at most (0.89/1.14)ᵏ by the nonincreasing stopped expectation. For a long absence, discard paths once they exit. Over 50 million further steps the root of the remaining expectation drops by a factor of at least 32, since ten million steps more than halve it. Staying inside for 50,000,001 observations therefore has probability at most (0.89/(32 × 0.08))ᵏ. Sum both bounds over at most a billion starting observations. The result is below 3.30 × 10⁻⁷.

Run `python3 -B checks/verify_echo_return_band.py` from the root and `lake build Unification.Signalling.EchoReturnBand` in `lean/mathlib`. Lean checks the reproductive rows, margins, tail comparisons and the factorial shift given the adjacent coefficient identity. Python checks both mutation conventions, the sampling corrections and the combined probabilities by rational arithmetic. The conditional sampling and stopping arguments remain on paper.

**Thesis.** A rule can persist through turnover in the individuals who carry it and through periods when most individuals use other rules. The [oscillator transfer model](../checks/shared-clocks/CLOCK_RAY_IMPRINT.md) separately asks how a collective relation can reach multiple recipients. This population model assumes inheritance. A physical link between the two mechanisms remains open.
