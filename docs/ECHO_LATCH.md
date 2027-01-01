# Can a single decaying bit supply a useful timing cue?

A receiver sees the current medium and a reset at the first sample of each new block. Its only changing internal state is a bit. Initially set, it survives each six-minute interval with probability q until it clears. It stays clear until reset. The observer can calculate its survival probability at interval i as qⁱ. The receiver only reads the realised bit.

This replaces the [supplied early or late label](ECHO_TIMING.md). It still assumes a reliable switch detector, sampling cadence and fixed calibration for the period. The switch detector, training and stored coefficients are outside the one-bit count.

## Does the interpretation transfer?

We applied this synthetic reader to [Duveau et al. (2024)](https://doi.org/10.7554/eLife.88750), experiments 11 and 47. Use the same complete blocks and counting conventions as the timing comparison, now including the middle window. Weight each within-block position, medium and chamber equally. Compare predictions with a baseline that assigns each medium its source mean. Each entry counts reductions in expected mean squared error across four counting choices and two transfer directions. These are overlapping comparisons on two experiments.

| Period in minutes | Same sign in both media | Reverse sign between media | Source chooses sign pattern too |
|---:|---:|---:|---:|
| 48 | 4/8 | 1/8 | 3/8 |
| 96 | 3/8 | 4/8 | 3/8 |
| 192 | 0/8 | 7/8 | 4/8 |

For each column select q from 1/2, 3/4, 7/8 and 15/16 using the greatest expected error reduction in the source. Fit the weight there too. The final column lets the source choose between the first two readers. At 192 minutes it selected the reversing reader four times. The rule that transfers best need not win locally. The comparisons are exploratory and do not establish a yeast memory mechanism.

## What does a population buy?

Let p = qⁱ, c be the mean p over positions, and Z the fraction still set among B independent copies. The predictor adds w times (c−Z), optionally reversing its sign in OFF. Define V as the variance of p over positions and N as the mean of p(1−p). The feature second moment is D = V + N/B. For one bit D = c(1−c).

Let x and y be the source and target mean products of the signed feature with the measured response. The feature has mean zero within each medium. Its randomness is independent of the measurements conditional on position and medium. The source optimum is w = x/D. The expected target gain is

    2wy − Dw² = G B / (V B + N),    G = x(2y − x).

For fixed q and interpretation, recalibrating w at each size preserves the sign. Pooling can therefore amplify a harmful correction. When G, V and N are positive the gain from one additional copy is

    G N / ((V B + N)(V (B+1) + N)).

This decreases with B. With a constant positive cost per copy, stop when the next increment no longer covers it, allowing zero copies and ties. If pairs share a common conditional covariance averaging r, replace V by V+r and N by N−r. Perfectly shared decay gives no pooling benefit.

For example, take 192 minutes, experiment 11 to 47, cumulative increments, opposite signs and q = 7/8. In squared units of 10⁻³ per minute, gains are 0.177 for one bit, 0.392 for four and 0.609 for 32. An illustrative cost of 0.01 in these units per bit gives an optimum of 11 copies. This cost has no measured conversion to energy.

The [cross-period test](ECHO_PORTABILITY.md) keeps the calibration fixed when both experiment and period change.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoLatch.lean) checks the bit moment, covariance update, training and transfer identities, and marginal gain algebra. The probability model and cost interpretation are stated assumptions. The [checker](../checks/verify_echo_latch.py) uses rational arithmetic and independently sums binomial outcomes at 192 minutes for q = 7/8 and banks of one and four.

```sh
curl -fLo fig2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-data1.zip
curl -fLo fig2s2.zip https://pmc-oa-opendata.s3.amazonaws.com/PMC10990491.1/elife-88750-fig2-figsupp2-data1.zip
python3 -B checks/verify_echo_timing.py fig2.zip fig2s2.zip
python3 -B checks/verify_echo_latch.py fig2.zip fig2s2.zip
cd lean/mathlib
lake build Unification.Signalling.EchoLatch
```
