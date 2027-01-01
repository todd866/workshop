# How often does a longer encounter change which reader spreads?

Three times in the [shared reader game](SHARED_READER.md). Keep the environment, candidate matching and replacement process fixed. Change only how many independent transfers a reader observes before reporting whether its chosen pattern occurred at least once. Its memory still holds one bit.

| Transfers per encounter | Mean contrast of new variants | Highest expected score among available rules |
| ---: | --- | --- |
| 1 | Zero | All tied |
| 2–31 | Negative | Four tied rules, each specifying a different single success |
| 32–6,943 | Positive | All four slots fail |
| 6,944–1,586,333 | Negative | Four tied rules, each specifying a different single success |
| 1,586,334 and above | Positive | All four slots fail |

A single-success rule requires a particular slot to succeed and the other three to fail in the same transfer. No reader here pools the four possible positions. These are rankings after fresh variants first appear, starting from blank populations. They do not give a takeover time or a lower bound on the eventual winning frequency throughout each range.

## Why the ranking follows the sign

For each of the 16 delivery words w let p and q be its original and adjusted probabilities. Its singleton reader has contrast D = (1−p)ⁿ − (1−q)ⁿ at duration n. Each new reader selects a word uniformly. A focal reader earns 1/2 + Dt/4 where t is the partner population's mean contrast. The blank rule has D = 0.

The first replacement sets both means to a positive multiple of the new variants' mean. The [copying identity](SHARED_READER.md#why-a-signal-grows) says a positive partner mean moves the focal mean up or leaves it unchanged. A negative one moves it down or leaves it unchanged. Replacement mixes the result with the same signed mean. Both populations therefore keep that sign at every later round at fixed duration. For one transfer the mean stays exactly zero.

## Why there are no further changes

Each word with j failed slots gives an interval between 1−p and 1−q, with sign (−1)ʲ. All intervals have the same length. The five groups are ordered by j with separating cuts 0.5, 0.999, 0.99999 and 0.9999995. Within the negative groups the four three-failure intervals coincide. For n greater than one the integral of xⁿ⁻¹ increases strictly as an interval of fixed length moves right. Thus the all-failed word has the largest positive contrast and each three-failure word has the most negative contrast.

Let f(i) be the sum of the signed integrals of xⁱ over these intervals. By integration, f(n−1) is the sum of the contrasts divided by n. The difference f(i+1)−c f(i) inserts the factor x−c in each integral. Apply this operation once per cut. The resulting product of four factors has the sign of the interval group everywhere on it. The fourth difference is therefore positive at every index.

For positive c, going from a nonnegative value to a nonpositive one with strict decrease between the endpoints requires a negative difference somewhere between them. The upward version holds as well. Six ordered samples alternating from nonnegative to nonpositive with strict adjacent comparisons would force five alternating differences, then four, then three, then two, the last of which is negative. This contradicts the fourth difference bound.

The [integer replay](../checks/verify_reader_duration.py) checks the cut positions and seven endpoint signs by directed rounding. The first value is zero by normalisation. [Lean](../lean/mathlib/Unification/Signalling/ReaderDuration.lean) proves the difference argument and excludes a wrong sign or a tie at every remaining integer duration given those endpoints and the fourth difference bound. The integral representation and its application to the game are on paper.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderDuration)
    python3 -B checks/verify_reader_duration.py

The model predicts a change of preferred pattern when the observation window changes, even when the input statistics stay fixed. A biological comparison would need to distinguish changing the length of that window from changing the number of bits stored or the rate of arrival. Very long encounters make all nonempty reports almost certain, so a strict ranking can coexist with negligible selection.
