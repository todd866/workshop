# Can a single observation improve both discovery and abundance?

A population admits six newcomers when no one carries both traits and two when at least one does. Until the first combined birth this exactly reproduces the fastest [fixed schedule](ECHO_ARRIVALS.md). Over any window from the start lasting at least 20,000 generations, it also gives over 7% more combined carrier-generations in expectation than the best fixed balanced schedule tested.

## What the boundary can see

Continue the [population of 100](ECHO_RESIDENCE.md) from passive copiers, with the same fee and half the rare growth threshold. Each generation a decision before reproduction reserves places for a balanced batch of arrivals. The only input is whether a combined reader currently exists. A policy chooses one even batch size k when absent and another t when present, each from 2 to 98. This permits opening, closing or ignoring the signal. It assumes a common detector and control of entry. The comparison assigns no cost to either.

Among 2,401 deterministic policies, only five can still maximise expected average abundance under the bounds. All five admit two when present. When absent they admit 4, 6, 8, 10 or 12. Their intervals overlap. The six-to-two example is useful because its first-birth performance is already known.

| Policy or detector | Expected combined carrier-generations per 1,000 generations |
|---|---:|
| Best fixed balanced schedule, always two | 4.129–4.288 |
| Six to two, exact observation | 4.612–4.784 |
| Six to two, 3% error | 4.352–4.506 |
| Six to two, 10% error | 3.843–3.965 |
| Six to two, fair coin | 2.272–2.319 |

Each error rate applies separately to false positives and false negatives with a fresh draw each generation. Intervals are outward rounded. At 3% the rule still wins on abundance. At 10% it loses to the best fixed choice. The waiting-time equivalence requires no false positives. The comparison does not match total arrivals or prove that a lineage survives.

## How to check the feedback comparison

Use the earlier potential V = uS + vP + (w−v)D, where D counts combined readers, S sums the two trait counts and P multiplies them. Let x,y be selected trait frequencies and z the probability a local child has both. Switching the batch from k to t changes expected next V by (k−t) times

    [u − v(100−k−t)/2](x+y) + v(199−k−t)xy − u − v(k+t)/4 + wz.

For D positive, z is at least (1−r)LD/100 and at most D/(100L) + r/4, with mixing rate r and the earlier weight ratio L. Bound x+y between zero and two, and xy between zero and one. Since D is at least one, these give bounds proportional to D on the change. At D zero the exact policy makes no change. Reverse inequality directions for negative multipliers.

For noisy sensing, first average over the two actions using the false alarm probability. Compute the earlier weights with the first and second moments of this random batch size. When D is positive the extra switch probability is sensitivity minus false alarm probability. If the resulting adjustment is bounded below by αD, the lower drift inequality has coefficient 1−α on D. The upper calculation uses its own weights and adjustment. The endpoint uses the maximum number of local births under either action.

[Lean](../lean/mathlib/Unification/Signalling/EchoBoundary.lean) checks the potential change and the algebra for absorbing this adjustment. The [exact checker](../checks/verify_echo_boundary.py) checks coefficient signs, compares every policy with the witness and tests sensor errors. The [underlying moment bounds](ECHO_RESIDENCE.md) supply the time averaging argument.

Run `python3 -B checks/verify_echo_residence.py` and `python3 -B checks/verify_echo_boundary.py` at the root and `lake build Unification.Signalling.EchoBoundary` in `lean/mathlib`.

The [local observation test](ECHO_WITNESS.md) derives evidence from a payment and a write by the same reader.

**Thesis.** Restricting entry after a useful combination appears can follow from the competition for space between arrivals and descendants. The available signal and the ability to act on it remain assumptions. The calculation does not explain how a population learns to detect the combination.
