# When does memory change a decision?

A reader can retain information about its environment yet make exactly the same decisions it would make without memory. In the [three-observation example](THREE_OBSERVATIONS.md), **three memory states suffice to improve on majority, and two cannot** under the conditions below. The extra state helps a reader act differently on rare occasions when enough evidence has accumulated.

Choose one environment, x = 0 or x = 468, with equal chances and keep it throughout training and testing. Each training trial uses an independent fair source and four observations as before. The reader updates once per completed training trial by a fixed rule using its current state and the four signs. Random choices with rational probabilities are allowed. At stationarity it sees a fresh triple and guesses that trial's source without seeing the fourth sign. Its only history is the memory state. No clock, stopping time or feedback about correctness is available.

With no memory the average law is x = 234, so majority is optimal. It scores 1,261/2,197, about 57.40%.

## Why two states fail

Each training word has probabilities within a factor 8/7 across environments. The same bound holds after weighting words by any switch probabilities and summing. For a two-state chain with incoming rate a and outgoing rate b, stationarity gives state probability a/(a+b). The ratio of those probabilities across environments lies between 49/64 and 64/49 for each occupied state. A state with zero incoming rate is absent in both environments. If both rates vanish, assume the same initial distribution in both.

Under equal priors, those ratios are the posterior odds. It takes odds above 546/390 in favour of the first environment to reverse majority on a split triple, or above 559/377 in favour of the second to reverse unanimity. Neither threshold is reachable. This is a decision problem related to [Hellman and Cover's finite-memory learning](https://doi.org/10.1214/aoms/1177696958). Here the target is a new source, while the enduring environment determines how to read the signs.

## A three-state witness

Move up one level on 0011 and down one on 0001, 0010 or 0100. Stay put otherwise and clip at the endpoints. For upward and downward weights s and t the stationary weights from bottom to top are t², st, s². The top is rare enough to favour the first environment by odds of about 1.535. Use the odd rule only there. Expected accuracy rises by 0.215 percentage points.

Now let the fourth sign use the same source with probability p and a fresh fair source otherwise. Only training changes. This reader beats majority precisely above a threshold between 0.78637399 and 0.78637400. The sign of the gain is the sign of a quartic in p/(1−p) after clearing positive denominators. Its coefficients from constant to leading have signs −, −, −, −, +, so Descartes' rule and the endpoint signs give one positive root. The check brackets it by exact integer comparisons.

This threshold belongs to the specified update rule. The construction supplies the switches and the decoding rule. It leaves open how an organism might acquire them, whether the small gain pays for maintenance, and how quickly it develops before stationarity.

## Reproduction

Run from the repository root with Lean 4.36.0 and Python 3.10 or later.

```sh
(cd lean/mathlib && export LEAN_PATH="$PWD" && \
 lean -o Unification/CellBio/Origins/Triple.olean Unification/CellBio/Origins/Triple.lean && \
 lean Unification/CellBio/Origins/Memory.lean)
python3 -B checks/verify_reader_memory.py
```

[Lean](../lean/mathlib/Unification/CellBio/Origins/Memory.lean) checks the switch inequalities, the decision bound with stationary denominators cleared, both adjacent balance equations and the strict gain at p = 1. The stationary interpretation uses the balance argument above. [Python](../checks/verify_reader_memory.py) independently counts the switches from the observation laws and checks the polynomial signs and bracket. The partial-retention calculation is separate from the Lean proof.
