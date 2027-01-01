# Does it matter when a reader forgets?

In the [partner game](SHARED_READER.md), the two memory models can favour different rules at the same mean memory length. A fixed window of 20 transfers favours reporting one particular success together with three failures. Independent clearing with a mean window of 20 favours reporting four failures. Both readers store one bit. Changing how long that bit lasts changes the evidence that reaches the partner.

## Two kinds of noise

Keep the two equally likely delivery laws, independent streams conditional on the law, blank start and equal introduction of each singleton rule. A reader raises its flag whenever its chosen pattern occurs. Before each transfer clear the flag independently with probability 1/L, with finite L ≥ 1. Observe after the process reaches stationarity under the same law. The number of transfers since the last clearing, including the current one, has a geometric distribution with mean L. Readers have independent clearing histories.

For a pattern of probability p per transfer, the chance s of a raised flag updates to p+(1−p)(1−1/L)s. Deviations from its fixed point contract by (1−p)(1−1/L). For probabilities p and q in the two environments, the stationary contrast is

    D = L(q−p) / [(1+(L−1)p)(1+(L−1)q)].

Alternatively keep the reader's memory intact and flip each final answer independently with the same probability e. Each contrast is multiplied by 1−2e. The partner choice advantage above chance depends on a product of two contrasts and scales by (1−2e)². The ranking for a given population mix is preserved unless e = 1/2, when all scores tie. With the blank start and symmetric introductions the sign argument also keeps the ranking through later rounds. The strength of selection and population frequencies can change.

## Three reversals remain

The following brackets contain the only three crossings for L > 1. At L = 1 every rule ties. Just above one, the leaders are four tied readers, each looking for a specified single success. At every crossing the lead switches between those four and the reader looking for all four failures.

| Crossing | Independent clearing, mean transfers | [Fixed window](READER_DURATION.md), adjacent transfer counts |
| --- | ---: | ---: |
| First | 17.277–17.278 | 31–32 |
| Second | 4,167.499–4,167.500 | 6,943–6,944 |
| Third | 1,297,439.658–1,297,439.659 | 1,586,333–1,586,334 |

The two memory models give opposite rankings at 20, 5,000 and 1,500,000 transfers. The ranking refers to the expected reproductive score among available rules. A small score gap need not produce a large frequency difference.

## Counting all crossings

As in the fixed window, the sign of the mean contrast among new variants determines the direction of selection. Every absolute difference |q−p| is the same. Among positive contrasts the smallest probabilities give the largest contrast for L > 1, and similarly for the magnitude of negative contrasts. The [ordering of the delivery probabilities](READER_DURATION.md#why-there-are-no-further-changes) gives the leaders above.

Write x = L−1. Sum D/L over the 16 words, grouping the six distinct pairs (p,q). Multiply by the six positive denominators. The constant term vanishes by normalisation. Divide by x to leave a degree-nine polynomial. The [exact replay](../checks/verify_reader_loss.py) checks the following coefficient signs in ascending order.

| Range of x | Substitution for t > 0 | Signs |
| --- | --- | --- |
| (0,100) | 100t/(1+t) | −−−+++++++ |
| (100,10000) | (100+10000t)/(1+t) | ++++++−−−− |
| (10000,∞) | 10000+t | −−−−−−−−++ |

Clear (1+t)⁹ in the first two rows. Reverse the overall sign in the middle row. Divide by the highest power with a negative coefficient. The resulting expression is t times a polynomial with positive coefficients in t, minus a polynomial with positive coefficients in 1/t. It increases strictly. Thus at most one crossing occurs per row. Exact opposite signs at each bracket and continuity give existence. The replay also excludes zeros at the two joins.

[Lean](../lean/mathlib/Unification/Signalling/ReaderLoss.lean) checks the response recurrence identities, contrast formula after clearing denominators, output noise factor and monotonicity argument. The reduction to the polynomials, stationarity and interpretation are on paper.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderLoss)
    python3 -B checks/verify_reader_loss.py
