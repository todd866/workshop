# Can two populations learn a shared signal from success alone?

The [earlier reader](ECHO_CODE.md) searched binary codes using labelled histories. Here a sender sees only the fourth lag. A receiver sees the most recent three readings and the sender's bit. Each chooses in proportion to local counts, initially one for every option. The receiver chooses one of −1, 0 and 2. Both participants increment only their chosen count on a correct forecast. Neither updates on failure. They receive a common success flag. There is no prescribed meaning for either bit.

This is a variant of [reinforcement learning in signalling games](https://www2.math.upenn.edu/~pemantle/papers/signalling.pdf). The actions, reward, memory slots and update rule are supplied. Accuracy replaces the earlier squared loss, so the earlier performance percentages do not carry over.

## Why incompatible conventions can stall learning

For a given sender observation, let p be the chance of using the first label and u,v the probabilities of success conditional on the two choices. With current count total N the expected change in p is

    p(1−p)(u−v)/(N+1).

Against unchanged readers the expected improvement on the same observation is p(1−p)(u−v)²/(N+1). If a fraction w of encounters uses one convention and the rest use its exact reverse, the difference in success rates becomes (2w−1)(u−v). At an even split the expected drift vanishes. Random changes can still occur.

For fixed sender and receiver policies the mean accuracy across the original and flipped labelling is exactly the accuracy of an independent fair bit. Interchanging both parties' labels leaves performance unchanged. [Lean](../lean/mathlib/Unification/Signalling/EchoContact.lean) verifies these identities. They do not guarantee convergence when both sides adapt.

## Random encounters

Each group has four senders and four receivers. Each encounter independently draws a uniform pair and a noisy window from the [six-phase environment](ECHO_RETURN.md). The signs and magnitudes of the errors follow that note's unit-variance channels. We average the resulting stochastic policies over every window and partner pairing. Each condition has 12 seeded groups. Transfer uses all 132 ordered pairs of distinct groups, which share training runs and are not independent replicates. Oracle relabelling takes the better bit orientation for each pair after scoring it.

| K | Encounters | Home | Flipped at home | Fair bit at test | Frozen sender throughout | Other group | Oracle relabelling | Groups above 5/6 at home |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3,000 | 72.57% | 67.79% | 70.18% | 70.88% | 70.54% | 71.21% | 0/12 |
| 3 | 60,000 | 89.02% | 73.30% | 81.16% | 81.44% | 80.53% | 87.68% | 10/12 |
| 4 | 3,000 | 77.76% | 67.25% | 72.50% | 73.08% | 74.09% | 76.25% | 1/12 |
| 4 | 60,000 | 93.56% | 68.47% | 81.02% | 81.83% | 81.62% | 91.33% | 10/12 |

The best possible reader with only three observations reaches 5/6 on both channels. With four uncompressed readings the corresponding ceilings are 96.45% and 100%. The frozen control trains readers with uniformly random senders. The fair-bit test replaces messages only after learning. The two controls distinguish learning to use a signal from learning the task without it.

**Thesis.** The predictive benefit can belong to a relationship. In these runs a sender's bit was useful within its own group, while switching partners lost most of that advantage on average. A reversal of labels recovered much of the loss. This leaves a concrete test for contact between populations. Can they discover the correct orientation quickly enough to repay the cost of mistakes? No biological population or energetic price was measured.

[Reproduce the simulation](../checks/verify_echo_contact.py) with Python and the Lean checks with Lake.

    (cd lean/mathlib && lake build Unification.Signalling.EchoContact)
    python3 -B checks/verify_echo_contact.py
