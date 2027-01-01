# Can a three-way relationship keep a receiver running?

Three gates draw on one [finite account](TRANSFER_CAPITAL.md). The same balance pays upkeep and receives the flows. Holding all individual and pairwise source statistics fixed, one joint law guarantees funding with perfect gates. Every other law in this family eventually shuts down almost surely under independent rounds. With noisy gates the ranking can reverse.

## Which relationships are possible?

Each round has three separate signed flows worth 12 credits each. A gate accepts only a positive reading. Charge three credits before the round, settle the accepted flows together, and clip surplus at capacity. Stop if the next charge cannot be paid. This assumes simultaneous settlement with no intermediate debit constraint. Start full, with capacity at least three. There is no subsidy after the start.

Write 1 for an incoming flow. Require each pair to have all four combinations equally often in probability. With a the probability of 000, the pair equations force every even word (zero or two incoming) to have probability a and every odd word (one or three incoming) to have probability 1/4−a. Thus 0 ≤ a ≤ 1/4. Independence is a = 1/8.

All these laws average 1.5 incoming flows. With perfect gates the expected net change before clipping is 15 credits. At a = 0 at least one receipt is certain and pays the next charge. For any a > 0, n consecutive empty rounds cost 3n. Choose n above capacity divided by three. Each disjoint block has independent probability aⁿ of this event, so survival through m blocks is at most (1−aⁿ)ᵐ. The guarantee follows from retaining a feasible minimum, even though average income never changes.

## When the ranking reverses

Flip each reading independently with probability e between zero and one half. Mean net receipts before clipping are still identical across laws at 15−36e. Even the paired gate outputs have the same law across comparisons.

At capacity three, survival requires a strictly positive signed receipt. With zero, one, two or three incoming flows respectively, the probabilities of failing this test are

    1,  e+(1−e)(2e−e²),  e²+2e²(1−e),  e³.

For one incoming flow a missed receipt or any accepted withdrawal suffices. For two, both receipts must be missed or exactly one missed and a withdrawal accepted. Weighting the four cases gives a failure probability affine in a with slope

    (1−e)(10e²−8e+1).

Below e = (4−√6)/10 ≈ 15.51%, odd wins. Above it, even wins up to e = 1/2. At the crossing all laws tie. For any positive error every source word permits all gates to close with positive probability. A long enough run still defeats any finite store.

## Probability of funding round 101

| Error | Capacity | Odd | Independent | Even |
|---:|---:|---:|---:|---:|
| 0% | 12 | 1 | 0.97944 | 0.74908 |
| 10% | 24 | 0.83510 | 0.48557 | 0.25804 |
| 25% | 3 | 1.03 × 10⁻²⁵ | 4.42 × 10⁻²³ | 1.34 × 10⁻²⁰ |
| 25% | 48 | 0.55391 | 0.41074 | 0.30864 |

At 25% error the even law wins at the smallest capacity, where all three fare badly. With room for 48 credits the odd law leads. The larger-capacity comparison covers the three displayed laws at this horizon.

The [inheritance model](TRANSFER_INHERITANCE.md) lets the relative frequencies change with funding success.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferBuffer.lean) checks the pair equations, positive funding invariant, depletion by a run of empty rounds and failure slope. The conditional probabilities, root and infinite-time argument are on paper. [Exact enumeration](../checks/verify_transfer_buffer.py) checks the slope at 51 error rates and propagates integer probability weights over 100 rounds for 48 settings. Run python3 checks/verify_transfer_buffer.py and, under lean/mathlib, lake build Unification.Signalling.TransferBuffer.

**Thesis.** A population could retain a higher-order relationship because it keeps the apparatus for receiving resources in operation. This comparison assumes the source laws, funded gates and pooling. It leaves the acquisition and inheritance of those relationships open.
