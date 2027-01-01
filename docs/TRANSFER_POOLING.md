# Who would pay to recognise a shared shortage?

In the [threshold audit](TRANSFER_PIVOTAL.md), a pair of users could save one unit while costing the population 115. A receiver could tell whether their actions tipped a resource into overload. Why spend anything to find out?

## Let some of the cost come back

Take the 400 trades with combined private savings in the second population. Draw one uniformly from the same initial state. This is a distribution over alternatives, not a sequence of trades. The pair can accept or decline jointly and can settle costs between its members. Costs are charged against a transferable budget in delay units.

Pool a fraction f of everyone's costs and split the pool equally among the 115 users. The remaining fraction stays private. This conserves the total. If D is the pair's original cost change and K the net increase in overloaded cue pairs, their new combined saving is

    −(1−f)D − (2f/115)(D + 29K).

The pair has no reason to buy extra information at zero pooling. Every offer already saves them something. In the two examples with D = −1, the offer with K = −3 remains profitable throughout. The one with K = 4 becomes costly above f = 1/3.

## Price the information against the best available alternative

The baseline sees both individual cost changes, knows the offer distribution and can choose the better action for each such observation. It cannot see identities or cue labels. The receiver also sees K. It can act on the sign of the saving.

Within a class of indistinguishable offers, sum the positive savings G and the magnitudes of negative savings L. The baseline earns max(G−L,0). The informed rule earns G. The difference is min(G,L). Sum these differences and divide by the number of offers to obtain the most the pair should pay per offer before acquisition and maintenance costs.

| Offers sampled uniformly | First positive value just above | Pooling at peak value | Peak value | Value at full pooling |
|---|---:|---:|---:|---:|
| 400 combined private gains | 23/127 (18.1%) | 15/16 (93.75%) | 0.20982 | 0.20461 |
| 24 where both initially gain | 115/374 (30.7%) | 460/481 (95.6%) | 0.25372 | 0.24058 |

The peak for the first set is 6177/29440 units. The decline towards full pooling is small. It concerns the **additional value of the receiver** relative to an informed baseline, not the best pooling arrangement for the population. If the baseline already identifies every offer, this value disappears.

## Costs and error

If the recommended action flips with probability ε independently of the offer, its expected advantage within a class falls by ε(G+L). This concerns errors in the final binary decision. It does not specify noise in each input. The user can ignore a recommendation that performs worse than the baseline.

For a fixed construction cost A and upkeep c per offer, N independent repetitions under the same conditions repay the receiver in expectation when N times the per-offer advantage exceeds A + Nc. The pair still needs capital up front. No acquisition cost, physical energy conversion or mechanism of inheritance is inferred here.

The [trial calculation](TRANSFER_TRIAL.md) charges the first loss and compares users with equal starting capital.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPooling.lean) verifies conservation, the switching condition, the two-offer threshold, the value identity, zero value for private gains without pooling and the error criterion. The [exact calculation](../checks/verify_transfer_pooling.py) reconstructs the trades and evaluates every point where an individual saving or class total can change sign. Between consecutive points the value is linear. The two sets have 88 and 8 observation classes and 48 and 11 evaluation points including endpoints.

Run `python3 -B checks/verify_transfer_pooling.py` at the root and `lake env lean Unification/Signalling/TransferPooling.lean` in `lean/mathlib` with the import built.

**Thesis.** Sharing costs can give a recipient a reason to distinguish causing a shortage from merely encountering one. The calculation assumes pooling and access to a candidate signal. It leaves open how either arises.
