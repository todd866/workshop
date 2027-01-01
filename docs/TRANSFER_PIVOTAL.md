# What does a private alarm leave out?

In the [trade model](TRANSFER_TRADE.md), the user who triggers backup and the next user to arrive both experience one unit of delay. Their effects on everyone else differ. With capacity 29, the thirtieth user activates a delay for 29 others. The thirty-first adds no delay for them.

## A local distinction

For each affected pair of demands, ask whether the number of **other** repeat users equals capacity. This one extra bit per pair separates triggering the backup from joining an existing overload. The original private alarm alone cannot recover this difference.

Let D be the change in the traders' combined private cost. Let K count newly overloaded pairs minus pairs relieved of overload. For a bilateral exchange preserving each cue's load,

    change in total delay = D + 29 K.

One can compute K by adding the extra bits on entry and subtracting them on departure. Pairs the traders retain in common exchange owners and cancel. A score correcting private cost by a fixed amount for each threshold crossing must use exactly the capacity to recover the magnitude of the external cost in every case. This is a marginal cost calculation. A population would still need a means of detecting the threshold and acting on it.

## Two fixed populations

No single exchange reduced total delay among the 5,610,059 possibilities in the first population. In the second, 2,262 of 5,656,228 exchanges reduced total delay. Of these, 2,099 offered no strict combined saving to the traders.

| Private acceptance condition in the second population | Total | Population delay falls | Population delay rises |
|---|---:|---:|---:|
| Combined cost falls | 400 | 163 | 237 |
| Combined cost falls and neither loses | 77 | 38 | 39 |
| Both gain | 24 | 15 | 9 |

The rows are nested. The 400 joint gains are candidate trades from one initial state. Executing any one changes the opportunities remaining.

Two exchanges gave the same private changes. One trader broke even and the other saved one unit.

| Users | Cues exchanged | K | Total delay change |
|---|---|---:|---:|
| 1 and 14 | 101 and 43 | −3 | −88 |
| 2 and 31 | 110 and 2 | +4 | +115 |

Indices start at zero. A reader with only the two private cost changes must make the same decision in both cases. Observing the threshold crossings allows opposite decisions.

## Accuracy and deterrence

In this sample a coefficient of seven on K suffices to stop every harmful joint saving if traders require a strict adjusted gain. The trade saving seven and increasing K by one shows that any smaller coefficient fails. This sample-specific veto does not recover the actual change in delay. That requires 29.

The [pooling calculation](TRANSFER_POOLING.md) derives when the pair would pay for this distinction.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPivotal.lean) proves the alarm ambiguity, entry cost, cancellation and unique exact coefficient given the decomposition of the trade. The [audit](../checks/verify_transfer_pivotal.py) counts threshold crossings for every exchange, recomputes total delay and both private changes independently for the 400 joint savings, and uses the original two starting populations. Run `python3 -B checks/verify_transfer_pivotal.py` from the root and `lake env lean Unification/Signalling/TransferPivotal.lean` in `lean/mathlib` with the import built.

**Thesis.** The distinction between causing a shared shortage and encountering one can matter more than the size of the personal loss. The model assumes access to the comparison. It leaves open how a biological receiver could acquire it.
