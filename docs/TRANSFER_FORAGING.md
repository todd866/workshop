# Can foraging pay for the first receiver?

A search for a resource can fund the two costly intermediate edits in the [receiver example](TRANSFER_VALLEY.md). The third edit can then pay even when continuing the search alone would lose resources.

## One packet and two uses for an observation

Keep the [six-slot prior and exchange scores](TRANSFER_SLOTS.md). A full slot gives access to one packet, paid only on the first hit. After j misses its value is R δʲ. Each probe costs five units. Access leaves the inventory used for the exchange unchanged. Packet returns and probe costs enter the same pre-pooling account. The association between fullness and access is an assumption. No payment depends on recording a result or on declining an exchange.

Starting with unconditional sharing, add a probe while still sharing. After an empty slot add a second probe, again sharing either way. After two misses add a third probe and decline the exchange only if this too is empty. Each change splits a single leaf.

| Increment at R = 13 and δ = 2/3 | Schedule A | Schedule B |
|---|---:|---:|
| First search | 2.779 | 2.779 |
| Search after one miss | 0.300 | 0.300 |
| Search after two misses, still share | −0.094 | −0.094 |
| Search after two misses and act on three misses | 11.660 | 11.845 |

The last two rows are alternatives. The final policy beats all 1446 plans of depth at most three and every blind search cutoff, allowing ties. It also beats the best blind cutoff when the packet keeps its value (δ = 1, R = 10). In that case the third search already pays on its own. Shuffling fee burdens removes the advantage over optimised blind search in both examples.

## Why the comparison holds over an interval

Let w(j) be the probability of j empty draws without replacement. The contribution of one additional search after j misses is

    D(j) = R δʲ [w(j) − w(j+1)] − 5 w(j).

Every blind policy can stop on the first hit without losing revenue. Along the empty branch it therefore reduces to a cutoff. Randomising cutoffs cannot beat the best one. At δ = 2/3 the successive break-even values of R are approximately 8.3555, 11.3108, 15.1086, 20.7452 and 25.3125. Five misses are impossible.

Strictly between the second and third thresholds, the best blind cutoff is two. The exchange gain from declining after three misses exceeds even the full expected cost 5 w(2) of the third observation in both schedules. Thus all three edits improve the combined score throughout the interval. This establishes an accessible path under the specified edits. It does not predict which path evolution will take.

The [reserve model](TRANSFER_SOLVENCY.md) follows repeated encounters with a finite balance.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferForaging.lean) bounds finite search trees by their empty-branch cutoffs, constructs the edit path and proves the conditional score comparison. The [exact checker](../checks/verify_transfer_foraging.py) computes the increments, compares the blind cutoffs and tests all depth-three plans at the two stated parameter settings. The interval interpretation uses the displayed affine inequalities. These are model scores with no physical energy calibration.

    python3 -B checks/verify_transfer_foraging.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferForaging

**Thesis.** An observation first made to obtain a resource can later guide a decision about sharing. This model assumes access to a probe and memory of misses. It explains why using those facilities could pay before exchange behaviour changes.
