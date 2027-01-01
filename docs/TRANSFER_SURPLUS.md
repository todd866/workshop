# Can the first receiver start with an empty reserve?

Three suppliers can leave exactly the same average surplus under two patterns of coordination. With a wide intake and rapid leakage, one pattern can fund the receiver in a single round and the other never can. Narrowing the intake and improving retention reverses which pattern usually gets there first.

## Exchange before recognition

Each round three sites independently of previous rounds receive a joint supply word. A one contributes a spare unit to a common pool. A zero needs a unit. Serve as many claims as possible before storing anything. With j donors the amount left is max(0, j − (3−j)). The four possible amounts are 0, 0, 1 and 3. The store accepts at most C units per round. No one needs to recognise a duplicate source to route this overflow.

One unit is 1/12 of a family budget. The [intermediary](TRANSFER_HUB.md) needs three units to open. Start at zero. Each round keep fraction q of the old stock, then add the accepted surplus. Storage capacity is three. Stop on reaching three. We assume a common pool, passive collection rights over unused stock, and a store already present. Supply is the energy input. Exchange redistributes it.

## The hidden difference

Use the [three-way supply law](TRANSFER_BUFFER.md). Every pair has all four outcomes with equal probability. Every even word has probability a and every odd word has probability 1/4−a. At a = 0 only odd donor counts occur. At a = 1/4 only even counts occur. Each site supplies half the time in both cases.

With C = 3 the mean intake is 3a + 3(1/4−a) = 3/4. If 0 ≤ q ≤ 2/3, adding one to any retained subthreshold balance still leaves less than three. Only a triple can open the receiver. The probability of opening by round t is exactly 1−(3/4+a)^t. The even population never opens despite the same mean inflow.

With C = 1 the probability of a unit deposit is 1/4+2a. At q = 3/4 four consecutive deposits from zero fall short, and five suffice from any nonnegative balance. Therefore opening by round five has probability (1/4+2a)^5. Using the same uniform draws to generate deposits shows that increasing a cannot delay opening. Independent blocks of five give eventual opening with probability one for every a. Narrow intake discards part of a triple, so the accepted means now differ.

| Intake C | Retention q | Odd only, open by 12 | Even only, open by 12 |
|---|---|---:|---:|
| 3 | 2/3 | 96.83% | 0% |
| 3 | 3/4 | 96.83% | 81.97% |
| 1 | 3/4 | 1.07% | 81.97% |
| 1 | 2/3 | 0% | 0% |

The middle two rows isolate the effect of intake alone. The first row isolates a three-way effect invisible in both pair frequencies and mean intake.

## Can the receiver stay open?

After entry, switch off surplus transfers. Keep the [fixed price and private service](TRANSFER_HUB.md) assumptions, with a fresh recruitment budget per family each round. Supply words during accumulation are separate from the source draws used for service. Each round spends all three units on standby. Fees then lose a quarter before the next bill, with capacity applied after that loss. This requires temporary settlement space for the gross fees. At price r and n families renewal requires (3/4)nr ≥ 1/4 in budget units.

At the most favourable duplicate probability 13/25, **28** families can repay the first bill before leakage. **38** are needed for repeated payment after leakage. A price of 0.0089 works at 38. No price and source mix works with fewer. If fees must instead fit in the three-unit store before leakage, renewal from fees alone is impossible.

The [depletion model](TRANSFER_DEPLETION.md) derives the alarm from temporary resource use and tests interference during renewal.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSurplus.lean) checks the intake table, matched moments, leakage barrier, burst and run bounds, and renewal threshold. The probability arguments above are on paper. The [exact enumeration](../checks/verify_transfer_surplus.py) propagates first-passage counts for 12 rounds across 36 regimes and checks 100 population sizes.

    python3 -B checks/verify_transfer_surplus.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferSurplus.lean

**Thesis.** A higher-order relationship can affect whether a receiver comes into existence before any participant reads that relationship as a signal. The route here is through the timing and size of surplus. The model leaves the origin of the store, the detector design and the supply law open.
