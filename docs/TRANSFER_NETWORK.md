# Can sharing protect readers without a timetable?

Nine readers can keep a common reserve solvent through every sequence of supply changes in this model. Adding any tenth distinct connection removes that guarantee. Eleven restore it. Each reader considered alone still earns the same one credit per round on average.

## What changes between readers?

Use the [finite balance](TRANSFER_CAPITAL.md) payments. Four sources each offer a signed transfer of 12 credits per connected reader. Two sources are positive and two negative. Their identities can change arbitrarily each round. A source represents a common condition across separate transactions. It must have enough supply to honour every connection. A single parcel is never spent twice.

Each reader has a fixed ordered pair of different sources. It pays one credit, takes the first offer and takes the second only after a first loss. This assumes the [direction reader](TRANSFER_FLOW.md) works, with local transactions settled against a common account. Allocate up to 25 credits per reader at the start, pool remaining funds and proceeds at the end and export overflow. This is a sufficient working balance. Construction and the cost of sharing are excluded.

When the two positive sources are chosen uniformly and independently each round, every reader has the same individual law as before. Three assignments give +11, two give −1 and one gives −25. Five bad rounds in succession can exhaust an isolated reader with capacity 120. With independent assignments for every reader even a shared finite account eventually fails almost surely. All readers can lose together for any fixed number of rounds, with positive probability in each independent block.

## Count the patterns that can drain the pool

Let m be the number of readers. Count G first connections to positive sources and D readers with both sources negative. The change is 12G−24D−m. If all six assignments give nonnegative change, a pool holding at least 25m can repeat indefinitely. If any assignment loses money, repeating it exhausts any finite balance. Under independent uniform rounds such runs eventually occur almost surely.

| Distinct ordered connections | Groups covering all six assignments | Worst round for a covering group |
|---|---:|---:|
| 1 through 8 | 0 | — |
| 9 | 4 | +3 |
| 10 | 0 | — |
| 11 | 12 | +1 |
| 12 | 1 | +12 |

At nine, each successful group omits the three connections ending at a single source. Adding any omitted connection takes the worst round from +3 to −10. In every ten-edge group at least two sources appear first three times each. Make both negative. Only four readers gain and two lose twice. The gains exactly offset those double losses before fees.

Repeated connections change the minimum to eight. Among multisets of eight readers, 36 cover every assignment. Each earns at least four credits per round. This requires separate transactions even for identical connections.

The [turnover model](TRANSFER_REWIRE.md) tests acquisition of the protected networks through random changes after shared losses.

## Why small groups fail

For a nonempty protected group, G−2D is an integer at least one. For source i let a be its count of first connections and b its count of second connections. Sum G−2D over the three patterns with i negative. The result is 2(m−2a−b), an even integer at least four. Thus 2a+b+2 ≤ m. Summing over sources gives m ≥ 8.

Equality forces 2a+b = 6 at each source. With distinct connections b ≤ 3, so every a is at least two and hence exactly two. Then G = 4 for each assignment, so G−2D is even and at least two. That contradicts the sum of four over three assignments at equality.

[Lean](../lean/mathlib/Unification/Signalling/TransferNetwork.lean) proves both lower bounds, eight- and nine-reader examples, impossibility at ten, and the one-round balance and repeated-deficit inequalities. The [checker](../checks/verify_transfer_network.py) computes outcomes from the individual debit sequence for all 4,095 nonempty distinct groups and all multisets through size eight. The independent-run probability argument is on paper.

Run python3 checks/verify_transfer_network.py and, under lean/mathlib, lake build Unification.Signalling.TransferNetwork.

**Thesis.** Different exposures can protect a population even when each member still faces the same risk alone. The model moves the regularity assumption from a balanced timetable to two positive sources out of four at each instant. Pooling and the four-source constraint are given. The calculation identifies viable connections and leaves open how a population acquires them.
