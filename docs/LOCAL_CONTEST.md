# Does local competition undo the benefit of sharing?

In the [finite neighbourhood model](FINITE_REMATCH.md), families meet locally and compete for descendants globally. Keep the encounters fixed. If each patch gets the same number of descendants, a rare contributor declines even with perfect attachment. If each patch keeps the output typical of residents in its parental class, local competition can instead extend protection.

## What changes when output is fixed?

A fresh patch contains a focal family and N resident families, all of the same parental class (odd or even). Before exchange their expected reproductive bids are v for the focal family and u for each resident. Exchange gives the focal family a net transfer t. The other families collectively lose t. Allocate N+1 places in proportion to expected bids. The focal allocation r satisfies

    (v + Nu)(r − 1) = N(v − u) + (N + 1)t.

For N positive and positive total bids, both terms on the right have simple signs. A rare contributor pays for attachment, so v < u. Facing noncontributors it can only give resources away, so t ≤ 0. Even at t = 0 its allocation is below one. A rare noncontributor saves the fee and can only receive resources. Its allocation exceeds one. With zero fee and no transfer the comparison becomes neutral.

This works in both parental classes. Each resident column sums to one. Each rare contributor column sums to less than one, so even the larger column sum bounds the next total by a fixed factor below one for any mix. The reverse bound uses the smaller column sum for a rare noncontributor. This describes growth at rarity with a fixed resident background.

## Keep local competition and change the quota

Give a patch (N+1)u places instead. An all-resident patch now keeps its original productivity. Multiply each focal column from the global model by (N+1)u/(v+Nu). This raises the contributor column and lowers the noncontributor column relative to global competition. It preserves differences between classes while partially compensating for the attachment fee. The quota assumes access to resident productivity in each class.

The table gives the first number of resident families allowing a rare noncontributor to grow. The environment and prices follow the [attachment model](ATTACHMENT_ENTRY.md).

| Failure law | Price per tether | Tethers | Global | Equal places | Resident class quota |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 0.000001 | 22 | 6 | 1 | 6 |
| Original | 0.000001 | 25 | 39 | 1 | 39 |
| Original | 0.000001 | 26 | 75 | 1 | 75 |
| Adjusted | 0.0000025 | 24 | 4 | 1 | 8 |
| Adjusted | 0.0000025 | 25 | 5 | 1 | 11 |

In every tested case contributors can enter under global competition and the resident class quota. Mutual entry leaves the outcome at intermediate frequencies open. Both price and failure law differ between the two sets of rows.

## Evidence and limits

[Lean](../lean/mathlib/Unification/Signalling/LocalContest.lean) checks the balance identity, the strict signs given the bid and transfer inequalities, and the two-class mixture bound. The [exact replay](../checks/verify_local_contest.py) checks both invasion directions for every N from one through the last column in each row, comparing dominant roots by integer arithmetic. The root comparisons are outside the Lean proof.

    (cd lean/mathlib && lake build Unification.Signalling.LocalContest)
    python3 -B checks/verify_finite_rematch.py
    python3 -B checks/verify_local_contest.py

The model divides expected bids. Allocating descendants after random bids are realised could give different averages. A biological comparison would need both the frequency of exchange within groups and the contribution of each group to the next generation. The same encounters can support opposite conclusions about selection.
