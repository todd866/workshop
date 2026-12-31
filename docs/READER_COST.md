# Which reader wins when changing memory costs resources?

At a 2% chance of a change in environment per trial, a less accurate reader can outcompete the most accurate one. It gives up about 3 correct decisions per 100,000 trials and avoids about 10,056 memory changes. The comparison uses the [three-state counters](CHANGING_READER.md) with a fixed supply per member. Both readers receive the same observations.

| Reader | Extra correct decisions per 100,000 trials over majority | Memory changes per 100,000 trials |
| --- | ---: | ---: |
| Most accurate | 100.84 | 33,469 |
| Highest net return at a cost of 0.001 per change | 97.91 | 23,413 |

Here a change means a move between levels. An attempted outward step at a boundary costs nothing. The stationary upward and downward flows agree. The calculation counts both. The cost is in units of the average supply per member, with no assumed relation to heat or bit erasure.

## Shared supply

Assume that decisions earn claims on a pool in proportion to long-run accuracy. This requires averaging observations before allocating resources. A reader with accuracy A + G takes B(A + G)/M, where B is the supply per member, A = 1261/2197 is majority accuracy and M is population mean accuracy. Gross receipts sum to the pool. Each reader then pays C, its maintenance plus the price per change times its change rate. Suppose reproduction is proportional to positive net receipts.

For a fraction p of one reader among majority voters, the difference in receipts is

    B G / (A + p G) − C.

A reader with positive G can invade when C < B G/A. It can repel a rare majority voter when C < B G/(A + G). Between the two thresholds each type gains when rare. At the tie, a challenger cannot earn more if its gain per unit cost is no larger. Equal efficiencies can tie.

For B = 1 and zero fixed maintenance, the most efficient reader at 2% environmental switching coexists with majority over the narrow price interval from about 0.00779624 to 0.00780348. At 0.0078 its equilibrium fraction is about 48.03%. The calculation chooses this price to illustrate the interval. At 0.01 no counter in the search can invade majority. At 0.001 the second reader in the table maximises return throughout the entire range of attainable mean accuracies. Pairwise rankings after multiplication by M are affine in M, so checking both ends suffices.

## What changes the conclusion?

If the cost instead reduces the number of claims before division, a common positive conversion factor multiplies all net claims. Changing the population mix cannot reverse their order. Coexistence here depends on which resource is scarce and where costs fall.

The comparison uses stationary averages, fixed inherited rules and optimal decoding. It leaves out the cost of acquiring the rules, environmental variation shared across a whole generation and finite population fluctuations. A small advantage in this accounting could disappear under any of them.

## Checks

[Lean](../lean/mathlib/Unification/CellBio/Origins/ReaderCost.lean) proves conservation, the cost threshold, the restoring direction on either side of a tie, the challenger bound and the alternative accounting result after clearing denominators. It applies the two-state decision bound directly. [Python](../checks/verify_reader_cost.py) checks the stationary flows, enumerates competitors at selected prices, and checks one proportional update at 99 starting fractions for a constructed tie in each of three environments. These finite checks do not prove convergence.

From the root with Lean 4.36.0 and Python 3.10+ run

```sh
(cd lean/mathlib && export LEAN_PATH="$PWD" && for m in Triple Memory Changing ReaderCost
do
  f=Unification/CellBio/Origins/$m
  lean -o "$f.olean" "$f.lean" || exit 1
done)
python3 -B checks/verify_changing_reader.py
python3 -B checks/verify_reader_cost.py
```
