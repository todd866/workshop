# Can local exchange implement a shared reader?

In the [repeated-use model](TRANSFER_REPLAY.md), the group benefits from knowing whether its first intake reached 41 whole units. No member needs to collect all the receipts. Five rounds of equal three-way exchange suffice for each of 22 members to recover that bit from its own stock. Four rounds cannot guarantee it within the averaging class below.

## The resource carries the result

Measure stocks in half-units. Each reader starts with an integer from two to six. Group intake is even because each successful tick distributes two half-units. Write S for their sum. The two cases are S ≤ 80 and S ≥ 82.

Place members in any order around a ring. Each keeps one third and sends one third in each direction at the current offset. Use offsets **1, 3, 9, 5, 7** in successive synchronous rounds. Every round preserves total stock. Nonadjacent links and the changing schedule are supplied.

These offsets are powers of three modulo 22 up to sign. Each of the 243 paths followed backwards from a reader contributes equally. Balanced ternary gives each displacement from −121 through 121 exactly once before reduction modulo 22. Eleven complete circuits and one extra visit leave the reader with

    (11 S + stock originally opposite) / 243.

A low total gives at most 886/243 and a high total gives at least 904/243. The local threshold 895/243 therefore works everywhere. Absolute final measurement error below 9/243 half-units is harmless. If each round instead adds bounded stock errors, averaging cannot increase the maximum existing error. The sum of the five error bounds and final reading error must stay below the same margin. This is a sufficient worst-case guarantee.

For comparison, repeatedly averaging with the two immediate neighbours first separates all cases after 145 rounds. Averaging equally with oneself and the four neighbours at offsets ±1 and ±5 takes 12. These comparisons count synchronous rounds and ignore the different wiring costs.

## Why four rounds fail

Allow each node to average any three inputs per round, including repeats, with a schedule independent of stock and initial placement. Each final node applies one increasing threshold to its own scalar. Its numerator is a weighted sum of inputs with nonnegative integer multiplicities totalling 3ⁿ. An earlier stop can be padded by averaging three copies of the same value. Guaranteeing correctness for every placement is essential here.

Two reachable witness stocks in increasing order are

* Low, with twelve twos, two fours and eight sixes.
* High, with ten twos, two threes, two fours and eight sixes.

The largest low reading puts large weights on large stocks. The smallest high reading puts large weights on small stocks. In either comparison, making weights as equal as possible is best for separation. Transferring one path from a weight at least two larger than another reduces the sum of squares. The new vector is a convex combination of the old vector and its transposition, so its maximum over placements cannot grow and its minimum cannot fall. Iteration reaches weights differing by at most one.

| Rounds | Largest low numerator at balanced weights | Smallest high numerator at balanced weights |
|---|---:|---:|
| 0 | 6 | 2 |
| 1 | 18 | 6 |
| 2 | 52 | 18 |
| 3 | 110 | 92 |
| 4 | 306 | 286 |
| 5 | 886 | 904 |

Even the best weights fail through four rounds. The five-round construction attains the balanced weights. The lower bound excludes adaptive routing, unequal fractions and access to local history. If original pairs remain isolated, two histories in arrangement A can give a selected pair identical receipts of four each while the remote pairs put the total on opposite sides. No amount of internal exchange in that pair guarantees the shared answer.

## What does the group have left to spend?

With fourteen later uses, the gross gain over using the best fixed map for all fifteen batches is about 0.060639 whole units per group. The five rounds require 220 directed transfers. If every transfer has the same additional cost, even with free storage and control the cost must be below 0.000276 whole units per transfer to retain the gain. The exact ceiling is the gross gain divided by 220. Costs here are debited separately after reading. Losses in transit would also have to meet the accuracy requirement. These are resource units and the calculation gives no conversion to heat.

The [exchange selection model](TRANSFER_GRADIENT.md) derives these distances from group imbalance and a price per round.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferDiffusion.lean) checks the path vector, threshold and error arithmetic, balancing step and obstruction at balanced weights. The [checker](../checks/verify_transfer_diffusion.py) enumerates 1,442 low and 414 high reachable stock multisets, verifies both witnesses, tests fixed links and prices the extra transfers. The rearrangement and path arguments are on paper. Run `python3 -B checks/verify_transfer_diffusion.py` at the root and `lake env lean Unification/Signalling/TransferDiffusion.lean` in lean/mathlib with imports built.

**Thesis.** Exchange can distribute the evidence that makes a shared response useful. The construction assumes divisible stock, a schedule, a comparator and a way to retain its output. It leaves open how a population could acquire and maintain those components.
