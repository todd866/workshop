# Can a population afford its first working reader?

A reader can earn more than it costs in the long run and still exhaust its reserve before the third payout. In this model a population can cross that gap by continuing a simpler activity for one more round and preparing its memory before it starts listening.

## One reserve across two activities

Follow the first five rounds of [the earlier activity](SHARED_RESERVE.md), starting with 2.2 units. Stop with 8.8, or pay 4 to earn 6 once more and stop with 10.8. At handover the old activity ends, including its upkeep. Spend a one-off amount C on the new apparatus. Use the [two-port reader](IMPERFECT_RESET.md) with one slip in 22, a gap of seven thermal bits and four independent half-swaps per reset. The remaining balance must cover every bill before that round's receipts arrive.

For a residual error probability x, let y = (1+20x)/22 and x′ = (y+15/129)/16. Pay 5 for upkeep and the packet, plus net reset heat 7(y−x′). Credit 6−12y for the two answers relative to guessing. This prices average flows over a population. It assumes heat and receipts can be pooled and ignores transient financing within the reset.

| Starting policy | Minimum reserve after construction | Tightest prepayment |
| --- | ---: | --- |
| Start with a fair memory bit | 13.994023 | Third message |
| Reset the fair bit before listening, including preparation heat | 8.994023 | Second message |

The first message with a fair bit earns zero. A timing slip leaves that bit fair, so a preliminary reset produces exactly the same error distribution and heat as the first operating round. Skipping the uninformative message saves five units. The model charges no operating fee during preparation.

## Why later bills cannot break the reserve

The first three cumulative requirements from a fair start are about 8.23038, 13.70759 and 13.99402 units. After two resets the error probability is at most 0.0123. From then on it stays within the bound given by the second reset, and each payout covers the next bill. This is why the third prepayment suffices for every horizon even though the third round itself still loses a little.

The exact cold threshold is T = 149116725/10655744. With 10.8 units the prepared reader can afford construction precisely when C ≤ 79/5 − T, about 1.806 units. With 8.8 it cannot start even at C = 0. These are thresholds for the two stated policies. Other schedules, borrowing, or charging for pilot access can change the result.

**Biological interpretation.** When comparing the viability of two sensing systems, measure how long they run before the first useful response and whether memory can be prepared separately. The model supplies a construction budget. It leaves the origin of the apparatus, its actual price and survival of individual lineages open.

[Lean](../lean/mathlib/Unification/Signalling/ReaderStart.lean) imports both earlier models and proves the reserve thresholds for all horizons. The [exact replay](../checks/verify_reader_start.py) computes heat from outgoing bath bits over 64 rounds per policy and checks the earlier account.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderStart)
    python3 -B checks/verify_reader_start.py
