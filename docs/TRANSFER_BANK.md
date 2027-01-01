# How much storage keeps a receiver reading?

A receiver may have enough resources over a day and still miss a signal in the morning. In a reader that must repair before continuing, two quantities decide whether every read can go ahead. Total income must have covered demand at every deadline. The smallest store then equals the largest excess of demand over income during any interval.

## A reader that can wait

Use the [destructive reader](TRANSFER_RENEWAL.md) with a different repair policy. After a mature release, pay one credit before the next probe. Other probes cost zero. If payment is impossible the reader waits. Income arrives before payment and the store caps what remains afterwards. Waiting leaves the position and reference unchanged. The last probe can leave one unpaid job.

Fix the outcomes in probe order and the income in clock order. Let D(n) count credits required through probe n and A(t) count credits received through tick t. Both start at zero. Only one probe can occur per tick. No initial stock, borrowing, leakage or cost of storage is included.

## Why waiting cannot improve throughput

Keep track of completed probes n and total credits W already spent or still held. With income a, take the next probe whenever D(n+1) ≤ W+a. If the new count is m, the new total is min(W+a, D(m)+b) for capacity b.

A rival that is behind can at most catch up in one tick. At equal counts any probe affordable to the rival is affordable to a reader with at least as much W. Since D is nondecreasing, advancing also leaves at least as much room for spent plus stored credits. Induction gives both inequalities at every deadline, even against a rival with foresight and equal or smaller storage.

## Exact size of the store

For a run without pauses the cumulative credit total at t is the minimum of A(t) and all bounds D(i)+b+A(t)−A(i) for 1 ≤ i ≤ t. Each bound allows a full store after tick i and all later income. Iterating the update gives exactly this minimum. Thus full speed through T requires and suffices that for every t ≤ T

* D(t) ≤ A(t)
* D(t)−D(i) ≤ b+A(t)−A(i) for every 1 ≤ i ≤ t.

For example, income 1,1,0,0 and costs 0,0,1,1 require two places. Reverse the income and no storage is needed, since payment can use current income directly. If the first payment precedes the first income, no size of empty store helps.

## Paired simulation

Mean percentage of ticks with a probe across 32 seeds per income rate, 20,000 ticks each. Each row reuses the same income and potential observations across capacities. Start at slot 64 with no damage. Each tick independently supplies one credit with the stated probability.

| Income chance | 0 places | 1 | 4 | 16 | 64 |
|---|---:|---:|---:|---:|---:|
| 1/7 | 43.59 | 55.61 | 64.28 | 66.45 | 66.47 |
| 3/14 | 55.96 | 72.13 | 86.49 | 95.49 | 98.27 |
| 1/4 | 60.94 | 77.92 | 92.65 | 99.54 | 99.94 |
| 1/3 | 70.05 | 87.34 | 98.56 | 99.98 | 99.98 |

The previous balance used repairs per probe. Here income arrives per tick even when the reader pauses. High finite throughput at 3/14 does not establish indefinite uninterrupted reading.

The [read timing model](TRANSFER_SPACING.md) compares immediate and delayed spending when the target changes.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferBank.lean) proves feasibility, deadline dominance and the full-speed criterion for natural counts. Run `lake env lean Unification/Signalling/TransferBank.lean` in lean/mathlib with imports built. The [simulation](../checks/verify_transfer_bank.py) also enumerates all six-tick binary cost and income strings at seven capacities, comparing feasible schedules and the storage criterion in 28,672 cases. Run `python3 -B checks/verify_transfer_bank.py` at the root.

**Thesis.** Storage can make a receiver available more often even when it learns nothing new about the source. A biological advantage would depend on the value of timely reads, the cost of the store and what changes during a pause.
