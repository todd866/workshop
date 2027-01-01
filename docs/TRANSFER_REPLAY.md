# When is it worth giving up resources to learn from an encounter?

With fourteen later uses of a single observation, the most profitable first action changes. A group earns more in total by accepting a smaller initial return to distinguish two recurring partner arrangements. The objective counts only resources. There is no reward for correct classification.

The result depends on the opportunities to use a record. First consider what happens if partners simply stay together.

## Contact without a reset

Keep the eleven pairs in each [arrangement](TRANSFER_MASKING.md) together, with no deaths, fees or births. Use fresh independent four-tick paths with flip probability 1/4 and let the usual recharge rule determine each next schedule. For each arrangement sum gross intake over n blocks. Measure separation by the squared difference in expected totals divided by the sum of their variances.

This score is 6/247 at one block. Every longer record of cumulative intake scores lower, and the score tends to zero. This concerns a sum. A reader retaining the whole sequence could always use the first observation.

To see why, use the six unordered schedules with transition matrix P and one-block pair reward r. The [checker](../checks/verify_transfer_replay.py) solves h = E[r] − 191/56 + P h. Expected n-block reward is n times 191/56 plus h − Pⁿh. Every row puts at least 27/64 on two early readers, so the range of Pⁿh contracts by at least the factor (37/64)ⁿ. The expected B minus A gap tends to 25635/40432. The minimum conditional variance of cumulative reward over starting pairs cannot decrease with n by conditioning on the first step. Exact moments through block nine and the range bound thereafter put every later score below the first.

For divergence of variance, the increments r + h(next) − h(current) − 191/56 have zero conditional mean and conditional variance above 1/5 in every row. Their sum has variance above n/5 and differs from centred cumulative earnings by a bounded term. In contrast, resetting the original schedules before each independent replay multiplies the one-block score by n. Restoring the inputs is an extra resource in that comparison.

## A single observation with repeated use

Now suppose the same hidden arrangement A or B supplies successive fresh batches, initially equally likely. Each batch begins with its original schedule labels. A group can assign actual schedules using one common deterministic map of those labels. There are 27 maps. The first batch yields one total receipt. Store one bit computed from that total and use it to select one of two maps for all n later batches. No later revision is allowed. Paths remain independent. A group controller, the labels, fresh batches and the ability to change schedules are supplied. Their costs are excluded.

The letters in each map give the output for early, middle and late inputs in that order.

| First map | Mean first intake | Best later intake per use with one bit | Best classification from full first total |
|---|---:|---:|---:|
| LME | 40.5625 | 40.562865 | 53.47% |
| MEM | 39.5 | 40.642724 | 78.81% |

The unchanged EML map classifies at 54.56%. MEM is the best classifier among the 27 maps. It acts on just one distinction, whether the original label was middle. That input distinction is separate from the bit written after observing the total.

With MEM first, an optimal bit asks whether the group collected **at least 41 units**. If yes, use MEL thereafter. Otherwise use LME. The two later maps earn respectively (654,636) and (647,651) sixteenths in A and B. Thus MEL pays when seven times the likelihood under A exceeds fifteen times the likelihood under B. The count threshold comes from checking this decision over all attainable receipts.

## Where fourteen comes from

For each first map convolve the eleven pair reward laws separately in A and B. For each of 378 unordered response pairs including repetitions, choose the higher likelihood-weighted return at each receipt. This optimises every binary encoding, including nonmonotone ones. Randomising the initial choice or the receipt decision cannot improve that maximum.

The winning first map is LME for zero to thirteen later batches and MEM for fourteen or more. Exact comparisons at zero, thirteen and fourteen, followed by a slope comparison, cover all integer horizons. Giving the reader the entire first total and all 27 later actions leaves the same crossover. It raises the MEM continuation return only to 40.643276 per use.

The initial sacrifice is 17/16 units. Each use recovers about 0.07986 units relative to starting with LME and also using its best bit. At fourteen uses the net edge is just 0.05553 whole units. An additional cost of that size for the more informative policy would remove the advantage. If arrangements are redrawn independently for each batch, the first total gives no predictive benefit and LME remains optimal throughout.

The [distributed reader](TRANSFER_DIFFUSION.md) implements the receipt threshold by redistributing the stock.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferReplay.lean) checks the decision inequality, crossover, extra cost ceiling and extension of endpoint comparisons. The [exact calculation](../checks/verify_transfer_replay.py) checks the moment bounds, payoff lines, competing maps and receipt rule. Run `python3 -B checks/verify_transfer_replay.py` from the root and `lake env lean Unification/Signalling/TransferReplay.lean` in lean/mathlib with imports built. The repeated-contact variance argument is on paper.

**Thesis.** An economic benefit to gathering information can arise from repeated use of a distinction. This example identifies a profitable rule within a supplied repertoire. It leaves open how a population acquires the ability to apply it.
