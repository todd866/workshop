# Can a maintenance queue select a protective network?

Nine contacts compete for renewal out of their pooled earnings. If one has to release its connection while it waits, the [shared loss rule](TRANSFER_REWIRE.md) follows for a small store. A larger store can keep a vulnerable network intact for much longer.

## Two accounts and one repair channel

Use the [four common sources](TRANSFER_NETWORK.md), with each assignment drawn independently and uniformly. A gain earns 12 credits. A double loss costs 24. Let G and D count these outcomes. All nine contacts need one renewal credit each. There is a working store with capacity C and current contents b, initially empty. A separate, nonrenewing backup starts with A credits. There is enough temporary liquidity to settle transactions together. No other income enters either account.

First pay gross obligations. There are max(0,b+12G−24D) working credits available for renewals. Serve contacts cyclically from a uniformly random starting point. There is one repair channel. The first contact left waiting releases one endpoint and tries a random alternative as in the earlier model. A duplicate proposal restores the old route. Backup settles outstanding obligations and renewals, including the released contact. If backup cannot cover them, operation stops before the edit. The single channel, release on delayed service and the cost of an attempt being included in renewal are assumptions.

Write x = 12G−24D−9. The backup draw is max(0,−b−x). The next store is min(C,max(0,b+x)). Overflow leaves the system. Backup cannot be refilled. This differs from the previous single reserve with a minimum starting balance. Its survival percentages answer a different question.

## What the queue implies

At least one contact waits exactly when b+x < 0. The number served shifts the random starting point around the cycle, so the first waiting contact is uniform. There is no separate comparison of group performance with a target. After any attempted edit the working store is empty.

Every negative x is either −9 or −21 in the 220 networks. For C below nine, each negative round still produces a waiting contact. More room can only reduce its backup claim. Coupling the same assignments and proposals shows that success before exhausting backup cannot decrease in this range.

At nine, a full store can settle a −9 round without releasing a connection. For example, consider +15, −9, −21. A six-credit store requires three backup credits on the second round and permits a change then. A nine-credit store postpones the first change until the third round, when 21 backup credits are needed. The smaller store need not see that third outcome after an edit.

## How often is protection acquired?

Start uniformly among the 216 exposed networks. Protection means reaching one of the four networks that never need backup under any assignment. The second column uses unlimited backup to isolate delay. The third uses a finite backup of 225 credits and no deadline.

| Working capacity | Mean rounds to protection with unlimited backup | Success before backup failure |
|---:|---:|---:|
| 0 | 1,063 | 5.63% |
| 6 | 1,063 | 8.22% |
| 9 | 2,378 | 6.12% |
| 15 | 2,741 | 8.44% |
| 21 | 7,416 | 7.05% |
| 42 | 160,808 | 7.53% |
| 84 | 199,396,027 | 7.51% |

Capacity is empty space, so the initial endowment is identical. With any finite C, a long enough run of a losing assignment forces a queue in every exposed network. With unlimited backup the sequence of edit proposals therefore follows the earlier connected random walk to protection. A larger store weakly delays each proposal under a coupling that restarts the same assignment stream for the two stores at each proposal. The backup required at the delayed proposal can move in either direction.

The [concurrent comparison](TRANSFER_CONCURRENT.md) allows all waiting contacts to compete for vacancies.

## Unlimited storage changes the conclusion

For every network the [checker](../checks/verify_transfer_maintenance.py) verifies that the mean of (19/20)^(x/3) over the six assignments is below one. Start at zero without clipping. Until a shortfall, the exponential of the accumulated balance in these units is a nonnegative supermartingale starting at one. At the first shortfall it is at least 20/19, since all increments are multiples of three. Stop at that round or a finite deadline. The probability of a shortfall by any deadline is at most 19/20. Thus even an exposed network has at least a 5% chance of never needing its first edit. This concerns an unbounded store with continuing external offers.

## Checks

For each network and working balance, condition on the next assignment to solve for the time and deficit distribution at the first backup claim. The checker solves these finite linear systems over rationals and substitutes each solution back. It then solves for time to protection over network classes, checking the transition counts under source relabelling. With finite backup every attempted edit spends at least three credits. Recursion in remaining backup therefore terminates. Rounding outwards at each step encloses the reported success probabilities within intervals narrower than 10⁻¹⁴ before display rounding.

[Lean](../lean/mathlib/Unification/Signalling/TransferMaintenance.lean) checks settlement, the inverse cyclic shift, the small-store threshold, store monotonicity and the example debits. The waiting-time and probability arguments are on paper. Run python3 checks/verify_transfer_maintenance.py and, under lean/mathlib, lake build Unification.Signalling.TransferMaintenance.

**Thesis.** The queue can transmit a shared economic consequence to an individual contact. A store protects the existing arrangement and can suppress the changes that would make it less dependent on that store. The mechanism assumes delayed renewal loosens a contact. It leaves open what happens when several delayed contacts can change together.
