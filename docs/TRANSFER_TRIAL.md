# Can the first transaction teach the receiver?

A user can test for [saturation](TRANSFER_PIVOTAL.md) by borrowing one unit and checking whether the backup alarm changes from off to on. At capacity 29 the test itself can delay 30 users. Returning the unit restores the load but cannot recover the time. Counting just the cost of storing the result would miss this expense.

There is a different source of information if the [same offer](TRANSFER_POOLING.md) recurs. Under full pooling the traders' settled cost changes by 2/115 of the population's total cost change. The pair can try the actual exchange once, pay the resulting bill and retain just the sign of the change. That sign answers whether to repeat the exchange. It need not identify which users caused an overload.

## Charge the first loss

Draw one of the 400 offers uniformly. For H opportunities the same offer has the same consequences. Declining costs nothing and reveals nothing. An accepted trade settles before the next choice. The pair can restore the original schedule at no additional charge between opportunities. These are repeated decisions under fixed conditions, not a population changing irreversibly after every trade.

Group the offers by their two original private cost changes. Of 88 classes, 51 include both profitable and unprofitable pooled outcomes. Within a class sum the positive pooled savings G and the magnitudes of losses L. With ample capital, the following totals are over offers in that class.

| Information | Total saving over H opportunities |
|---|---:|
| Private changes alone | H max(G−L,0) |
| Perfect information before acting | HG |
| First transaction followed by sign memory | HG−L |

Delaying the first trial cannot improve its return. A losing trial costs just as much later, and a winning one leaves fewer opportunities. The advantage over the private rule is H min(G,L) − L before fees. A pair can choose whether to try within each class.

## Give both strategies the same capital

Let R be the largest possible first debit in a class and C the pair's initial credit. The rule without feedback can commit safely to at most min(H, floor(C/R)) uses when R is positive. It uses all H when R is zero. It may always decline. A receiver paying a prepaid fee A needs C ≥ A + R to guarantee solvency, since it never repeats a loss. The fee covers construction and upkeep for the block. Its two illustrative values below are assumptions.

For five opportunities, each entry gives the mean additional saving per block relative to the best affordable rule without feedback. The pair can decline to buy the receiver. The average includes these cases.

| Starting credit | No fee | Fee of 0.2 | Offers where the pair buys at 0.2, out of 400 |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 0.178 | 0.084 | 13 |
| 2 | 0.304 | 0.167 | 50 |
| 4 | 0.402 | 0.323 | 152 |
| 5 | 0.425 | 0.333 | 174 |
| 500 | 0.409 | 0.317 | 174 |

The largest first debit is 104/23. Five credits cover any single trial even with the fee. More capital also helps the alternative that cannot learn, so the incremental value of memory can fall. This comparison concerns the value of feedback, not the absolute benefit of having capital.

With ample credit and no fee, trying every offer beats the best private rule when H exceeds 20989/4706, hence from five opportunities. Selective trial already adds 1029/23000 per block at H = 2, by trying on 61 of the 400 offers. At H = 1 the trial supplies no actionable information.

The [reserve age model](TRANSFER_AGE.md) tests how recovery can retain a trace of prior use.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferTrial.lean) checks the threshold probe, settlement sign, first-trial bound, payoff identity and capital constraints. The [exact calculation](../checks/verify_transfer_trial.py) reconstructs the 400 offers and checks each capital-limited benchmark against all feasible commitment lengths. Run `python3 -B checks/verify_transfer_trial.py` at the root and `lake env lean Unification/Signalling/TransferTrial.lean` in `lean/mathlib` with its import built.

**Thesis.** A resource exchange could supply its own teaching signal if the receiver can compare balances and retain the result. This calculation assumes an observable settlement, stable conditions, recognition of the recurring offer and a working memory. It does not derive a molecular implementation or establish that the memory forms spontaneously.
