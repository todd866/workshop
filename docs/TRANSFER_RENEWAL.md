# How quickly must a reader repair what it consumes?

A [local reader](TRANSFER_SEEK.md) can lose its reference by probing it. With the same movement rule, maintaining both position and repair backlog requires at least **three completed repairs per fourteen observations on average** on a half-line. A uniform cap on the conditional chance of repair at that rate still allows fluctuations to accumulate.

## Count two kinds of loss

Slots start at zero, with no right endpoint. Slots below 64 are always fresh. The others are mature until a release replaces them with fresh stock. They stay fresh until repaired. At most one pending job can be repaired before each probe. The reader moves left on release, with reflection at zero, and right with probability 1/3 after silence.

| Probed state away from zero | Release probability | Mean position change | Mean new jobs |
|---|---:|---:|---:|
| Fresh | 1/16 | +1/4 | 0 |
| Mature | 1/2 | −1/3 | 1/2 |

Let X be position, Q the number of pending repairs and Y = 12X + 14Q. Before charging for repair the expected change in Y is three in either row. The coefficients follow by equating the two rows. Each repair subtracts 14. Reflection at zero only increases the drift. Over T observations and R completed repairs,

    E[Y(T)] ≥ E[Y(0)] + 3T − 14 E[R].

Any sustained deficit forces growth in expected position, expected backlog or both. A right wall would subtract 12 for every blocked right step and could hide the deficit. The threshold depends on the reader. With rightward probability r after silence, zero mean drift away from walls and a balanced queue require (15r−1)/(14(1+r)) repairs per probe.

## What happens at equality?

Suppose the chance of a service opportunity conditional on the complete past is at most 3/14 at every tick. The next probe uses the stated probabilities after service. Conditional on a fresh site, mature site or reflecting endpoint, the variance of the weighted increment is at least 17. Subtracting the known service cost does not change that conditional variance. The conditional mean change in Y before the service decision is nonnegative. Since Y is nonnegative,

    E[Y(T)²] ≥ E[Y(0)²] + 17T.

Thus the uniform cap rules out bounded second moments for both position and backlog, even at equality. An average budget that can be spent in bursts is a different constraint. The proof gives no general sufficiency result above the threshold.

## Where the deficit goes

Start at 64 with no backlog. For each rate use 32 seeds of 20,000 probes. A service opportunity is an independent draw before each probe and goes unused if the queue is empty. The table reports the fraction of the last 10,000 positions within four slots of 64 and the mean backlog over that interval.

| Opportunity probability | Oldest first, close | Oldest first, backlog | Newest first, close | Newest first, backlog |
|---|---:|---:|---:|---:|
| 1/6 | 0% | 5.06 | 0% | 274.95 |
| 1/5 | 0% | 4.41 | 0% | 70.85 |
| 3/14 | 1.83% | 4.13 | 10.95% | 18.28 |
| 2/9 | 18.81% | 3.64 | 34.64% | 8.10 |
| 1/4 | 70.01% | 2.17 | 81.05% | 2.60 |
| 1/3 | 97.16% | 0.99 | 98.05% | 1.04 |

At 1/5, serving the oldest job first left the reader an average of 386.6 slots to the right of its reference at the final tick. A small queue gave a poor account of the damage. Immediate repair on demand used about 0.2136 repairs per probe and kept the reader close 99.75% of the time in this finite run. It may repair every time there is damage, so it does not satisfy the uniform conditional cap.

The [banked repair model](TRANSFER_BANK.md) gives the exact storage needed when the reader can wait.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRenewal.lean) checks the balance, deficit, conditional square inequality, iteration and movement-rule dependence in scaled integer arithmetic. The translation to conditional expectations is on paper. The [simulation](../checks/verify_transfer_renewal.py) tests the two service orders and immediate repair, and checks the one-step moments. Run `python3 -B checks/verify_transfer_renewal.py` at the root and `lake env lean Unification/Signalling/TransferRenewal.lean` in `lean/mathlib` with the import built.

**Thesis.** Maintaining an informative reference may require the ability to repair at the right moment as well as enough resources on average. These counts are model-specific. They do not assign an energy price to a repair or estimate a cellular rate.
