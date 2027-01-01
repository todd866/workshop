# Can a transfer write its own receipt?

Two pools can hold the same total and still reveal whether the last exchange was a gain or a loss. A receiver can use that difference when the first transaction changes the opportunities left for the second. Replacing the first offer immediately destroys this economic advantage while leaving the physical trace intact.

## A conserved flow

Start with amounts x and y. A unit enters or leaves the first pool, s = +1 or −1. Then u times the difference x+s−y moves from the first pool to the second, with reverse flow for a negative difference. Assume 0 ≤ u ≤ 1/2. Total stock changes only by s. The difference d = x−y becomes

    d′ = r(d+s),    r = 1−2u.

One mixing step separates successive transfers. There is no reset. Suppose the initial difference lies in the smallest closed symmetric interval preserved by either transfer for r < 1. Its radius B solves r(B+1) = B, hence B = r/(1−r). Equal pools qualify. Assume enough stock for the contemplated sequence. This difference bound alone cannot fund an indefinite run of losses.

A gate reads d′ with unknown additive error of magnitude at most e. Can it always recover the last direction? Over the full interval of allowed prior differences, the exact condition is

    e < r(1−B) = r(1−2r)/(1−r).

On success the sign works. Otherwise both histories can give the reading zero. If B ≥ 1 take prior differences −1 and +1. Otherwise use −B and +B and cancel the residual with admissible errors. Starting totals two units apart allow the same final total as well. This is a worst-case result over the interval. It does not assign probabilities to initial differences or require both extremes to be reached from equal pools in finite time.

With e = 1/6 of a transfer unit, the gate works exactly for **1/4 < r < 1/3**. Equivalently 1/3 < u < 3/8. Rapid mixing washes away the latest difference. Slow mixing preserves interference from earlier exchanges. Failure of perfect recovery leaves open a benefit from partial information.

## Where prediction comes from

Take a shuffled inventory of n incoming and n outgoing unit offers, n ≥ 1. Accept the first. Before seeing the second, decide whether to accept it for its signed value or decline for zero. The inventory is independent of starting stock and pool imbalance. All returns here are expected changes in stock, with no price assigned to a signal.

After a gain, the remaining offers sum to −1. After a loss, they sum to +1. The profitable rule is to open after a loss. Inside the window the physical gate can implement it by opening on a negative reading. It earns 1/[2(2n−1)] more than a fixed choice per pair. If the first offer is replaced and the second independently drawn, both sums become zero.

Give the [stock reader](TRANSFER_CUE.md) access to the current total. With M equally probable starting levels two units apart, the gate's advantage over even the best such rule is

    (M−1) / [2M(2n−1)].

For M = 4 and n = 2 the gate earns an extra 1/8 unit per pair. A recurring cost below that amount pays if the receiver can afford the outlay. At M = 1 the stock reader already has the answer. The comparison assumes both actions stay feasible, the same first transaction for both readers and no other information about the remaining offers. Only two draws enter this calculation. Replenishment, solvency over repeated pairs and selection of the gate itself remain open.

The [finite balance model](TRANSFER_CAPITAL.md) charges for construction and upkeep over repeated exchanges.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/TransferFlow.lean) checks the rational flow identity, invariant interval criterion, existence and impossibility of a perfect reader, and the factored window inequality. The integer inventory and earnings lemmas apply the earlier optimal-policy result to the signed totals. Counting the equiprobable draws and normalising the payoff are explained above. [Independent enumeration](../checks/verify_transfer_flow.py) checks 120 mixing settings, 3,840 five-transfer histories and 48 comparisons with exhaustive action tables, including replacement controls.

Run python3 checks/verify_transfer_flow.py and, under lean/mathlib, lake build Unification.Signalling.TransferFlow.

**Thesis.** A material transaction may leave a useful record before either participant invests in a dedicated message. The pools, exchange kinetics and access to their difference are assumptions. This example establishes neither a historical origin nor a thermodynamic cost of reading.
